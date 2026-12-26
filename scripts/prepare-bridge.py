#!/usr/bin/env python3
"""Apply the Mathlib 4.37 API changes to the pinned Lake dependency only."""
from pathlib import Path
import json
import subprocess


BRIDGE = Path(__file__).resolve().parents[1] / "ConstructibleBridge"
PACKAGE = BRIDGE / ".lake/packages/lean-constructible-universe"
REVISION = "7f5a7d03d63d9769172f17350bbe8303996e5b53"
PREFIX = "ConstructibleUniverse/SetTheory/ZFC/Constructible/"
# IsWellOrder now provides a WellFounded instance via IsWellOrder.wf.
# Limit the changes to the imported files with explicit well-order witnesses.
WELL_ORDERS = {
    "CanonicalStageOrder": 1, "CoherentLimitOrder": 1, "DefWellOrder": 1,
    "InitialSegmentOrder": 1, "InternalWellOrder": 3, "RudimentaryCode": 4,
    "RudimentaryGeneratorInternalOrder": 1, "RudimentaryLeastProgramSemantics": 1,
    "RudimentaryStackProgram": 4, "RudimentarySuccessfulProgramOrder": 1,
    "RudimentarySuccessorExtensionOrder": 2, "RudimentarySuccessorInternalOrder": 2,
    "StageHistoryGraphSystem": 1, "StageInternalOrder": 1, "StageOrder": 5,
    "TextbookSkolemFunction": 3,
}


STRONG_INDUCTION = [
    (b"Nat.strong_induction_on generalizing n with\n  | h m ih =>",
     b"Nat.strongRecOn generalizing n with\n  | ind m ih =>"),
]
REWRITES = {
    # The order of subgoals for IsWellOrder changed. Refer to the fields by name.
    "CoherentLimitOrder": [
        (b"{ wf := ?_\n      trichotomous := ?_ }\n  ",
         b"{ wf := ?wfProof\n      trichotomous := ?triProof }\n  "),
        ("· apply WellFounded.wellFounded_iff_has_min.mpr".encode(),
         b"case wfProof =>\n    apply WellFounded.wellFounded_iff_has_min.mpr"),
        ("· intro x y hnxy hnyx".encode(), b"case triProof =>\n    intro x y hnxy hnyx"),
    ],
    "TextbookEConstructible": STRONG_INDUCTION,
    # Write the two snoc coordinates explicitly before applying the
    # satisfaction lemma. Reducing the entire formula here is prohibitive.
    "TextbookEDefinability": STRONG_INDUCTION + [
        ("""      · rw [hparamsVal]
        apply (satisfiesIn_textbookEZFFormula_natCode_iff""".encode(),
         """      · rw [hparamsVal, show snoc (snoc ![a, natCode n] (natCode m)) relation =
            ![a, natCode n, natCode m, relation] by
              funext i
              fin_cases i <;> rfl]
        apply (satisfiesIn_textbookEZFFormula_natCode_iff""".encode()),
        ("""    exact ((satisfiesIn_textbookEZFFormula_natCode_iff""".encode(),
         """    rw [show snoc (snoc ![a, natCode n] (natCode m)) relation =
        ![a, natCode n, natCode m, relation] by
          funext i
          fin_cases i <;> rfl] at hformula
    exact ((satisfiesIn_textbookEZFFormula_natCode_iff""".encode()),
        ("""    apply (satisfiesIn_textbookEZFFormula_natCode_iff
      hM ha hrelation n m).mpr""".encode(),
         """    rw [show snoc (snoc ![a, natCode n] (natCode m)) relation =
        ![a, natCode n, natCode m, relation] by
          funext i
          fin_cases i <;> rfl]
    apply (satisfiesIn_textbookEZFFormula_natCode_iff
      hM ha hrelation n m).mpr""".encode()),
    ],
    # Compare argument tuples first, as in the local domain proof.
    "TextbookELocalSolutionLCarrier": [
        ("""  let key : LCarrier.{u} := textbookEKeyLCarrier m n
  apply
    (satisfies_localSolutionFormula_lCarrier_iff""".encode(),
         """  let key : LCarrier.{u} := textbookEKeyLCarrier m n
  have hargs : ![a, textbookEKeyLCarrier m n, graph] =
      snoc (snoc ![a] key) graph := by
    funext i
    fin_cases i <;> rfl
  rw [hargs]
  apply
    (satisfies_localSolutionFormula_lCarrier_iff""".encode()),
    ],
    # Both sides are already FOFormula.Satisfies after absoluteness. Keep that
    # form, so the kernel need not normalize the complete Delta0 syntax tree.
    "RudimentaryStackProgramOrderRepresented": [
        (b"rw [hvals, Delta0Formula.satisfies_toFO]", b"rw [hvals]"),
    ],
}


def git(*args):
    return subprocess.check_output(["git", "-C", str(PACKAGE), *args])


def main():
    manifest = json.loads((BRIDGE / "lake-manifest.json").read_text(encoding="utf-8"))
    pins = [p["rev"] for p in manifest["packages"]
            if p.get("url") == "https://github.com/05-02-07/lean-constructible-universe.git"]
    if pins != [REVISION]:
        raise SystemExit("Recheck compatibility before changing the pinned revision")
    if not (PACKAGE / ".git").exists():
        subprocess.run(["lake", "env", "lean", "--version"], cwd=BRIDGE, check=True)
    if git("rev-parse", "HEAD").decode().strip() != REVISION:
        raise SystemExit("Unexpected lean-constructible-universe checkout")
    updates = []
    names = sorted(WELL_ORDERS.keys() | REWRITES.keys())
    for name in names:
        count = WELL_ORDERS.get(name, 0)
        relative = PREFIX + name + ".lean"
        path = PACKAGE / relative
        original = git("show", "HEAD:" + relative).replace(b"\r\n", b"\n")
        if count and original.count(b"IsWellFounded.wf") != count:
            raise SystemExit(f"Unexpected projection count in {relative}")
        adjusted = original.replace(b"IsWellFounded.wf", b"IsWellOrder.wf") if count else original
        for before, after in REWRITES.get(name, []):
            if adjusted.count(before) != 1:
                raise SystemExit(f"Unexpected proof in {relative}")
            adjusted = adjusted.replace(before, after)
        data = path.read_bytes()
        current = data.replace(b"\r\n", b"\n")
        if current == adjusted:
            continue
        if current != original or path.is_symlink():
            raise SystemExit(f"Refusing to overwrite local changes in {path}")
        updates.append((path, data, adjusted))
    for path, data, adjusted in updates:
        if path.read_bytes() != data:
            raise SystemExit(f"File changed while checking {path}")
        path.write_bytes(adjusted.replace(b"\n", b"\r\n") if b"\r\n" in data else adjusted)
    print(f"Verified Mathlib compatibility for {len(names)} files, updated {len(updates)}")


if __name__ == "__main__":
    main()

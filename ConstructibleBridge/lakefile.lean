import Lake

open Lake DSL

package «bms-constructible-bridge» where
  -- Retain whole-file visibility for the existing imports of modular Mathlib files.
  allowNonModules := true

require YesMetaZFC from ".."
require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.37.1"
require «lean-constructible-universe» from git
  "https://github.com/05-02-07/lean-constructible-universe.git" @
    "7f5a7d03d63d9769172f17350bbe8303996e5b53"

@[default_target]
lean_lib BMSConstructibleBridge

@[default_target]
lean_lib BMSTools

# BMS 良序性证明的 Lean 形式化

[中文](README.md) | [English](README.en.md)

<!-- 本文件由 BMS-Well-Ordering-Lean 项目重写，替代 YesMetaZFC 上游项目介绍。 -->

本仓库使用 Lean 4 形式化 BMS（Bashicu Matrix System）第四个正式版本 **BM4 的生成记号严格良序性**。
项目包含数组与展开规则、稳定表示、可构造层级中的公式与反射，以及最终良序定理的完整装配。

本项目复用 YesMetaZFC 的逻辑与集合论基础，并在其上实现 BMS 的组合证明和可构造模型桥接；
上游来源与贡献边界见文末。

## 当前研究进度（2026-10-10）

原 ZFC／可构造层次的 BM4 良序证明及公开接口继续保留。
版本入口：[`zfc-constructible`](https://github.com/EgoFakeFantasy/BMS-Well-Ordering-Lean/tree/zfc-constructible)
保留本次更新前的 `0f8e912` 源码快照，供原资源的调用者继续使用；
`main` 已在提交 [`c0db059`](https://github.com/EgoFakeFantasy/BMS-Well-Ordering-Lean/commit/c0db059b6f182ccad1426da5fb27d57bc47ef7b5)
发布下述 Z₂ 证明，同时保留全部原 ZFC 模块和定理接口。两版的入口及边界见
[证明版本说明](docs/PROOF_VARIANTS.md)。

**每个固定外部行数 H 的原 Z₂ 良基性目标现已完成对象推导**，入口为
[SecondOrderHereditaryBMSWellOrder.lean](ConstructibleBridge/BMSConstructibleBridge/SecondOrderHereditaryBMSWellOrder.lean)：

```lean
theorem derives_m (H : Nat) :
    Derives SecondOrderArithmetic.theory_m [] (SecondOrderConcreteFormula.closed_m H)
```

目标断言生成 BM4 数组不存在无限严格一步展开下降链，并限制链中全部数组的
当前高度 ≤ H，不限制种子高度；没有 `hSources`、额外源模型或算术对应前提。
H 是外部模式索引：交付的是每个实例的正式推导，不是 Z₂ 内部的统一全称断言。
此 Z₂ 入口不打包线性可比性，不能据此声称对象层严格线性良序已经证明；
原 ZFC 版本的完整 `StrictWellOrder` 结论及接口保持不变。
背景是完整二阶理解的原 Z₂ 呈现，不是仅等一致的替代理论。
签名中的额外 pair/start/step 槽没有增加公理，理解正文及最终目标不使用这些槽；
最小签名的独立导出不在本次交付范围。
本地 3993 任务联合构建、严格单文件 profile、`lean --trust=0` 导入核验
与最终机器公理审计通过。该证明提交的
[远端 CI](https://github.com/EgoFakeFantasy/BMS-Well-Ordering-Lean/actions/runs/37917963731)
已通过，`root-build` 和 `constructible-bridge` 均为 success；此结论绑定该提交，
不代表后续提交或所有历史记录都已验证。完整路线与验证范围见
[当前进度](docs/CURRENT_PROGRESS.md)。

2026-10-10 保留证明精简的已严格核验批次涉及 86 个核心模块，净减少 379 行，
保持原公共签名、背景理论及最终对象闭句。相关 89 模块、终局推导与公理守卫的
串行 `lean --trust=0` 检查通过，163 项原 ZFC 资源不变；这不是新的全仓验收。
用户允许该批次由远端 CI 完成新的全仓检查，未验证的后续试验不纳入该批次。

## 可复用工具子库

新增 `BMSTools`：集合构造、内部递归、有限赋值与记录编码、有符号真值证书。
可独立选择导入分组，旧证明路径和声明不变。使用方式与精确边界见
[工具子库说明](docs/BMS_TOOLS.md)。
工具子库独立于新的 Z₂ 终局接口；仅导入工具不等于导入完整对象证明。

## 主要结论

原 ZFC 版本的最终入口位于 [FinalAssembly.lean](ConstructibleBridge/BMSConstructibleBridge/FinalAssembly.lean)，
命名空间为 `YesMetaZFC.BMS.ConstructibleBridge`。

`bm4_strictWellOrder_l` 的结论是：

```lean
StrictWellOrder GeneratedArray GeneratedStrictDescent
```

`bm4_no_infinite_descent_l` 的结论是：

```lean
¬ ∃ chain : Nat → GeneratedArray,
  ∀ index, GeneratedStep (chain (index + 1)) (chain index)
```

也就是说，规范生成的 BM4 记号在严格下降关系下构成严格良序，因此不存在无限的一步下降链。
这里的对象是源码定义的 `GeneratedArray`，不是任意整数数组。
本项目不涉及 BM4 的精确序型，也不覆盖其他 BMS 版本；规格边界见 [Stage 0](YesMetaZFC/BMS/STAGE0.md)。

两条最终定理不要求调用者提供稳定公式、反射实例或额外模型数据。
证明中间层保留了参数化接口，但最终入口已经用具体构造填满这些参数。

## 证明路线

以下为原 ZFC 版本的 Stage 0–4，已完成组合层与可构造模型层。
新增 Z₂ 逐实例路线见 [固定高度说明](docs/FIXED_HEIGHT_Z2.md)。

| 阶段 | 内容 |
| --- | --- |
| Stage 0 | 固定数组、展开、下降关系及最终良序接口 |
| Stage 1 | 建立稳定表示、复制块结构与有限下降的组合框架 |
| Stage 2 | 建立可构造层级桥接、Lévy 层级与固定有限层真值公式 |
| Stage 3 | 将稳定关系内部化为公式，证明复杂度界与有限反射 |
| Stage 4 | 迭代反射构造展开后的稳定表示，使表示上界严格下降，并证明良基性与全局可比性 |

整体说明见 [BMS_FORMALIZATION.md](BMS_FORMALIZATION.md)，
逐项完成记录见 [Stage 4](YesMetaZFC/BMS/STAGE4.md)。

## 从哪里开始阅读

| 入口 | 用途 |
| --- | --- |
| [YesMetaZFC/BMS/](YesMetaZFC/BMS/) | 数组、展开、稳定表示与组合下降证明 |
| [YesMetaZFC/BMS.lean](YesMetaZFC/BMS.lean) | BMS 组合层总入口 |
| [ConstructibleBridge/BMSConstructibleBridge/](ConstructibleBridge/BMSConstructibleBridge/) | 可构造层语义、公式内部化、绝对性与反射 |
| [BMSConstructibleBridge.lean](ConstructibleBridge/BMSConstructibleBridge.lean) | 桥接工程总入口 |
| [ConstructibleStabilityFormulaData.lean](ConstructibleBridge/BMSConstructibleBridge/ConstructibleStabilityFormulaData.lean) | 最终装配所需的具体稳定公式数据 |
| [FinalAssembly.lean](ConstructibleBridge/BMSConstructibleBridge/FinalAssembly.lean) | 两条无额外数据参数的最终定理 |
| [AxiomAudit.lean](ConstructibleBridge/BMSConstructibleBridge/AxiomAudit.lean) | 最终定理的机器可检查公理守卫 |
| [SecondOrderHereditaryBMSWellOrder.lean](ConstructibleBridge/BMSConstructibleBridge/SecondOrderHereditaryBMSWellOrder.lean) | 原 Z₂ 中每个固定外部高度的原闭句推导 |
| [SecondOrderHereditaryBMSAxiomAudit.lean](ConstructibleBridge/BMSConstructibleBridge/SecondOrderHereditaryBMSAxiomAudit.lean) | Z₂ 最终接口的机器公理守卫 |
| [SecondOrderCoreAxiomAudit.lean](ConstructibleBridge/BMSConstructibleBridge/SecondOrderCoreAxiomAudit.lean) | 两个终局导入闭包内全部桥接声明的集中公理守卫 |

2026-09-10 精简版本的 BMS Lean 源码为 **44,989 行、165 个文件**。
统计包含组合层、桥接层、入口及公理审计；不含上游其他源码、第三方依赖、Lake 配置、文档与构建缓存。
这是历史版本数据，不是追加二阶及三阶研究后的当前规模。数学源码提交 `c0db059`
中，BMS 组合层、整个桥接层（含历史研究模块）及 BMSTools 共 **314,553 物理行、
2,419 个 Lean 文件**；不含其余上游逻辑代码。该全层统计也不等于 Z₂ 终局的最小依赖规模。

## 构建与复核

先安装 Lean 的工具链管理器 elan。仓库包含两个 Lake 工程，工具链由各自的
`lean-toolchain` 指定：

| 工程 | Lean 版本 | 依赖 |
| --- | --- | --- |
| 仓库根目录 | 4.37.1 | Lean / Std |
| `ConstructibleBridge/` | 4.37.1 | 根工程、锁定版本的 Mathlib 与 lean-constructible-universe |

在仓库根目录运行完整检查（需要 Bash 4 或以上）：

```bash
bash scripts/check-all.sh
```

脚本串行检查根工程全部 Lean 源模块与扫描工具，再构建桥接工程并运行最终定理公理审计。
完整脚本需要 Python 3，并分别用 `leanchecker` 重放三个库的全部模块，再用 Lean4Lean 核查所导出定理及传递依赖。
`bash scripts/check-all.sh root` 和 `bash scripts/check-all.sh bridge` 可分阶段执行。
锁定的 lean-constructible-universe 仍使用旧版 Mathlib 接口。完整脚本会先运行 `scripts/prepare-bridge.py`，核对上游提交和文件内容后，仅对桥接工程 `.lake/packages/` 里的副本做兼容调整。脚本可重复执行，遇到未知的本地改动会停止。

若只需核对入口及终局公理，可以按顺序执行：

```bash
lake build
python3 scripts/prepare-bridge.py
cd ConstructibleBridge
lake build BMSConstructibleBridge
lake env lean --trust=0 BMSConstructibleBridge/AxiomAudit.lean
lake env lean --trust=0 BMSConstructibleBridge/SecondOrderHereditaryBMSAxiomAudit.lean
lake env lean --trust=0 BMSConstructibleBridge/SecondOrderCoreAxiomAudit.lean
```

仅在根目录运行 `lake build` 不等于验证了桥接层的最终定理。
正常复核请保留已提交的依赖锁文件，两处均使用 Lean 4.37.1，构建时无需执行 `lake update`。

Windows 建议使用较短的检出路径，例如 `C:\src\bms`。
在 16 GB 内存机器上，可先设置 `$env:LEAN_NUM_THREADS = "1"`。
不要同时运行共享构建目录的两个构建进程。

## 证明可信性与 CI

原有 163 份证明的 [LF 指纹基准](docs/legacy-resource-baseline.json) 保持不变。迁移中涉及的少量旧接口在 [逐行差异](docs/legacy-lean437.json) 中单列。可在仓库根目录执行 `pwsh -File scripts/check-legacy-resources.ps1`，核对这些文件的当前 SHA-256，再在内存中逆向还原各处改动并复核全部原始指纹。CI 也运行这项检查。

BMS 证明源码不使用 `sorry` 或 `admit`。原 ZFC 两条最终定理及 Z₂ 最终
`models_l`／`derives_m` 的公理依赖均为：

```text
propext, Classical.choice, Quot.sound
```

[AxiomAudit.lean](ConstructibleBridge/BMSConstructibleBridge/AxiomAudit.lean) 用
`#guard_msgs` 检查实际的 `#print axioms` 输出；公理集合变化会导致检查失败。
[SecondOrderHereditaryBMSAxiomAudit.lean](ConstructibleBridge/BMSConstructibleBridge/SecondOrderHereditaryBMSAxiomAudit.lean)
独立守卫 Z₂ 最终接口；`#print axioms` 不显示定理参数，不能单靠公理清单判定对象理论强度。
[SecondOrderCoreAxiomAudit.lean](ConstructibleBridge/BMSConstructibleBridge/SecondOrderCoreAxiomAudit.lean)
逐个检查两个终局导入闭包内全部 `BMSConstructibleBridge` 模块声明，越界依赖即构建失败，
并以 `#guard_msgs` 自检“去掉 `Classical.choice` 时必拒绝已知使用选择的终局”；
它取代了原先散布在中间模块末尾、只打印不失败的 `#print axioms`。
[Lean CI](https://github.com/EgoFakeFantasy/BMS-Well-Ordering-Lean/actions/workflows/lean_action_ci.yml)
在隔离的 runner 中分别检查根工程与桥接工程，并对桥接声明及最终定理进行公理审计。

桥接工程仍有既有 linter 警告；构建通过不代表警告已经清零。
精简工作的要求是保留数学结论与公开接口、不增加证明前提或公理，并对改动重新验证。

## 上游与致谢

- [lanxinge/YesMetaZFC](https://github.com/lanxinge/YesMetaZFC/tree/b36e2434459fa71bd6d5ff91f0882058a9746399)：
  本项目使用的逻辑、集合论与证明基础，基线为 `b36e243`。
- [05-02-07/lean-constructible-universe](https://github.com/05-02-07/lean-constructible-universe/tree/7f5a7d03d63d9769172f17350bbe8303996e5b53)：
  可构造宇宙依赖，锁定提交为 `7f5a7d0`。
- [Mathlib](https://github.com/leanprover-community/mathlib4)：
  桥接工程使用的 Lean 数学库，具体版本由桥接工程的依赖锁文件固定。

本仓库保留上游 Git 历史和基础模块。BMS 相关工作集中在 `YesMetaZFC/BMS/` 与
`ConstructibleBridge/`；上游的 Rosser、不完备性等成果不作为本项目新增的 BMS 成果。

## 许可证

本项目的原创代码与随附文档采用 [Apache License 2.0](LICENSE)（`Apache-2.0`），
版权归相应作者所有，署名与来源说明见 [NOTICE](NOTICE)。

继承的 YesMetaZFC 基础代码保留上游 Apache-2.0 许可与署名。
通过 Lake 获取的 Mathlib、lean-constructible-universe 等第三方依赖仍遵循各自的许可证；
本项目的许可声明不替换第三方的许可证或权利声明。

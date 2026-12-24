# NILF 证明简化报告

2026 年 12 月 24 日 · 作者审阅稿 · [八段数学说明](proofs.md) · [复核方法](verification.md) · [全部改动](metrics/changes.csv)

**两篇公开 Lean 入口合计缩短 5.625%。** 在同一批项目模块内，证明与定义源码净缩短 **0.955%**。两者的差额主要来自避免导入整组未使用的调和分析依赖。若只看直接改过的 32 个文件，净缩短 **22.29%**。

最值得作者先看的是 [Part II 第 19 页](papers/Part-II/main.pdf#page=19) 的相交盘论证、[第 42 页](papers/Part-II/main.pdf#page=42) 的两点检验和单射计数，以及 [Part I 第 77 页](papers/Part-I/main.pdf#page=77) 的一次回拉。三个地方都删掉了完整的中间论证。没有把行数降幅解释成数学难度降幅。

| 交付 | 完整论文 | 论文源文件 | 对 v2 的改动 | 公开 Lean 入口 |
|---|---|---|---|---|
| Part I | [PDF](papers/Part-I/main.pdf) | [TeX](papers/Part-I/main.tex) | [差异](papers/Part-I/from-v2.diff) | [指数映射](lean/MathGenome/ExponentialMapsRigidity.lean) |
| Part II | [PDF](papers/Part-II/main.pdf) | [TeX](papers/Part-II/main.tex) | [差异](papers/Part-II/from-v2.diff) | [有理映射](lean/MathGenome/RationalMapsRigidity.lean) |

## 计分规则

参照 [Shortest Riemann Hypothesis Proof](https://openchallengelist.com/c/open-challenges-shortest-riemann-hypothesis-proof-fad76d46f55ca517) 与 [Lean 社区的协作项目](https://github.com/leanprover-community/riemann-hypothesis)。先固定主命题、规格和外部依赖，再沿[证明依赖图](https://github.com/leanprover-community/riemann-hypothesis/issues/1304)寻找能绕过的引理，优先共享已有证明、缩短数学论证，最后重新编译、验接口和重放内核。

计分直接调用[上游脚本](metrics/count_lines.py)。去掉注释和空行，每行去掉尾部空白后，每满或不足 100 个 Unicode 码位计 1 分。以两篇公开入口代替原挑战的 Main，按传递导入范围计入本地 MathGenome 源码，排除外部锁定库，合并时按模块名去重。缩短比例为 $(原分数-新分数)/原分数$。这是向 NILF 迁移的本地评估，没有竞赛平台认证。

| 口径 | RC1 | 简化稿 | 净减少 | 降幅 |
|---|---:|---:|---:|---:|
| Part I 公开入口含本地依赖 | 430,883 | 429,056 | 1,827 | 0.424% |
| Part II 公开入口含本地依赖 | 599,862 | 556,595 | 43,267 | 7.213% |
| 两个入口去重 | 797,559 | 752,698 | 44,861 | **5.625%** |
| Part I 自有模块 | 190,278 | 188,451 | 1,827 | 0.960% |
| Part II 自有模块 | 223,731 | 221,606 | 2,125 | 0.950% |
| 两篇自有模块 | 414,009 | 410,057 | 3,952 | **0.955%** |
| 只计四个主定理实现文件所导入的自有模块 | 404,010 | 400,468 | 3,542 | 0.877% |
| 只计改动的 32 个文件 | 17,733 | 13,781 | 3,952 | **22.29%** |

- 44,861 分净减少中，40,909 分来自 [303 个不再导入的公共模块](metrics/not-imported.csv)，占 91.19%。剩余 3,952 分来自项目源码，已扣回新增的桥接代码。Part II 单看少导入 305 个模块，其中两个仍由 Part I 导入。
- 两个入口实际导入的项目文件保持 1,882 个。加入 4 个审计所需的补充模块后，保留全部 1,886 个项目文件。在此范围内自有源码从 414,974 分减至 411,022 分，降幅 0.952%。完整核验包另含 1,525 个公共模块。
- 若按含空行、含注释的物理行计，公开入口合并范围为 898,402 → 844,719 行。自有部分为 447,619 → 443,635 行。其余口径见 [计分明细](metrics/scores.json)，每个数组依次是原数、新数、差额和降幅百分数。

## 四个主证明实际需要哪些定理

[常量依赖追踪](metrics/reachable.csv) 逐项递归读取类型和证明体。下表只计两篇项目内的定理，按名称去重。与源码导入不同，未实际调用的兼容定理不会计入。

| 入口 | RC1 可达项目定理 | 新稿 | 净减少 |
|---|---:|---:|---:|
| Part I 无不变线场 | 8,432 | 8,344 | 88 |
| Part I 双曲性开且稠密 | 7,934 | 7,846 | 88 |
| Part II 刚性 | 8,530 | 8,434 | 96 |
| Part II 双曲性开且稠密 | 9,922 | 9,827 | 95 |
| 四个主定理去重 | 18,816 | 18,633 | 183 |

四个主结论合计实际依赖的项目定理减少了 183 条，降幅 0.973%。依赖追踪还确认，`latNearest`、`main_rigidity`、`hyperbolic_open_and_dense` 均已脱离 `rtRotation` 和 `rtPrefixIsometries`。这些旧接口仍可供调用。

## 论文变化

| 范围 | v2 非空白字符 | 新稿非空白字符 | 降幅 |
|---|---:|---:|---:|
| Part I 五段 | 4,728 | 3,610 | 23.65% |
| Part II 三段 | 7,363 | 4,112 | 44.15% |
| 八段合计 | 12,091 | 7,722 | **36.13%** |
| 两篇完整 TeX | 720,497 | 716,335 | 0.578% |

TeX 计数包括公式和命令。选段只取实际替换的证明范围，见 [Part I 原稿行号](papers/Part-I/changes.json) 和 [Part II 原稿行号](papers/Part-II/changes.json)。完整 TeX 还包括题头、作者说明、参考文献和未修改部分。Part I 仍为 106 页，Part II 由 98 页减至 96 页。全部 641 个标签的编号不变。Part I 引理 3.3 将原 Lean 已使用的 $D>0$ 写入陈述，四个主结论及登记规格保持不变。

## 验证结果

- [常规编译](audit/build.csv) 和 [去注释编译](audit/stripped.csv) 各覆盖 260 个受影响模块，全部成功。复用了未改动模块和外部库的缓存。15 条编译提示均来自未改动的下游文件。
- [跨版本核对](audit/compare/Compare.log) 通过。3,995 个登记类型及 1,420 个定义值保持定义相等，另核对了 7,644 个规格类型和 6,864 个定义值。
- [四个主结论](audit/joint/Joint.log) 仅使用 `propext`、`Classical.choice` 和 `Quot.sound`。原版审计中的负对照按预期被拒绝。
- [完整内核重放](audit/kernel/Kernel.log) 验过 3,411 个模块的 89,224 个安全条目，其中包括换名重验的 396 个重复声明。排除 50 个 unsafe 或 partial 条目，并检查安全声明均未引用它们。使用 Lean 4.35.0 自带内核，未使用独立实现的第二内核。

[Lean 补丁](from-RC1.patch) 已以 RC1 为底稿实际应用并逐文件核对。简化版在独立目录内，不覆盖原论文或原库。未推送 GitHub，未提交 Hexagon。

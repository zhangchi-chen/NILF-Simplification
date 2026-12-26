# NILF 证明简化挑战｜让两篇复动力系统证明更短、更直接

**能否用一个新观察，省掉一整组技术引理？** 我们邀请研究者、学生和 Lean 开发者共同简化两篇关于不变线场的证明。可以从一个具体引理入手，也可以重做一整段推导。只提交纸笔证明、反例或关键障碍也有价值。

[公开仓库](https://github.com/zhangchi-chen/NILF-Simplification) · [最新核验进度](https://github.com/zhangchi-chen/NILF-Simplification/tree/progress) · [提交数学想法](https://github.com/zhangchi-chen/NILF-Simplification/issues/new?template=simplify.md) · [参与指南](https://github.com/zhangchi-chen/NILF-Simplification/blob/progress/START.md)

## 研究对象

| 方向 | 需要保留的结论 | Lean 核心入口 |
|---|---|---|
| [Part I · 指数映射](https://github.com/zhangchi-chen/NILF-Simplification/blob/main/NILF-Short/papers/Part-I/main.pdf) | 对每个非零复参数 $c$，指数映射 $f_c(z)=ce^z$ 的 Julia 集上不存在不变线场。 | `YeChenExp.no_invariant_line_fields` |
| [Part II · 有理映射](https://github.com/zhangchi-chen/NILF-Simplification/blob/main/NILF-Short/papers/Part-II/main.pdf) | 次数至少为二的有理映射满足可测刚性。保留柔性 Lattès 例外、场空间一维性及每种表示的分类结论。 | `YeChenII.main_rigidity` |

两篇的双曲性开稠密结论都要继续通过检查。单独缩短这些后续推论的成果另记。

## 五个可以独立认领的目标

下表的 Lean 指标以[第 9 轮核验版本](https://github.com/zhangchi-chen/NILF-Simplification/tree/a366056af969a2fe4a0d96390ccabd5cef26d436)为本期起点。里程碑是建议的共同目标。一条引理、一个依赖或一层链的改进都可以提交。

| 目标 | 本期起点 | 建议下一里程碑 | 如何验收 |
|---|---:|---:|---|
| 1. 找到新的数学推导 | 选定一段旧证明，列出它用到的关键引理和假设 | 完整绕过至少一组技术引理，或给出一个主定理的新证明 | 写出替代证明，逐项核对旧步骤的全部用途，列出真正消失和新引入的数学输入。 |
| 2. 减少核心依赖 | 双核心共 16,470 个项目定理 | 至多 16,400 个，净减 70 个 | 从两个核心入口追踪依赖，合并去重。列出退出和新增的定理，报告净变化。 |
| 3. 缩短最长逻辑链 | Part I 为 84 层，Part II 为 65 层 | 分别降至 80、60 层，可单独完成 | 重新提取定理直接引用图，分别计算两个入口到最深叶子的路径节点数。 |
| 4. 缩短 Lean 实现 | 两篇共 401,409 有效行 | 合计至多 400,000 行，净减 1,409 行 | 使用锁定计数器分别统计两篇，并检查公共依赖和完整审计范围。 |
| 5. 缩短论文证明 | 仓库基线 PDF 分别为 106、96 页，正文引理 42、47 条 | 在任一篇中省去一个技术引理，或让同一证明段缩短至少一页 | 同一排版重编前后 PDF，核对正文、附录、引用和所有下游用途。 |

### 1　新证明怎样评价

**优先考虑改变证明思路的成果。** 例如，下文只使用某个临界点的局部估计，便可尝试直接在该点建立估计，省去先对全部临界点求统一常数的过程。

提交时请画出旧、新两条推导，并报告三个数。

- **省去的独立步骤数** 只计原来必需、现在所有相关用途都已被替代的引理、分类讨论或构造。同一个步骤引用多次只计一次。
- **新增的独立步骤数** 包括新引理、外部定理及额外构造。把困难移入一个黑箱时，需要说明黑箱的假设、证明和使用代价。
- **仍待补齐的步骤数** 逐项列出未证明的命题、极限交换、边界情形等。只在附加假设下成立的结果，标明适用范围。

按“研究线索 → 完整纸笔推导 → 独立复核 → Lean 核验”标明进度。主定理的新证明还须说明是否仍依赖所声称绕过的旧结果，逐项检查例外情形，排除循环论证。即使 Lean 暂时变长，能够移除关键数学工具的路线也可以独立展示。

### 2　依赖定理数怎样计算

从一个核心入口出发，沿 Lean 声明的类型和证明体或定义体递归追踪，收集两篇项目模块中可达的定理声明，包含入口及自动生成的辅助定理。共享库和 Mathlib 的定理不计入此数。设两篇集合分别为 $R_I,R_{II}$，主指标为 $|R_I\cup R_{II}|$。

比较同一基点时，**净减少量 = 退出集合的个数 − 新增集合的个数**。同一定理若仍被另一篇需要，就仍留在并集中。请同时报告两篇各自的变化，另列新调用的重要外部定理。计数脚本见 [Core.lean](https://github.com/zhangchi-chen/NILF-Simplification/blob/progress/Core.lean)。

### 3　最长逻辑链怎样计算

如果项目定理 A 的类型或证明项直接引用项目定理 B，就记一条边 A → B。沿这类边从核心结论往下追，取最长路径上的定理个数，首尾都算。遇到定义、外部库或其他非项目定理就停止沿该方向延伸。这项指标测量项目定理之间的依赖深度。

例如，主定理 → A → B → C 共 **4 层**。若改为主定理 → A → C，这条路径缩为 3 层。只要另有一条 4 层路径，整体最长链依然是 4 层。第 9 轮两篇分别有 1,200 和 72 条并列最长路径。优先寻找它们共同经过的瓶颈。并列路径减少可以单列为进展，链长按实际最大值记录。

复核使用 [Chain.lean](https://github.com/zhangchi-chen/NILF-Simplification/blob/progress/Chain.lean) 和 [lengths.py](https://github.com/zhangchi-chen/NILF-Simplification/blob/progress/lengths.py)。依赖定理数会穿过定义继续追踪，直接链长只看相邻的两个定理，二者需要分别报告。

### 4　Lean 代码怎样计数

[Lean 计量规则](https://github.com/zhangchi-chen/NILF-Simplification/blob/progress/UPDATE.md)按两篇公开入口涉及的自有规格与实现统计，去除注释和空行，每个剩余物理行计一次。公共模块退出导入范围的收益另列。以第 9 轮为例，Part I 为 184,589 行，Part II 为 216,820 行。**减少率 =（基点值 − 候选值）÷ 基点值 × 100%。** 不通过压行、内联、改变声明种类、转移代码或放宽题设取得表面收益。

### 5　怎样判断论文确实缩短

论文请同时给出前后页码、引理编号及删去的关键论证。保持字号、页边距、宏包和编译方式一致。移入附录的内容仍计入篇幅。PDF 和 Lean 分开计量，只有论文确实重编后才更新页数。

## 一个已经核验的例子

第 9 轮在 Part I 直接选取有效回归的对角序列，绕开最小回归距离的中间结论。在 Part II 对单个活跃临界点取见证，从临界值出发直接寻找最早正命中，并复用同一超滤子排除早返。

| 指标 | [入库基线](https://github.com/zhangchi-chen/NILF-Simplification/tree/83d743aa50654fe62cfe37ae260fd33ab77c4896) | [第 8 轮](https://github.com/zhangchi-chen/NILF-Simplification/tree/bb66ca94a7dc71a15028eeabec827a1a4cc5366a) | 第 9 轮 | 第 9 轮净减少 |
|---|---:|---:|---:|---:|
| Part I 最长链 | 97 | 86 | 84 | 2 层 |
| Part II 最长链 | 85 | 69 | 65 | 4 层 |
| 双核心可达定理去重 | 16,778 | 16,497 | 16,470 | 27 个 |
| 两篇 Lean 有效行 | 404,641 | 401,595 | 401,409 | 186 行 |

这四项分别记录，不能相加成“数学难度下降百分比”。历史数据可查[逐轮台账](https://github.com/zhangchi-chen/NILF-Simplification/blob/progress/rounds.json)和[本轮源码差异](https://github.com/zhangchi-chen/NILF-Simplification/compare/bb66ca94a7dc71a15028eeabec827a1a4cc5366a...a366056af969a2fe4a0d96390ccabd5cef26d436)。

## 两个可以马上尝试的问题

- **Part I · 面积估计。** 阅读[拉伸构造](https://github.com/zhangchi-chen/NILF-Simplification/blob/a366056af969a2fe4a0d96390ccabd5cef26d436/NILF-Short/lean/MathGenome/Internal/ExponentialMapsRigidity/YeChenExp/LSelectedStretch.lean)与[标签恢复](https://github.com/zhangchi-chen/NILF-Simplification/blob/a366056af969a2fe4a0d96390ccabd5cef26d436/NILF-Short/lean/MathGenome/Internal/ExponentialMapsRigidity/YeChenExp/LRecoverLabels.lean)。最终矛盾只需要严格的面积增益。能否直接证明一个固定拉伸倍数已经足够，同时保留映射的单射性和所需的测度估计？
- **Part II · 首次进入。** 对照[中间时刻的估计](https://github.com/zhangchi-chen/NILF-Simplification/blob/a366056af969a2fe4a0d96390ccabd5cef26d436/NILF-Short/lean/MathGenome/Internal/RationalMapsRigidity/YeChenII/Histories/HiIntermediate.lean)和[首次命中的证明](https://github.com/zhangchi-chen/NILF-Simplification/blob/a366056af969a2fe4a0d96390ccabd5cef26d436/NILF-Short/lean/MathGenome/Internal/RationalMapsRigidity/YeChenII/Histories/HiFirstVisit.lean)。能否从首次命中的极小性直接推出下游所需的不等式？若不能，给出说明哪个额外假设不可缺少的反例。

## 如何参与和署名

1. **先选一个问题。** 在 [Issues](https://github.com/zhangchi-chen/NILF-Simplification/issues) 中认领或新建任务，写清论文位置、目标定理和基点的完整提交 SHA。欢迎同一问题的独立路线。
2. **提交可以复核的材料。** 纸笔推导可直接放在 Issue。Lean 贡献者可派生仓库，在独立分支提交 [PR](https://github.com/zhangchi-chen/NILF-Simplification/pulls)，注明所依赖的已验证候选和自己的改动范围。主分支保留入库基线，最新进度见 [progress](https://github.com/zhangchi-chen/NILF-Simplification/tree/progress)。
3. **维护者复核并记录贡献。** 核对命题、假设、证明忠实性、受影响模块编译、去注释重编、内核重放和公理集。只接受标准公理 `propext`、`Classical.choice`、`Quot.sound`，不接受占位证明。组合方案重新测量，重叠收益只计一次。记录原 Issue、PR、提交和各参与者的具体工作。
4. **区分数学成果与折线图。** 本期目标可以分别完成。现有代码折线图还要求自有源码加权分严格下降、完整导入范围和审计范围的加权分均不增加。经复核的结构改进和新证明可以在独立研究记录中展示。详见[整合与署名规则](https://github.com/zhangchi-chen/NILF-Simplification/blob/progress/INTEGRATE.md)。

### 可复制的提交模板

```text
论文、章节、目标定理
比较基点 SHA 和候选 SHA（纸笔稿写版本日期）
旧证明经过哪些步骤
新证明如何替代，哪些步骤消失或新增
依赖定理数、最长链、有效行或页数的前后值（未测请注明）
例外、反例测试、尚存缺口
已执行的检查、复核方式
想法、证明、形式化、审阅的贡献者及原始链接
```

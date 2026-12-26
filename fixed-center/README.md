# Part I 无不变线场的另一条证明

[新入口 FixedRecords.lean](../NILF-Short/lean/MathGenome/Internal/ExponentialMapsRigidity/FixedCenter/FixedRecords.lean) · [全部七个模块](../NILF-Short/lean/MathGenome/Internal/ExponentialMapsRigidity/FixedCenter) · [核验数据](evidence.json)

对指数族，`YeChenExp.FixedFinish.fixed_center_nilf` 证明了与 `YeChenExp.no_invariant_line_fields` 相同的 Lean 命题。两者的类型均为 `Specs.YeChenExp.NoInvariantLineFields.no_invariant_line_fields_type`。本研究分支保留 [short-10](https://github.com/zhangchi-chen/NILF-Simplification/tree/57eb34bf440027f93828f8d9e23d7c1c609a6d71) 的所有源码，单独加入固定中心路线。它与前半部共用回归记录和环带几何，改写了从这些记录到最终面积矛盾的推导。此稿经 AI 辅助推导与形式化，欢迎独立数学复核。

| 同一 Part I 命题 | short-10 | 固定中心 |
|---|---:|---:|
| 可达的项目定理 | 8,102 | 7,898 |
| 最长直接定理依赖链，按节点数 | 82 | 78 |
| 并列最长路径 | 1,200 | 1,200 |

逐项比较，262 条原依赖退出，58 条依赖进入，净减 **204 条**。27 个模块不再为这个入口提供可达定理。其中仍有模块由其他声明或传递导入保留。两版并存使自有 Lean 源码增加 **1,661 有效行**。这个分支未计入主看板，也没有改变 Part II 的证明。

## 为什么一个周期够用

旧路线中，随着指标选择相互竞争的盘，还要控制相应的伸缩、穿越和标签恢复。这里先固定首入分布支撑上的一个中心，求得带严格余量的局部估计。等每个中心都能选定尺度后，才对整个支撑取有限覆盖。

**单周期估计。** 在右半平面上考虑单叶极限图 $F$。从场的不变性得到某个 $0<t\leq 1$，使得 $F'(z-it)/F'(z)$ 为实数。这个全纯函数是常数，所以 $F''/F'$ 有周期 $it$。对其作坐标变换，用单叶函数导数估计及周期函数在尖点的衰减，再用中值定理估计 $\log |F'|$ 在 $[1,1.01]$ 上的变化。所需的定量结论是

$$
1.01\left|\frac{F'(1.01)}{F'(1)}\right|^2>1.002.
$$

有限极限深度 $\kappa\geq 1$ 时，向内回归的两个长度之一等于 1，取 $t=1/\kappa$ 即可。无限深度时取 $t=1$。在这一步用到一个周期就够了。见 [SinglePeriod](../NILF-Short/lean/MathGenome/Internal/ExponentialMapsRigidity/FixedCenter/SinglePeriod.lean)、[ProofGain](../NILF-Short/lean/MathGenome/Internal/ExponentialMapsRigidity/FixedCenter/ProofGain.lean) 和 [FixedGain](../NILF-Short/lean/MathGenome/Internal/ExponentialMapsRigidity/FixedCenter/FixedGain.lean)。

**先取极限，再固定尺度。** 对每个支撑点，从连续回归记录构造向内的坐标图。同一截面的模长估计提供标记深度下界，复位置估计用来排除较早路径的穿越。在联合超滤子上先取得小位移和严格面积增益，再固定一行尺度。这样无需在某个固定行上同时实现趋近极限的全部精度。见 [SectionDepth](../NILF-Short/lean/MathGenome/Internal/ExponentialMapsRigidity/FixedCenter/SectionDepth.lean) 和 [RowGeometry](../NILF-Short/lean/MathGenome/Internal/ExponentialMapsRigidity/FixedCenter/RowGeometry.lean)。

**只恢复标签。** 取有限覆盖后按结束时间优先选标签。若两个端点相同而标签不同，较早标签给出的命中可沿另一条路径传回源点，违反标签的最早性。因此端点相同必有相同标签，可直接应用已有面积公式。取正有限面积的紧源集 $E$、其中面积至少为 $0.999|E|$ 的子集 $S$，以及足够薄的开邻域 $G$。小位移保证端点落入 $G$，从而

$$
1.002\cdot 0.999 |E|\leq 1.002 |S|\leq |G| < 1.002\cdot 0.999 |E|.
$$

开邻域可以这样选，因为 $1.002\cdot 0.999=1.000998>1$。见 [FiniteArea](../NILF-Short/lean/MathGenome/Internal/ExponentialMapsRigidity/FixedCenter/FiniteArea.lean)。

## 怎样复核

[CompareProofs.lean](CompareProofs.lean) 在同一环境中检查两条定理的类型完全相同，遍历声明的类型与证明体，并检查新证明不依赖原 NILF、原 `no_standing` 及其条件版。原最长链上的 `chooseRecordRow`、`competitionCover`、`competitionSelectedStretch`、`competitionRecoversLabels`、`competitionAreaBound` 都已退出新入口的可达集。仍可达的有 `consecutiveRecordTranslations`、`entrySupport_subset_closedSingularSet`、`commonInverseRadius` 和 `fixed_disk_vanishing_area`。没有声称完全去掉宽度或仿射技术。

以 short-10 的已核验对象为基础，七个新模块分别按原文和去注释两版重新编译。两次均用仓库原有的 [Kernel.lean](../NILF-Short/audit/incremental/Kernel.lean) 从不含这七个模块的初始环境重放，均通过 96 个安全声明，排除项为零。对 19 个关键声明检查公理，仅出现 `propext`、`Classical.choice`、`Quot.sound`。这是增量核验，使用同一个 Lean 内核。英文稿未改，数学审阅和文献优先权判断另行进行。

在这个分支的根目录使用 Lean 4.35.0 和 Python 3.10 以上版本。需已安装并可用锁定的 Lake 依赖。第二条命令同时构建比较所需的原始入口。

```sh
cd NILF-Short/lean
lake build MathGenome.Internal.ExponentialMapsRigidity.FixedCenter.FixedRecords MathGenome.ExponentialMapsRigidity MathGenome.RationalMapsRigidity MathGenome.Internal.ExponentialMapsRigidity.Formalized MathGenome.Internal.RationalMapsRigidity.Formalized
lake env python ../../fixed-center/recheck.py
```

[复核脚本](recheck.py) 检查已构建的原文版对象及源文件指纹、内核重放、公理、命题类型、可达集和最长路径。去注释版的单独构建结果记录在数据文件中。可达集计数包括项目中的辅助定理，最长链只数直接定理依赖，二者都没有换算成论文页数。

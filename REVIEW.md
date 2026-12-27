# NILF 证明简化回顾 · 第 1 至 17 轮

[进度看板](README.md)　·　[第 17 轮 Lean 源码](https://github.com/zhangchi-chen/NILF-Simplification/tree/2d142c0288b98a501b289d45f2d2079257960941)　·　[与上一轮比较](https://github.com/zhangchi-chen/NILF-Simplification/compare/91207f8a5278f6c63ba6c168eea8ddebadc18ad5...2d142c0288b98a501b289d45f2d2079257960941)　·　[与第 1 轮比较](https://github.com/zhangchi-chen/NILF-Simplification/compare/83d743aa50654fe62cfe37ae260fd33ab77c4896...2d142c0288b98a501b289d45f2d2079257960941)

研究对象是指数映射的无不变线场定理（Part I）和有理映射的可测刚性定理（Part II）。两条证明的最长依赖链分别从 **97 层缩至 46 层**、从 **85 层缩至 41 层**。双曲性开稠密的两个结论也逐轮复核。

| 指标 | 第 1 轮 → 本轮 | 相对上轮 |
|---|---:|---:|
| Part I 最长链 | 97 → 46（缩短 52.6%） | 减少 2 层 |
| Part II 最长链 | 85 → 41（缩短 51.8%） | 减少 3 层 |
| 双核心可达项目定理，合并去重 | 16,778 → 16,058（减少 720） | 减少 47 个 |
| 两篇自有 Lean 有效行 | 404,641 → 395,360（减少 9,281） | 减少 271 行 |

![各轮最长依赖链与双核心累计少依赖的项目定理数，第 2 轮缺测](depth.png)

**为什么同时看这三项？** 前六轮共省下 2,461 行，两条最长链都没有变。第 7 轮只省下 64 行，两条最长链却分别缩短了 8 层和 12 层。几条证明共用一个估计可以省下很多行。要让最长链缩短，还要让原来所有并列最长的推导都能更早到达已有结论。

## Part I　怎样从正面积得到矛盾

假设首次进入的源集 $E$ 有正面积，且 $E\subset D(0,R)$。关键是找出一块面积够大的子集，让它的像既必须很大，又必须留在一个固定的圆盘内。

**第 16 轮只做一次放大。** 选取 $N>1$ 使

$$N\,m(E)/2>\pi(R+1)^2.$$

选一个让位移、导数和穿越估计同时成立的时刻，取到 $S\subset E$ 且 $m(S)\ge m(E)/2$。位移小于 $1/2$，所以像仍在 $D(0,R+1)$ 内。穿越估计保证像点重合时能恢复相同的标签，于是对这一组局部坐标图做面积换元，得到

$$N\,m(E)/2\le N\,m(S)\le m(X(S))\le\pi(R+1)^2.$$

矛盾已经出现。原先需要沿整列极限再次恢复标签，现在只需在选中的时刻完成这一步。[查看第 16 轮面积反证](https://github.com/zhangchi-chen/NILF-Simplification/blob/91207f8a5278f6c63ba6c168eea8ddebadc18ad5/NILF-Short/lean/MathGenome/Internal/ExponentialMapsRigidity/YeChenExp/LContradiction.lean)

**第 17 轮直接读出面积放大率。** 第 16 轮取 $M=4N$，再用导数比偏离 1 不到 $1/2$ 推出面积放大率至少为 $N$。现在取 $M=N+1$，直接使用已有的雅可比行列式估计

$$|\mathrm{Jac}-M|<1/2\quad\Longrightarrow\quad \mathrm{Jac}>N.$$

这样就省去了对导数比再平方估计的步骤。先固定图，再取穿越界，最后选一个深度超过该界的指标。这个顺序保留了换元所需的标签条件。[查看第 17 轮同一处证明](https://github.com/zhangchi-chen/NILF-Simplification/blob/2d142c0288b98a501b289d45f2d2079257960941/NILF-Short/lean/MathGenome/Internal/ExponentialMapsRigidity/YeChenExp/LContradiction.lean#L75-L124)

**另两条值得单独阅读的短证**

- [第 5 轮](https://github.com/zhangchi-chen/NILF-Simplification/compare/f7e37b63ae37ca8d3b4357213977101523997617...5ebe76370254eb47c08a9f542c755ebbe7ac49c5)　在紧的不变集上最小化双曲位移。若最小值为正，Schwarz–Pick 不等式必须取等，迫使映射满射，与像相对紧矛盾。最小值只能为零，从而得到不动点。此处省去了 Brouwer 不动点定理和迭代收敛论证。
- [第 14 轮](https://github.com/zhangchi-chen/NILF-Simplification/compare/0086518f7856c66ce2be5b1d8b4914b3c7252e19...39d929bddbc853dfab12f26b9a898df97e9f7d3f)　在同一圆盘内两次使用 Rouché 定理。先数出 $N$ 个不同的不动点，再构造一个保留这 $N$ 个零点且在原点多出一个零点的扰动。第二次计数却仍只得到 $N$ 个。这样绕开了商在零点的延拓，第一次计数仍用到周期点的排斥性。

## Part II　哪些全局估计可以绕开

**[第 15 轮](https://github.com/zhangchi-chen/NILF-Simplification/compare/39d929bddbc853dfab12f26b9a898df97e9f7d3f...63c6fcbf21c23c3d335538025285e1eb0bb2d4dd)　用最小性省去逐层归纳。** 在所有有限复合覆盖中，选取重合参数对最少的提升。若它仍是非零伦闭路，再做一次分离即可严格减少重合对，矛盾。这里仍用到单步的 Jordan 曲线分离论证。

**[第 16 轮](https://github.com/zhangchi-chen/NILF-Simplification/compare/63c6fcbf21c23c3d335538025285e1eb0bb2d4dd...91207f8a5278f6c63ba6c168eea8ddebadc18ad5)　看域外的一条曲线就够了。** 要证明 Green 函数在给定边界点趋零，可在域外找一个经过该点、至少含两个点的闭连通集。把开集扩大到它的补集，在含极点的单连通分支上用单位圆盘公式比较。对于解析边界，取经过该点的边界曲线。按距离截断时，取通向最近补点的测地线段。这两处省去了对整族区域先证统一幂律衰减的步骤。

**[第 17 轮](https://github.com/zhangchi-chen/NILF-Simplification/blob/2d142c0288b98a501b289d45f2d2079257960941/NILF-Short/lean/MathGenome/Internal/RationalMapsRigidity/YeChenII/Histories/RbPair.lean#L243-L272)　把截断写成两个 Green 函数之差。** 设 $D$ 是 $G_X$ 关于同一极点的高度 $M>0$ 的超水平域。域外作零延拓后，在极点以外有

$$G_D=\max(G_X-M,0),\qquad \min(M,G_X)=G_X-G_D.$$

在极点处，两项的对数奇性相消，差的连续延拓值恰好是 $M$。因此截断函数的能量和积分配对可直接套用已有的差函数公式，省去了另一套边界积分和测度计算。

同一轮还缩短了[回返时间的反证](https://github.com/zhangchi-chen/NILF-Simplification/blob/2d142c0288b98a501b289d45f2d2079257960941/NILF-Short/lean/MathGenome/Internal/RationalMapsRigidity/YeChenII/Returns/RtOrder.lean#L797-L825)。对所需精度，只用同一个圆盘上由正次迭代实现的一次近似反向平移。圆盘上的所有点必须共用同一迭代次数，逐点选择不足以推出矛盾。

## 逐轮索引

点击轮次查看与前一轮的差异。第 1 轮链接到入库源码。

| 轮次 | 关键变化 | I 链长 | II 链长 | 双核心定理 | 有效行 |
|---:|---|---:|---:|---:|---:|
| [1](https://github.com/zhangchi-chen/NILF-Simplification/tree/83d743aa50654fe62cfe37ae260fd33ab77c4896) | 入库基线 | 97 | 85 | 16,778 | 404,641 |
| [2](https://github.com/zhangchi-chen/NILF-Simplification/compare/83d743aa50654fe62cfe37ae260fd33ab77c4896...41313043269562e2c2c01bef09eebcc60e4e9801) | 半径控制位移，带宽排除零时刻 | 未测 | 未测 | 未测 | 404,445 |
| [3](https://github.com/zhangchi-chen/NILF-Simplification/compare/41313043269562e2c2c01bef09eebcc60e4e9801...9a8731b80886d507250cc6b3a69d5240b9a95e7c) | 共用凸域，Schwarz 引理给二次余项 | 97 | 85 | 16,758 | 404,256 |
| [4](https://github.com/zhangchi-chen/NILF-Simplification/compare/9a8731b80886d507250cc6b3a69d5240b9a95e7c...f7e37b63ae37ca8d3b4357213977101523997617) | 直接保留已有线场 | 97 | 85 | 16,671 | 404,243 |
| [5](https://github.com/zhangchi-chen/NILF-Simplification/compare/f7e37b63ae37ca8d3b4357213977101523997617...5ebe76370254eb47c08a9f542c755ebbe7ac49c5) | 最小化双曲位移 | 97 | 85 | 16,670 | 404,109 |
| [6](https://github.com/zhangchi-chen/NILF-Simplification/compare/5ebe76370254eb47c08a9f542c755ebbe7ac49c5...2673fd5ee299c4baadd51c9484bc9e2f8de7ba45) | 两种尺度共用扇区定理 | 97 | 85 | 16,590 | 402,180 |
| [7](https://github.com/zhangchi-chen/NILF-Simplification/compare/2673fd5ee299c4baadd51c9484bc9e2f8de7ba45...4ed8030abe6d2f8a2ad34216b016164dbc537a01) | 复归的面积估计与局部导数界 | 89 | 73 | 16,565 | 402,116 |
| [8](https://github.com/zhangchi-chen/NILF-Simplification/compare/4ed8030abe6d2f8a2ad34216b016164dbc537a01...bb66ca94a7dc71a15028eeabec827a1a4cc5366a) | 同一深度比较半径，局部仿射对应 | 86 | 69 | 16,497 | 401,595 |
| [9](https://github.com/zhangchi-chen/NILF-Simplification/compare/bb66ca94a7dc71a15028eeabec827a1a4cc5366a...a366056af969a2fe4a0d96390ccabd5cef26d436) | 对角选回归，临界值最早正命中 | 84 | 65 | 16,470 | 401,409 |
| [10](https://github.com/zhangchi-chen/NILF-Simplification/compare/a366056af969a2fe4a0d96390ccabd5cef26d436...57eb34bf440027f93828f8d9e23d7c1c609a6d71) | 固定盘面积消失，共用前缀极限 | 82 | 65 | 16,454 | 400,653 |
| [11](https://github.com/zhangchi-chen/NILF-Simplification/compare/57eb34bf440027f93828f8d9e23d7c1c609a6d71...f5c3617ec7ac1a8265abe7570b7f0d48485bae29) | 中心刚性与两套尺度比较 | 78 | 63 | 16,382 | 399,883 |
| [12](https://github.com/zhangchi-chen/NILF-Simplification/compare/f5c3617ec7ac1a8265abe7570b7f0d48485bae29...fa2b1f2b487e9dcc7cd7c88604ab08ef9d2c2442) | 局部逆支与单次单调性比较 | 72 | 60 | 16,303 | 398,352 |
| [13](https://github.com/zhangchi-chen/NILF-Simplification/compare/fa2b1f2b487e9dcc7cd7c88604ab08ef9d2c2442...0086518f7856c66ce2be5b1d8b4914b3c7252e19) | 标记轨道复用和扇区阻碍 | 69 | 57 | 16,280 | 397,394 |
| [14](https://github.com/zhangchi-chen/NILF-Simplification/compare/0086518f7856c66ce2be5b1d8b4914b3c7252e19...39d929bddbc853dfab12f26b9a898df97e9f7d3f) | 两次数零点，倒数坐标面积估计 | 63 | 52 | 16,186 | 396,867 |
| [15](https://github.com/zhangchi-chen/NILF-Simplification/compare/39d929bddbc853dfab12f26b9a898df97e9f7d3f...63c6fcbf21c23c3d335538025285e1eb0bb2d4dd) | 单逆支与最少重合对 | 57 | 47 | 16,171 | 396,400 |
| [16](https://github.com/zhangchi-chen/NILF-Simplification/compare/63c6fcbf21c23c3d335538025285e1eb0bb2d4dd...91207f8a5278f6c63ba6c168eea8ddebadc18ad5) | 一次放大与域外连通集 | 48 | 44 | 16,105 | 395,631 |
| [17](https://github.com/zhangchi-chen/NILF-Simplification/compare/91207f8a5278f6c63ba6c168eea8ddebadc18ad5...2d142c0288b98a501b289d45f2d2079257960941) | 雅可比下界、单次反向平移与截断配对 | 46 | 41 | 16,058 | 395,360 |

## 第 17 轮核验范围

本轮修改 52 个 Lean 文件，保留 114 条公开定理的原声明。先逐文件试编，再重建 168 个模块。核对 3,411 个模块的源码和构建对象后，对相对入库基线受影响的 539 个模块做内核重放。15 项检查全部通过，包括去注释试编、忠实性检查、全项检查、公理核对和联合导入。对上述 114 条定理逐名检查，使用的公理均为 `propext`、`Classical.choice`、`Quot.sound`。

内核重放检查了 15,048 个安全条目，其中含 165 个改名重复条目。另有两个历史遗留的部分递归辅助声明不参与重放。逐项比对确认它们的名称、宇宙参数、类型及定义体与上一版一致，安全声明没有引用它们。

## 数字的适用范围

- 最长链沿项目内定理的直接引用逐层计数，含首尾。引用到定义或外部库时停止。每轮的变化来自该轮全部改动，不能把整轮降幅归给单个例子。
- 可达定理数沿核心证明的依赖关系计算，含 Lean 自动生成的辅助定理。局部证明绕开一条通用引理后，其他证明仍可使用它。
- 有效行统计自有 Lean 代码，去掉注释、空行和公共依赖。链长和行数的降幅不能换算为论文页数的降幅。
- 这里只计入已核验的候选源码。平行研究方案和未通过全套核验的推导不叠加计分。正式合并情况以主分支为准。

[逐轮数据与校验摘要](rounds.json)　·　[核验方法](UPDATE.md)　·　[协作和署名](INTEGRATE.md)

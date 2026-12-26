# NILF 证明简化进度

[**合作者启动提示**](START.md)　·　[研究任务](https://github.com/zhangchi-chen/NILF-Simplification/issues)　·　[待整合 PR](https://github.com/zhangchi-chen/NILF-Simplification/pulls)　·　[实时队列与署名规则](INTEGRATE.md)

**第 11 轮已核验**　2026-12-27 02:31 UTC+08:00　[候选源码](https://github.com/zhangchi-chen/NILF-Simplification/tree/f5c3617ec7ac1a8265abe7570b7f0d48485bae29)　[与入库基线对比](https://github.com/zhangchi-chen/NILF-Simplification/compare/83d743aa50654fe62cfe37ae260fd33ab77c4896...f5c3617ec7ac1a8265abe7570b7f0d48485bae29)　[主分支](https://github.com/zhangchi-chen/NILF-Simplification/tree/main)

**研究目标为 Part I 无不变线场和 Part II 可测刚性。** 两个双曲开稠密结论继续接受回归检查。

核心证明的最长直接依赖链按定理节点计。相对入库基线，Part I **97 → 78**，Part II **85 → 63**。

两个核心结论可达的项目定理声明合并去重后，基线为 **16,778**，当前为 **16,382**，净减 **396**。

两篇全部自有 Lean 代码从 **404,641 行**减至 **399,883 行**，净减 **4,758 行**（1.176%）。四项回归合计可达定理数净减 316。

![相对基线累计减少的 Lean 有效行数。逐轮数据见下表。](trend.png)

## 最新简化

- Part I · 用已有的中心刚性排除固定中心的非平凡提升，省去重新选取勒贝格标记。小导数边界的计数只用固定圆盘上的局部极限。最长链 82 → 78，少依赖 53 个项目定理，净减 627 行。
- Part II · 在首次坏访问和更早的好访问处共用活动临界点的前缀引理，直接比较两套尺度。保留原有公开结论使这三份文件增加 224 行，回归与覆盖等证明省去 367 行。最长链 65 → 63，少依赖 19 个项目定理，净减 143 行。
- 双核心去重后少依赖 72 个项目定理，净减 770 个有效行。Part I 和 Part II 分别有 4,400 和 144 条并列最长路径。两个双曲开稠密结论的链长分别为 79 和 62。

[独立研究稿](research/README.md) · [Part II §17 已核验的另一条证明](research/Part-II/affine/README.md) 相对第 5 轮，刚性证明少依赖 377 个项目定理，增加 528 行自有代码，独立记录，不计入折线图。

另有 **14 个公共拓扑模块**退出导入范围，共 3,601 行。文件及指纹仍保留。两篇连同所需公共依赖相对基线共减少 **8,359 行**。折线图仅展示自有代码。

## 逐轮核验

| 轮次 · 提交 | Part I 行数 | Part II 行数 | 合计行数 | 本轮净减行数 | 累计净减行数 | 双核心可达定理数 | 重放模块数 |
|---|---:|---:|---:|---:|---:|---:|---:|
| 11 · [f5c3617](https://github.com/zhangchi-chen/NILF-Simplification/commit/f5c3617ec7ac1a8265abe7570b7f0d48485bae29) | 183,679 | 216,204 | 399,883 | 770 | **4,758** | 16,382 | 507 |
| 10 · [57eb34b](https://github.com/zhangchi-chen/NILF-Simplification/commit/57eb34bf440027f93828f8d9e23d7c1c609a6d71) | 184,306 | 216,347 | 400,653 | 756 | **3,988** | 16,454 | 458 |
| 9 · [a366056](https://github.com/zhangchi-chen/NILF-Simplification/commit/a366056af969a2fe4a0d96390ccabd5cef26d436) | 184,589 | 216,820 | 401,409 | 186 | **3,232** | 16,470 | 457 |
| 8 · [bb66ca9](https://github.com/zhangchi-chen/NILF-Simplification/commit/bb66ca94a7dc71a15028eeabec827a1a4cc5366a) | 184,699 | 216,896 | 401,595 | 521 | **3,046** | 16,497 | 457 |
| 7 · [4ed8030](https://github.com/zhangchi-chen/NILF-Simplification/commit/4ed8030abe6d2f8a2ad34216b016164dbc537a01) | 185,296 | 216,820 | 402,116 | 64 | **2,525** | 16,565 | 457 |
| 6 · [2673fd5](https://github.com/zhangchi-chen/NILF-Simplification/commit/2673fd5ee299c4baadd51c9484bc9e2f8de7ba45) | 185,379 | 216,801 | 402,180 | 1,929 | **2,461** | 16,590 | 178 |
| 5 · [5ebe763](https://github.com/zhangchi-chen/NILF-Simplification/commit/5ebe76370254eb47c08a9f542c755ebbe7ac49c5) | 186,059 | 218,050 | 404,109 | 134 | **532** | 16,670 | 165 |
| 4 · [f7e37b6](https://github.com/zhangchi-chen/NILF-Simplification/commit/f7e37b63ae37ca8d3b4357213977101523997617) | 186,138 | 218,105 | 404,243 | 13 | **398** | 16,671 | 60 |
| 3 · [9a8731b](https://github.com/zhangchi-chen/NILF-Simplification/commit/9a8731b80886d507250cc6b3a69d5240b9a95e7c) | 186,151 | 218,105 | 404,256 | 189 | **385** | 16,758 | 58 |
| 2 · [4131304](https://github.com/zhangchi-chen/NILF-Simplification/commit/41313043269562e2c2c01bef09eebcc60e4e9801) | 186,220 | 218,225 | 404,445 | 196 | **196** | 未测 | 55 |
| 1 · [83d743a](https://github.com/zhangchi-chen/NILF-Simplification/commit/83d743aa50654fe62cfe37ae260fd33ab77c4896) | 186,359 | 218,282 | 404,641 | 0 | **0** | 16,778 | 3,411 |

## 证明依赖与论文篇幅

| 主定理 | 基线可达定理数 | 当前可达定理数 | 基线最长链 | 当前最长链 |
|---|---:|---:|---:|---:|
| 核心 · I · NILF | 8,344 | 8,049 | 97 | 78 |
| 核心 · II · 刚性 | 8,434 | 8,333 | 85 | 63 |
| 回归 · I · 双曲性开稠密 | 7,846 | 7,641 | 98 | 79 |
| 回归 · II · 双曲性开稠密 | 9,827 | 9,717 | 84 | 62 |

可达定理数按联合审计统计，含 Lean 自动生成的辅助定理。各主定理共用部分结果，不能直接相加。最长链只沿项目定理的类型或证明项对其他项目定理的直接引用计数，包括两端，遇到定义或外部库即止。它能反映部分证明结构，无法衡量所有数学推理步骤。

| 论文 | 全文页数 | 正文引理数 | Lean 累计净减行数 |
|---|---:|---:|---:|
| [Part I](https://github.com/zhangchi-chen/NILF-Simplification/tree/f5c3617ec7ac1a8265abe7570b7f0d48485bae29/NILF-Short/papers/Part-I) | 106 | 42 | 2,680 |
| [Part II](https://github.com/zhangchi-chen/NILF-Simplification/tree/f5c3617ec7ac1a8265abe7570b7f0d48485bae29/NILF-Short/papers/Part-II) | 96 | 47 | 2,078 |

本系列只修改 Lean 文件。PDF 页数含参考文献，引理数按 main.tex 中未注释的 lemma 环境统计。两项均与入库基线相同。

## 改动记录

**第 11 轮**　2026-12-27　净减 770 行、72 个四项合并可达定理声明　[查看改动及作者](https://github.com/zhangchi-chen/NILF-Simplification/compare/57eb34bf440027f93828f8d9e23d7c1c609a6d71...f5c3617ec7ac1a8265abe7570b7f0d48485bae29)

- 本轮核心最长链为 Part I **82 → 78**，Part II **65 → 63**。箭头表示相对上轮的变化。
- 相对基线重放 507 个受影响模块，检查 13,896 个安全条目。

**第 10 轮**　2026-12-27　净减 756 行、19 个四项合并可达定理声明　[查看改动及作者](https://github.com/zhangchi-chen/NILF-Simplification/compare/a366056af969a2fe4a0d96390ccabd5cef26d436...57eb34bf440027f93828f8d9e23d7c1c609a6d71)

- 本轮核心最长链为 Part I **84 → 82**，Part II **65**。箭头表示相对上轮的变化。
- Part I · 直接用旋转排除和固定盘面积消失，证明标记首入支撑点不属于回归分量。由宽度下界构造这样的分量即得矛盾，省去先刻画闭奇异集和公共逆半径的步骤。链长 84 → 82，少依赖 10 个项目定理，净减 283 行。
- Part II · 在同一源坐标图中共用前缀极限和局部次数二的证明。前后缀都由正则逆芽给出小盘单射性，临界像估计直接取自二次极限。链长保持 65，少依赖 6 个项目定理，净减 473 行。
- 双核心去重后本轮减少 16 个项目定理。Part I 和 Part II 分别有 1,200 和 72 条并列最长路径。四个回归入口合计去重后少 19 个定理。
- 相对基线重放 458 个受影响模块，检查 12,348 个安全条目。

**第 9 轮**　2026-12-26　净减 186 行、27 个四项合并可达定理声明　[查看改动及作者](https://github.com/zhangchi-chen/NILF-Simplification/compare/bb66ca94a7dc71a15028eeabec827a1a4cc5366a...a366056af969a2fe4a0d96390ccabd5cef26d436)

- 本轮核心最长链为 Part I **86 → 84**，Part II **69 → 65**。箭头表示相对上轮的变化。
- Part I · 用同一条对角序列选取有效回归，从前向单叶盘和无陷获直接排除重合，免去最小回归距离与全套宽度估计。复用已有逆芽极限定理。链长 86 → 84，可达项目定理少 13 个，净减 110 行。
- Part II · 对单个活跃临界点取见证，从临界值出发直接选最早正命中。排除早返时复用同一超滤子和场极限。链长 69 → 65，可达项目定理少 14 个，净减 76 行。
- 实测两篇分别有 1200 和 72 条并列最长路径。双核心去重后本轮减少 27 个定理，较第 6 轮少 120 个。新证明探索单独核验，未计入本轮。
- 相对基线重放 457 个受影响模块，检查 12,281 个安全条目。

**第 8 轮**　2026-12-26　净减 521 行、68 个四项合并可达定理声明　[查看改动及作者](https://github.com/zhangchi-chen/NILF-Simplification/compare/4ed8030abe6d2f8a2ad34216b016164dbc537a01...bb66ca94a7dc71a15028eeabec827a1a4cc5366a)

- 本轮核心最长链为 Part I **89 → 86**，Part II **73 → 69**。箭头表示相对上轮的变化。
- Part I · 用末端导数估计直接控制小宽度对应的回归尺度。在同一深度比较避盘下界和拼图半径上界，省去陷获论证。可数性只在需要的截断层使用。最长链 89 → 86，少依赖 60 个项目定理，净减 597 行。
- Part II · 从两个开集的像相交直接取得局部仿射对应，用一次可数弧覆盖同时控制非切向极限和模长。穿孔论证只需同轨性。最长链 73 → 69，少依赖 8 个项目定理，增加 76 行。
- 与第 6 轮相比，两篇最长链分别缩短 11.34% 和 18.82%。当前有 1,200 条和 72 条并列最长路径，其中分别有 45 和 54 个定理出现在该篇每条最长路径上。
- 相对基线重放 457 个受影响模块，检查 12,297 个安全条目。

**第 7 轮**　2026-12-26　净减 64 行、25 个四项合并可达定理声明　[查看改动及作者](https://github.com/zhangchi-chen/NILF-Simplification/compare/2673fd5ee299c4baadd51c9484bc9e2f8de7ba45...4ed8030abe6d2f8a2ad34216b016164dbc537a01)

- 本轮核心最长链为 Part I **97 → 89**，Part II **85 → 73**。箭头表示相对上轮的变化。
- Part I · 用闭奇异集在零点的聚性直接选出遗漏值。用补集面积控制亏损，对不再命中的前向不变集直接证明复归。半盘导数界和紧支撑积分替代了两点估计与局部可积性证明。最长链 97 → 89，少依赖 18 个项目定理，净减 83 行。
- Part II · 用 Cauchy 估计直接控制导数，按需取 Green 函数的存在性与正则点损失界。首入测试按落点选择第二个尺度，合并圆内和圆周两种转移。最长链 85 → 73，少依赖 7 个项目定理，增加 19 行。
- 本轮重编 451 个模块。9 个未改文件的警告日志均由上一版复现。重放排除 treeCenter._unsafe_rec，与第 6 轮的名称、类型和定义体一致，无安全声明引用。
- 相对基线重放 457 个受影响模块，检查 12,349 个安全条目。

**第 6 轮**　2026-12-26　净减 1,929 行、80 个四项合并可达定理声明　[查看改动及作者](https://github.com/zhangchi-chen/NILF-Simplification/compare/5ebe76370254eb47c08a9f542c755ebbe7ac49c5...2673fd5ee299c4baadd51c9484bc9e2f8de7ba45)

- 本轮核心最长链为 Part I **97**，Part II **85**。
- Part I · 命题 22.1 直接使用已有的带符号返回时间群定理，省去按命中集面积分情况，以及对最近返回、加倍估计和群作用的重复证明。净减 680 行，NILF 少依赖 34 个项目定理。
- Part II · 正尺度与小尺度共用边界扇区定理，排除至多两个例外方向，省去两套重复的几何构造。净减 1,249 行，刚性结论少依赖 46 个项目定理。
- 相对基线重放 178 个受影响模块，检查 3,995 个安全条目。

**第 5 轮**　2026-12-26　净减 134 行、1 个四项合并可达定理声明　[查看改动及作者](https://github.com/zhangchi-chen/NILF-Simplification/compare/f7e37b63ae37ca8d3b4357213977101523997617...5ebe76370254eb47c08a9f542c755ebbe7ac49c5)

- 本轮核心最长链为 Part I **97**，Part II **85**。
- Part I · 在紧的不变集上最小化双曲位移。若极小位移为正，Schwarz–Pick 等号迫使满射，与像相对紧矛盾。省去 Brouwer 和迭代收敛，净减自有源码 79 行，NILF 少依赖 4 个项目定理。
- Part II · 直接搬运角模型与几乎处处不变性，不再对共轭映射重证 Fatou 集为空及第二次调用正则性。净减 55 行。多了可达的辅助声明，本轮刚性入口的可达定理总数增加 3 个。
- 相对基线重放 165 个受影响模块，检查 3,742 个安全条目。

**第 4 轮**　2026-12-26　净减 13 行、0 个四项合并可达定理声明　[查看改动及作者](https://github.com/zhangchi-chen/NILF-Simplification/compare/9a8731b80886d507250cc6b3a69d5240b9a95e7c...f7e37b63ae37ca8d3b4357213977101523997617)

- 本轮核心最长链为 Part I **97**，Part II **85**。
- Part I · 已知不变线场时直接保留该系数。变形得到非双曲参数圆盘后，只取周期点排斥和 Julia 集为全平面，省去借周期点运动重建第二个线场。NILF 少依赖 87 个项目定理。
- Part I · 密度证明复用非双曲内点给出线场的引理。逆向构造在这里仍有用，四项合并去重后的定理数不变。
- 相对基线重放 60 个受影响模块，检查 1,358 个安全条目。

**第 3 轮**　2026-12-26　净减 189 行、10 个四项合并可达定理声明　[查看改动及作者](https://github.com/zhangchi-chen/NILF-Simplification/compare/41313043269562e2c2c01bef09eebcc60e4e9801...9a8731b80886d507250cc6b3a69d5240b9a95e7c)

- 本轮核心最长链为 Part I **97**，Part II **85**。
- Part I · §20.4　标签恢复和面积估计共用同一个凸域。选中标签的点集等于命中集扣除所有更早的命中集。
- Part II · Koenigs 线性化　对映射和差商各用一次 Schwarz 引理，直接得到一致二次余项界，省去估计二阶导数的步骤。
- Part II · 周期乘子　把周期切成两段，用复数乘法交换律统一换坐标和沿周期移动。此处简化用于双曲性开稠密定理。
- 相对基线重放 58 个受影响模块，检查 1,348 个安全条目。

**第 2 轮**　2026-12-26　净减 196 行、14 个四项合并可达定理声明　[查看改动及作者](https://github.com/zhangchi-chen/NILF-Simplification/compare/83d743aa50654fe62cfe37ae260fd33ab77c4896...41313043269562e2c2c01bef09eebcc60e4e9801)

- Part I · 推论 11.2　用统一的共形半径上界控制相对位移，省去按终点是否向左逃逸的分类讨论。
- Part II · 分离历史　用完整带的宽度估计直接排除零时刻，省去重新构造两个端点。
- 相对基线重放 55 个受影响模块，检查 1,135 个安全条目。

[第 1 轮 · 基线中的八段证明改写](https://github.com/zhangchi-chen/NILF-Simplification/blob/83d743aa50654fe62cfe37ae260fd33ab77c4896/NILF-Short/proofs.md)　·　[原始核验记录](https://github.com/zhangchi-chen/NILF-Simplification/tree/83d743aa50654fe62cfe37ae260fd33ab77c4896/NILF-Short/audit)

## 统计口径

- 两篇按公开入口统计自有 Lean 源码，包含规格与实现。去掉注释、空行和共享库，每个剩余物理行只计一次。压行也会影响行数，需要结合上面的数学改动判断。
- 基线全量重放 3,411 个模块。后续轮次重放受影响模块，其余缓存核对指纹。原始计分数据保留在 JSON 中用于复核。
- 这里只列经本地审核并同步的候选。刷新页面可查看更新。未核验的推送、平行备选和失败的尝试不入图。正式合并情况请查主分支。

[机器可读记录与校验摘要](rounds.json)　·　[维护说明](UPDATE.md)

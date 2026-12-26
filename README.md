# NILF 证明简化进度

[**合作者启动提示**](START.md)　·　[研究任务](https://github.com/zhangchi-chen/NILF-Simplification/issues)　·　[待整合 PR](https://github.com/zhangchi-chen/NILF-Simplification/pulls)　·　[实时队列与署名规则](INTEGRATE.md)

**第 4 轮已核验**　2026-12-26 16:12 UTC+08:00　[候选源码](https://github.com/zhangchi-chen/NILF-Simplification/tree/f7e37b63ae37ca8d3b4357213977101523997617)　[与入库基线对比](https://github.com/zhangchi-chen/NILF-Simplification/compare/83d743aa50654fe62cfe37ae260fd33ab77c4896...f7e37b63ae37ca8d3b4357213977101523997617)　[主分支](https://github.com/zhangchi-chen/NILF-Simplification/tree/main)

**研究目标为 Part I 无不变线场和 Part II 可测刚性。** 两个双曲开稠密结论继续接受回归检查。

两个核心结论可达的项目定理声明合并去重后，基线为 **16,778**，当前为 **16,671**，净减 **107**。

两篇全部自有 Lean 代码从 **404,641 行**减至 **404,243 行**，净减 **398 行**（0.098%）。四项回归合计可达定理数净减 24。

![相对基线累计减少的 Lean 有效行数。逐轮数据见下表。](trend.png)

## 最新简化

- Part I · 已知不变线场时直接保留该系数。变形得到非双曲参数圆盘后，只取周期点排斥和 Julia 集为全平面，省去借周期点运动重建第二个线场。NILF 少依赖 87 个项目定理。
- Part I · 密度证明复用非双曲内点给出线场的引理。逆向构造在这里仍有用，四项合并去重后的定理数不变。

## 逐轮核验

| 轮次 · 提交 | Part I 行数 | Part II 行数 | 合计行数 | 本轮净减行数 | 累计净减行数 | 四项可达定理数 | 重放模块数 |
|---|---:|---:|---:|---:|---:|---:|---:|
| 4 · [f7e37b6](https://github.com/zhangchi-chen/NILF-Simplification/commit/f7e37b63ae37ca8d3b4357213977101523997617) | 186,138 | 218,105 | 404,243 | 13 | **398** | 18,609 | 60 |
| 3 · [9a8731b](https://github.com/zhangchi-chen/NILF-Simplification/commit/9a8731b80886d507250cc6b3a69d5240b9a95e7c) | 186,151 | 218,105 | 404,256 | 189 | **385** | 18,609 | 58 |
| 2 · [4131304](https://github.com/zhangchi-chen/NILF-Simplification/commit/41313043269562e2c2c01bef09eebcc60e4e9801) | 186,220 | 218,225 | 404,445 | 196 | **196** | 18,619 | 55 |
| 1 · [83d743a](https://github.com/zhangchi-chen/NILF-Simplification/commit/83d743aa50654fe62cfe37ae260fd33ab77c4896) | 186,359 | 218,282 | 404,641 | 0 | **0** | 18,633 | 3,411 |

## 证明依赖与论文篇幅

| 主定理 | 基线可达定理数 | 当前可达定理数 | 基线最长链 | 当前最长链 |
|---|---:|---:|---:|---:|
| 核心 · I · NILF | 8,344 | 8,241 | 97 | 97 |
| 核心 · II · 刚性 | 8,434 | 8,430 | 85 | 85 |
| 回归 · I · 双曲性开稠密 | 7,846 | 7,833 | 98 | 98 |
| 回归 · II · 双曲性开稠密 | 9,827 | 9,819 | 84 | 84 |

可达定理数按联合审计统计，含 Lean 自动生成的辅助定理。各主定理共用部分结果，不能直接相加。最长链只沿项目定理的类型或证明项对其他项目定理的直接引用计数，包括两端，遇到定义或外部库即止。它能反映部分证明结构，无法衡量所有数学推理步骤。

| 论文 | 全文页数 | 正文引理数 | Lean 累计净减行数 |
|---|---:|---:|---:|
| [Part I](https://github.com/zhangchi-chen/NILF-Simplification/tree/f7e37b63ae37ca8d3b4357213977101523997617/NILF-Short/papers/Part-I) | 106 | 42 | 221 |
| [Part II](https://github.com/zhangchi-chen/NILF-Simplification/tree/f7e37b63ae37ca8d3b4357213977101523997617/NILF-Short/papers/Part-II) | 96 | 47 | 177 |

本系列只修改 Lean 文件。PDF 页数含参考文献，引理数按 main.tex 中未注释的 lemma 环境统计。两项均与入库基线相同。

## 改动记录

**第 4 轮**　2026-12-26　净减 13 行、0 个可达定理声明　[查看改动及作者](https://github.com/zhangchi-chen/NILF-Simplification/compare/9a8731b80886d507250cc6b3a69d5240b9a95e7c...f7e37b63ae37ca8d3b4357213977101523997617)

- 相对基线重放 60 个受影响模块，检查 1,358 个安全条目。

**第 3 轮**　2026-12-26　净减 189 行、10 个可达定理声明　[查看改动及作者](https://github.com/zhangchi-chen/NILF-Simplification/compare/41313043269562e2c2c01bef09eebcc60e4e9801...9a8731b80886d507250cc6b3a69d5240b9a95e7c)

- Part I · §20.4　标签恢复和面积估计共用同一个凸域。选中标签的点集等于命中集扣除所有更早的命中集。
- Part II · Koenigs 线性化　对映射和差商各用一次 Schwarz 引理，直接得到一致二次余项界，省去估计二阶导数的步骤。
- Part II · 周期乘子　把周期切成两段，用复数乘法交换律统一换坐标和沿周期移动。此处简化用于双曲性开稠密定理。
- 相对基线重放 58 个受影响模块，检查 1,348 个安全条目。

**第 2 轮**　2026-12-26　净减 196 行、14 个可达定理声明　[查看改动及作者](https://github.com/zhangchi-chen/NILF-Simplification/compare/83d743aa50654fe62cfe37ae260fd33ab77c4896...41313043269562e2c2c01bef09eebcc60e4e9801)

- Part I · 推论 11.2　用统一的共形半径上界控制相对位移，省去按终点是否向左逃逸的分类讨论。
- Part II · 分离历史　用完整带的宽度估计直接排除零时刻，省去重新构造两个端点。
- 相对基线重放 55 个受影响模块，检查 1,135 个安全条目。

[第 1 轮 · 基线中的八段证明改写](https://github.com/zhangchi-chen/NILF-Simplification/blob/83d743aa50654fe62cfe37ae260fd33ab77c4896/NILF-Short/proofs.md)　·　[原始核验记录](https://github.com/zhangchi-chen/NILF-Simplification/tree/83d743aa50654fe62cfe37ae260fd33ab77c4896/NILF-Short/audit)

## 统计口径

- 两篇按公开入口统计自有 Lean 源码，包含规格与实现。去掉注释、空行和共享库，每个剩余物理行只计一次。压行也会影响行数，需要结合上面的数学改动判断。
- 基线全量重放 3,411 个模块。后续轮次重放受影响模块，其余缓存核对指纹。原始计分数据保留在 JSON 中用于复核。
- 这里只列经本地审核并同步的候选。刷新页面可查看更新。未核验的推送、平行备选和失败的尝试不入图。正式合并情况请查主分支。

[机器可读记录与校验摘要](rounds.json)　·　[维护说明](UPDATE.md)

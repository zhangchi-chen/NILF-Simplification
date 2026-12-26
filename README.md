# NILF 证明简化进度

**已验证候选 · 第 3 轮**　2026-12-26 14:35 UTC+08:00　[查看源码](https://github.com/zhangchi-chen/NILF-Simplification/tree/9a8731b80886d507250cc6b3a69d5240b9a95e7c)　[与基线对比](https://github.com/zhangchi-chen/NILF-Simplification/compare/83d743aa50654fe62cfe37ae260fd33ab77c4896...9a8731b80886d507250cc6b3a69d5240b9a95e7c)　[主分支](https://github.com/zhangchi-chen/NILF-Simplification/tree/main)

![各轮相对入库基线的累计净省分数。下表提供完整数据。](trend.png)

两篇自有源码从 **410,057** 降至 **409,675**，净省 **382 分**（0.0932%）。四个主定理合并去重后，可达的项目定理声明从 18,633 降至 18,609，含自动生成的辅助定理。

## 最新简化

- Part I · §20.4　标签恢复和面积估计共用同一个凸域。选中标签的点集等于命中集扣除所有更早的命中集。
- Part II · Koenigs 线性化　对映射和差商各用一次 Schwarz 引理，直接得到一致二次余项界，省去估计二阶导数的步骤。
- Part II · 周期乘子　把周期切成两段，用复数乘法交换律统一换坐标和沿周期移动。此处简化用于双曲性开稠密定理。

## 逐轮核验

每个点对应一次完整候选的本地核验。下表的净省分数均相对于入库基线。同一条路线的后续修改按最新整库净值计算。

| 轮次 · 提交 | Part I 净省 | Part II 净省 | 总净省 | 自有分 | 含依赖分 | 审计分 | 可达定理 | 重放模块 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 · [9a8731b](https://github.com/zhangchi-chen/NILF-Simplification/commit/9a8731b80886d507250cc6b3a69d5240b9a95e7c) | 205 | 177 | **382** | 409,675 | 752,316 | 410,640 | 18,609 | 58 |
| 2 · [4131304](https://github.com/zhangchi-chen/NILF-Simplification/commit/41313043269562e2c2c01bef09eebcc60e4e9801) | 138 | 55 | **193** | 409,864 | 752,505 | 410,829 | 18,619 | 55 |
| 1 · [83d743a](https://github.com/zhangchi-chen/NILF-Simplification/commit/83d743aa50654fe62cfe37ae260fd33ab77c4896) | 0 | 0 | **0** | 410,057 | 752,698 | 411,022 | 18,633 | 3,411 |

## 改动记录

**第 3 轮**　2026-12-26　净省 189 分　[逐项查看提交及作者](https://github.com/zhangchi-chen/NILF-Simplification/compare/41313043269562e2c2c01bef09eebcc60e4e9801...9a8731b80886d507250cc6b3a69d5240b9a95e7c)

- 相对基线累计重放 58 个模块，检查 1,348 个安全条目。

**第 2 轮**　2026-12-26　净省 193 分　[逐项查看提交及作者](https://github.com/zhangchi-chen/NILF-Simplification/compare/83d743aa50654fe62cfe37ae260fd33ab77c4896...41313043269562e2c2c01bef09eebcc60e4e9801)

- Part I · 推论 11.2　用统一的共形半径上界控制相对位移，省去按终点是否向左逃逸的分类讨论。
- Part II · 分离历史　用完整带的宽度估计直接排除零时刻，省去重新构造两个端点。
- 相对基线累计重放 55 个模块，检查 1,135 个安全条目。

[第 1 轮 · 基线中的八段证明改写](https://github.com/zhangchi-chen/NILF-Simplification/blob/83d743aa50654fe62cfe37ae260fd33ab77c4896/NILF-Short/proofs.md)　·　[原始核验记录](https://github.com/zhangchi-chen/NILF-Simplification/tree/83d743aa50654fe62cfe37ae260fd33ab77c4896/NILF-Short/audit)

## 如何解读

- 图中曲线向上表示相对基线节省的分数增加。横坐标按核验轮次等距排列。每行去注释和行尾空白后，每 100 个字符或不足 100 个字符计 1 分。
- 自有分按两个公开入口去重。含依赖分计入本地公共模块。审计分覆盖六个核验入口的自有源码。百分比只衡量 Lean 源码规模。
- 基线全量重放 3,411 个模块。后续轮次重放受影响模块，其余缓存核对指纹。展示已验证的候选链，是否正式合并请查主分支。
- 维护者在本地审核后同步。刷新本页即可看到新一轮。未核验的推送、平行备选和失败的尝试不入图。

[机器可读记录与校验摘要](rounds.json)　·　[维护说明](UPDATE.md)

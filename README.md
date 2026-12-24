# NILF 证明简化协作

这里集中维护 Part I 和 Part II 的 Lean 证明与论文审阅稿。两篇共用同一个 MathGenome 依赖树。按文件夹分别修改，合并时一起检查。

**当前阶段**　可以并行提交 PR、在本地预览分数、使用离线择优原型。整合由维护者审核。GitHub 上尚未部署自动评测或自动合并服务。请从 `main` 新建分支，避免直接推送主线。

| 论文 | 阅读简化稿 | 修改论文 | 证明实现 | v2 投稿底稿 |
|---|---|---|---|---|
| Part I | [PDF](NILF-Short/papers/Part-I/main.pdf) | [TeX](NILF-Short/papers/Part-I/main.tex) | [YeChenExp](NILF-Short/lean/MathGenome/Internal/ExponentialMapsRigidity/YeChenExp) | [983Yzh 的指数映射库](https://github.com/983Yzh/exponential-hyperbolicity/tree/codex/no-invariant-line-fields/part-I-v2) |
| Part II | [PDF](NILF-Short/papers/Part-II/main.pdf) | [TeX](NILF-Short/papers/Part-II/main.tex) | [YeChenII](NILF-Short/lean/MathGenome/Internal/RationalMapsRigidity/YeChenII) | [983Yzh 的有理映射库](https://github.com/983Yzh/polynomial-rigidity-manuscript/tree/codex/no-invariant-line-fields/part-II-v2) |

[八段数学改写](NILF-Short/proofs.md) · [基线成绩](NILF-Short/README.md) · [核验说明](NILF-Short/verification.md) · [自动择优设计](NILF-Collab/README.md) · [任务列表](https://github.com/zhangchi-chen/NILF-Simplification/issues)

## 提交一条证明路线

1. [新建任务卡](https://github.com/zhangchi-chen/NILF-Simplification/issues/new?template=simplify.md)，写明论文位置和 Lean 声明。同一引理允许多个人独立尝试。已有任务可在其下说明自己的路线。
2. 克隆私库后从最新版 `main` 开分支。每条路线用一个 PR。互相依赖的多个文件一起提交。

```sh
gh repo clone zhangchi-chen/NILF-Simplification
cd NILF-Simplification
git switch -c try/my-name/part-ii-10-1
```

3. 进入 Lean 目录，在锁定工具链下构建。下例只构建目标模块及其依赖。首次运行需能取得锁定的依赖包。

```sh
cd NILF-Short/lean
lake build +MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.GenExp:olean
cd ../..
python -B score.py
```

4. 用 `git diff` 检查改动，只暂存自己修改的源码。推送分支后向 `main` 提交 [Pull Request](https://github.com/zhangchi-chen/NILF-Simplification/compare)，按模板说明删去了哪一步、是否需要配套证明、是否改变论文叙述。
5. 若数学路线改变，请附上相应 TeX 或替换段。投稿底稿由作者确认后再同步。请勿把终端日志、个人密钥、Lean 缓存或未经审核的审计结果提交进来。

## 计分和核验

`baseline/short-1` 标记本次起点。两篇自有源码分为 **410,057**，计入本地依赖的总分为 **752,698**，审计入口覆盖的自有源码分为 **411,022**。分数越低越短。`score.py` 给出相对起点的预览。改变文件清单、入口或依赖范围的方案需要另行复核。

`NILF-Short/` 中的报告、日志和校验清单来自入库前的封存版本。可在未修改的基线检出中运行 `python -B NILF-Short/verify.py --files`。修改证明后，这个命令应当报告指纹变化。不得通过更新基准文件替代对新证明的验证。

候选必须保持主结论、规格和允许的公理。复核时同时检查两个公开入口、六个审计入口、去注释构建、实际依赖和内核重放。对同一引理的互斥路线分别比较。对可兼容的 PR 必须重新评估组合后的完整源码。未独立验证的组合保持待评状态。

在未修改的基线上可运行下列离线例子。它们不会向 GitHub 写入。

```sh
python -B -m unittest discover -s NILF-Collab
python -B NILF-Collab/replay_example.py
```

请在此私库内讨论未公开的证明改写和作者审阅稿。

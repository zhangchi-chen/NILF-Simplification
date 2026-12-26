# 研究进度、整合与署名

[启动提示](START.md) · [研究任务](https://github.com/zhangchi-chen/NILF-Simplification/issues) · [开放 PR](https://github.com/zhangchi-chen/NILF-Simplification/pulls) · [核验曲线](README.md) · [追加操作](UPDATE.md)

## 三种进度，各有依据

| 状态 | 在哪里看 | 何时变化 |
|---|---|---|
| 数学研究 | Issue，写明本轮推导、失败原因或待证命题 | 参与者更新后，刷新 GitHub 可见 |
| 形式化候选 | Draft PR → Ready PR，显示最新 SHA 和改动 | 每次推送后更新。Ready 仅代表作者请求审阅 |
| 核验通过 | progress 分支的折线图、来源与改动记录 | 维护者完成整合、独立核验并同步后更新 |

只读监看不需要 GitHub Actions。使用 Python 3.10+ 和已登录的 GitHub CLI，在单独克隆的 progress 工作树中执行以下命令。若 gh 未在 PATH 中，可将环境变量 NILF_GH 指向可执行文件。

```sh
gh repo clone zhangchi-chen/NILF-Simplification NILF-board -- --branch progress --single-branch
cd NILF-board
python -B live.py --watch 90
```

每 90 秒重新读取 GitHub 上的开放问题和 PR。按 Ctrl+C 退出，省略 --watch 只查一次。输出包含任务链接或 PR 号、提交账号、完整 head SHA。脚本不会执行候选代码、发评论或合并。已记录来源的标记依据本地 rounds.json，查看最新署名时先在干净的看板克隆中执行 `git pull --ff-only` 再启动。维护者生成看板需保留完整证明历史，勿用上述单分支克隆进行整合。

## 研究优先级

1. 核心一为指数族 NILF。[Benini 定理 6.2](https://arxiv.org/pdf/1709.09869v2) 给出指数族的等价性。库中 NILF 和稠密性都利用 no_standing，等价性另见 LocalEquivalence.lean。
2. 核心二为有理映射的可测刚性，含柔性 Lattès 的正向分类。[McMullen 推论 3.7](https://dash.harvard.edu/bitstream/1/3597252/5/McMullen_ClassificatConformal.pdf) 说明线场猜想推出双曲稠密。Lean 的 EnMain.lean 从 regularJuliaField 结合参数约化等步骤推出密度，MainRigidity.lean 从 cl_forward 出发。两个结论都要重新检查。
3. 优先研究能删除整个中间构造的证明，特别是某个强引理只被用于较弱结论的情形。最长链和可达定理数只用于定位瓶颈。不能用缩短声明名、转移代码、弱化主定理或删去分类结论换取更小的数字。

## 如何整合

- **固定版本。** 维护者先检查问题及 PR 列表，按最新已验证候选固定整合基点，保存候选的 PR 号、作者、完整 SHA 与依赖。只审阅明确的 diff。PR 更新时重新核验。来自同一任务的两种证明可各自保留。
- **独立复核。** 只读检查文件清单和证明。候选中的脚本、宏、Lean 元编程和构建指令均须审阅。未知代码应在隔离环境、无凭据无网络条件下检查。未经信任的 PR 不进入带有 GitHub 凭据的构建，不根据 PR 自报的分数或测试结果发布。
- **分组比较。** 对 A、B 两个可以独立成立的改法，比较当前候选、加 A、加 B、加 A+B 四种状态。修改同一推理的互斥路线分别验证。必须配套的改法当作一组。先在临时工作树整合，保留原作者和提交来源。重叠收益以最终组合重测为准，不累加单项结果。候选多时先比较同一引理或共享依赖的组，不宣称取得全局最优。
- **判定收益。** 先保证规格、忠实性、公理、去注释构建、内核重放和四项回归都通过。审阅删掉的数学步骤、两个核心的依赖变化及可读性。兼顾实际行数和依赖范围。只改变双曲稠密推导的结果单列。若结构突破使代码暂时变长，保留 Issue 与独立候选供数学审阅。当前 board.py 仍要求既有三项计分检查通过，不能强塞进折线图。
- **发布。** 通过审核的组合在独立候选分支保留。把原 PR、原提交和数学说明写进看板。发布前重新读取源 PR 的 head 和目标基点，变化则暂停并重验。尽可能原子推送候选与 progress，核对远端。main 的最终合并由维护者决定。看板已记录不等同于已经合入 main。

## 维护者操作及可追溯性

执行 `python -B live.py`。从输出中取对应的版本标识，在 [追加操作](UPDATE.md) 的 --append 命令后为每个贡献 PR 增加一次 `--source PR号:账号:完整SHA`。脚本在追加时联网核对来源必须是本库向 main 提交且已脱离 Draft 的开放 PR，匹配提交账号和当前 head。来源已变、重复或缺失时应重新审查。脚本核对的是 PR 元数据，维护者另须确认实际采纳的改动和署名。

原 PR 作者只表明提交身份。请在 --note 中另列已获同意的数学想法、推导、Lean 实现与复核贡献，以及相关 Issue 编号。共同完成的工作可在 Git 提交中按本人提供的身份使用 Co-authored-by。保留独立发现和未采用方案的原始讨论，不按减掉的行数分配论文署名。

目前没有常驻云端评测器。维护者的本地任务运行期间可按轮查看新候选。任务停止后，GitHub 的问题和 PR 仍持续可用，已核验曲线由维护者依照 UPDATE.md 继续更新。

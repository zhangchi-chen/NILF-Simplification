# 维护进度看板

进度分支只保存可复核的简化记录和渲染工具。维护者在受信的本地环境更新，GitHub 展示公开进度。已打开的页面需要刷新。候选提交通过本地检查并同步时才加入一条记录，不监听合作者的日常推送。

[合作者启动提示](START.md) · [进度与整合](INTEGRATE.md)

在同一套核准对象上，将 Core.lean 与 Chain.lean 拷贝至本轮独立审计目录。以同版本 Lean 和正确的 LEAN_PATH 执行以下命令。两条命令都应成功，Core.log 中只有一个 ROOT Core 结果。示例使用 Python 将输出直接保存为字节，避免旧版 PowerShell 的 UTF-16 重定向。缺失时核心合并计数标为未测，不能用两个入口各自的定理数相加替代。

```sh
python -c "import subprocess, pathlib; pathlib.Path('Core.log').write_bytes(subprocess.check_output(['lean','-j2','Core.lean']))"
lean -j2 Chain.lean
```

请使用新目录，失败时不要沿用历史结果。第 1、3 轮分别用核对过的基线及候选对象复测。第 2 轮没有独立的合并计数。若本批采纳合作者 PR，请在 --append 时按 [整合说明](INTEGRATE.md) 传入 --source 并在数学说明中区分贡献。运行 `python -B -m unittest test_live` 可离线测试队列与来源核对。

## 数据与边界

1. 只追加与上一点有祖先关系的已验证提交。各轮从同一个固定基线计算，平行方案不能相加。独立备选需先在新的整合候选上重跑检查。
2. 审核者先核对数学变化、来源及公开规格，完成 Lean 编译、去注释检查、内核重放、联合导入、依赖、公理和计分。磁盘上的审核日志应来自受信的构建过程。脚本做一致性检查，不能代替独立的数学审核或抵御伪造日志。
3. 程序只读 Git 中的源码，按锁定的基线计分器复算各篇分数，核对有改动的文件及其编译记录，保留源码和证据文件的 SHA-256。它不执行候选仓库的程序。增删文件、修改规格、调整计分范围时应另行评审。
4. 提交仅包含生成后的看板和记录。不要上传缓存、密钥或完整本机日志。不要从日常推送中直接采信分数，也不要将本分支合入论文主线。

## 怎样复测长度

有效行数以固定基线的 own-I、own-II 为起点。用基线的 count_lines.py 去掉注释和空白行，对所有变更文件逐一计算净变化，再与各篇含公共依赖的 score.log 中 code_lines 变化交叉核对。两篇的公共依赖保持不变。可达定理数取自 joint-Reach.log 的四个入口与 Combined 行。论文页数读取经过源文件和 PDF 指纹核对的 pdf-check.json。

最长链单独测量。请先核对本轮所有 Lean 对象的指纹和导入路径，在本轮独立的审计目录中用同版本的 Lean 执行本分支的 Chain.lean。比如在已配置好 LEAN_PATH 的环境中，将 Chain.lean 拷贝至该目录后运行 `lean -j2 Chain.lean`。请勿复用旧的 theorem-edges.tsv。导出文件每行以定理名开头，后接它直接引用的项目定理，以制表符分隔。lengths.py 按拓扑顺序计算最长路径的节点数。只在台账保存长度与导出文件摘要。未导出时本轮标为未测，不沿用前值。第 1、3 轮已复测，第 2 轮未保留单独的对象缓存。

## 追加一轮

在同一个完整克隆中保留独立的 progress 工作树。当前环境位于 work/NILF-progress。使用 Python 3.10 以上版本和 Pillow。默认字体为 Windows 微软雅黑，其他系统可指定 NILF_FONT、NILF_FONT_BOLD 为中文字体路径。图中时间取候选提交的时间。

```powershell
# 在 progress 工作树内，替换为本轮实际值
python -B board.py --append <40位候选提交SHA> --audit ../simp/core/roundN --note "Part I · 具体改动" --note "Part II · 具体改动"
python -B board.py --check
git diff --stat
git add -- README.md trend.png rounds.json
git commit -m "Record verified NILF simplification"
```

审核目录沿用第二、三轮的格式，包含 audit.log、score.log、strip.log、kernel.log、kernel/queue.txt 和相应的联合与分篇检查日志。编译记录默认取同级 logs/next2.模块名.json。可用 --logs 指定目录。检查失败先查构建记录，不要手改分数或跳过检查。仅运行 `python -B board.py` 可由本地台账重新渲染。

若候选尚未推送，在共享的 Git 克隆中用一次 `git push --atomic origin try/codex/short-N:refs/heads/try/codex/short-N progress:refs/heads/progress` 同步两个分支。已在远端的候选只需单独推送 progress。发布前确认远端为 zhangchi-chen/NILF-Simplification（仓库 ID 1510062487），核对两条分支的远端提交与本地一致。不要强推。

## 复核不再需要的公共导入

自第 5 轮起，M123 通过 Schwarz–Pick 等号条件取得不动点。原来的 BrouwerConvex 导入以及它单独引入的其他拓扑模块已无用途。原仓库的 score.py 会对这一变化报停，保留该检查。对仍具有这项改变的后续候选，在 progress 完整工作树运行下列专门复核，再照常追加。

```sh
python -B review_scope.py <候选完整SHA> --audit ../simp/core/roundN
```

此命令只读取 Git 中的源码，以锁定的基线计数器分别遍历两篇和六个审计入口。先核对 3,411 个模块的文件清单和旧指标，要求两篇的自有模块集合、Part II 全部导入和所有未改动文件保持一致。仅容许 PointSetTopology 第 17 章指定的 7 对实现与规格脱离传递导入。把 BrouwerConvex 这条边补回图中，须精确恢复旧版各组导入。详细结果保存在本轮 scope.json，计数写入 score.log。board.py 在追加时会从 Git 独立重算，任何其他范围变化仍须另行审阅。六个审计入口和公开结论不变，继续核对未变对象指纹并对受影响模块执行内核重放。不要修改基线、候选计数器或审计清单。

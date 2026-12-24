# 复核方法与适用范围

## 可重复的步骤

根目录包含简化稿、两个 Lean 入口及其本地依赖、替换补丁、审计脚本和本次运行的记录。使用 Python 3.10 或更高版本及锁定的 Lean 4.35.0。Windows 上建议解压到短目录，保留 UTF-8 和原换行符。校验文件内容无需安装 Lean。

```sh
python -B verify.py --files
python -B stripped_rebuild.py --files
```

从源码独立重建须能取得 Lake 锁文件中的外部包，或在本地已有相同依赖。第一次构建可能耗时较长。以项目根目录为起点运行

```sh
cd lean
lake build
lake env python -B ../verify.py --kernel
cd ..
```

`verify.py` 为每次运行创建不同的临时日志目录。可指定 `--out` 指向未建的目录。`--only I`、`--only II` 或 `--only joint extra` 用于局部检查。`--kernel` 追加整个本地模块队列的重放。若复核去注释后的代码，在 `lean/` 中再运行

```sh
lake env python -B ../stripped_rebuild.py
```

该脚本复核 260 个受影响模块的去注释源码指纹，复制未改动依赖的本地编译产物到临时目录，再按依赖顺序重编译这 260 个模块。临时编译产物不覆盖源码树。本次实际以相同的去注释算法分批并行重编译，包内脚本按顺序重现。

## 和旧版本交叉比较

基线是同工作区的 `outputs/NILF-RC1/lean`。原始论文底稿是 `outputs/Hexagon-v2/Part-I/main.tex` 和 `Part-II/main.tex`。请用未修改的 RC1 作为输入，原版源文件和编译产物的指纹见 [baseline.csv](audit/baseline.csv)。

- 以当前目录为根，运行下方第一条命令重新计分。第三个参数指定单独的结果目录。输出应与 [scores.json](metrics/scores.json)、[changes.csv](metrics/changes.csv) 和 [not-imported.csv](metrics/not-imported.csv) 一致。
- 从另一个目录独立构建 RC1 后，可执行第二组命令逐项核对。把示例路径替换为绝对路径。`--baseline` 接收含有 `MathGenome/` 的编译输出目录。
- 原版 Fourier 的可展开别名只在跨版本比较时需要。脚本临时合并候选产物和 303 个旧依赖，读取原始声明数据，逐项调用 `Kernel.isDefEqGuarded`。生产库和完整内核重放均不加载这些旧依赖。

```sh
python -B metrics/measure.py /path/to/NILF-RC1/lean lean recount

cd lean
lake env python -B ../verify.py --only joint --baseline /path/to/NILF-RC1/lean/.lake/build/lib/lean
cd ..
```

若只想在 RC1 完整副本上应用改动，从该副本的 `lean/` 目录运行下列命令。原来多出的公共模块仍会留在副本，不会从公开入口导入。补丁已在临时 Git 仓库中实测，生成的 32 个文件与本包逐字节相同。

```sh
git -c core.autocrlf=false apply /path/to/NILF-Short/from-RC1.patch
```

## 本次实际执行的核验

1. 固定 Lean 4.35.0，提交 `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`，以及 Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`。对原始和新导入图取逆向可达集合的并集。全部 260 个受影响模块重新编译，未受影响模块复用已核对的本机对象。最终两个替换文件对其中 42 个模块产生影响，因此又单独编译和重放这 42 个模块。没有从零重建整个 Mathlib。
2. 去注释后再编一次，记录见 [常规编译](audit/build.csv) 与 [去注释编译](audit/stripped.csv)。表中每一行均为该模块在最终输入下的有效记录。15 条提示均在四个未改动的调用方，涉及未使用的 simp 参数、策略风格及可简化写法。改过的文件没有编译警告。
3. [Part I 的 Strict](audit/I/Strict.log) 核对 1,775 个类型和 533 个值，并检查错误参数交换、错换目标、删掉开放性或稠密性均被拒绝。[Part II 的 FullCheck](audit/II/FullCheck.log) 核对 2,220 个类型和 887 个值。另有 [Part I 全项](audit/I/AllTerms.log)、[Part II 全项](audit/II/AllTerms.log)、调用者及证明路线测试。
4. [跨版本检查](audit/compare/Compare.log) 逐项比较 3,995 个登记类型、1,420 个可比较的登记值，以及 7,644 个未重复计数的公开规格类型和 6,864 个相应定义值。证明体可以改变。此检查不要求每个旧私有辅助引理都存在。
5. [联合入口](audit/joint/Joint.log) 在同一环境中显示四个结论的公理。[依赖追踪](audit/joint/Reach.lean) 从类型、定义体、定理证明体等读取被引用常量并去重。`all` 含外部库，`mathgenome` 只计本地模块，`project` 只计两篇项目内部声明，`project_theorems` 限于其中的定理。与源码导入计分分别统计。
6. [完整重放](audit/kernel/Kernel.log) 从 [外部入口](audit/kernel/external.txt) 建立不含 MathGenome 的环境。按 [拓扑顺序](audit/kernel/queue.txt) 读取项目声明，拒绝新增公理、占位证明及未满足的本地依赖。对生成的同名声明换名重验。跳过 unsafe 或 partial 的辅助条目，再检验所有安全声明均无指向它们的引用。最后要求 [四个主定理](audit/kernel/required.txt) 全部存在。另附 [42 模块的增量重放](audit/incremental/Kernel.log)。
7. [两个附加推论与一个判据](audit/extra/) 在库外独立编译。它们不进入公开入口计分。另一个线段证明版本的记录位于 [alternative](alternative/)。
8. 论文用 pdfLaTeX 连续编译三次，对照 v2 的标签编号和定理环境顺序，检查未解析引用与 PDF 内部链接目标。见 [Part I](papers/Part-I/pdf-check.json) 和 [Part II](papers/Part-II/pdf-check.json)。

## 结果边界

Lean 正常编译与 `Lean.Replay` 都使用 Lean 自带的内核。外部路径中的 Lean、Mathlib 和锁定依赖构成信任基础。没有运行不同实现的独立内核，也没有提交给 RH 竞赛平台。基线比对验证形式化命题和定义的保留，不能替代作者对论文自然语言、先前引用及全部文字推导的审读。两个 PDF 已标明为 AI 辅助的内部审阅稿。

## 来源

保留论文的 Zihao Ye、Zhangchi Chen、Xuanxuan Zhao 三人署名，沿用 v2 对原始形式化工作的说明。本轮证明改写、代码改动和复核为 AI 辅助工作，不代表作者已经认可。MathGenome 基线修订为 `e549acf816baffd09ce39731528be695c2ac68dd`。请参阅 [原有第三方说明](lean/THIRD_PARTY_NOTICES.md)、[授权文件](lean/LICENSES/) 和 [Part II 来源记录](audit/Part-II-attributions.md)。[计分脚本](metrics/count_lines.py) 取自 [Open Challenges](https://github.com/open-challenges/shortest-riemann-hypothesis-proof/blob/main/scripts/count_lines.py)，Git blob 为 `eacf4ba9d68cd8c84f8e49aa5832574d07aa2014`，随附 [Apache 2.0 许可证](metrics/Challenge.LICENSE)。各来源沿用各自条款。

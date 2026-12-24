# 八段证明改了什么

下列页码对应简化稿。Lean 分数按改动涉及的完整模块计算，TeX 按替换范围内的非空白字符计算。两种数字衡量的是不同对象。

## Part I

| 位置 | 原 TeX → 新 TeX | 数学上的变化 |
|---|---:|---|
| 引理 3.3，第 7 页 | 734 → 481 | 用反分支的像包含关系直接交换两个滞后 |
| 推论 3.4，第 7 页 | 241 → 271 | 写清正向投影及所用内盘，这一段多 30 字符 |
| 命题 4.5，第 10 页 | 795 → 553 | 同伦只移动横坐标，删去角坐标提升 |
| 引理 7.1，第 18 页，证明见附录 B.3 第 77 页 | 1,796 → 1,413 | 以一次回拉代替次数随周期增长的回拉链 |
| 推论 9.3，第 23 页 | 1,162 → 892 | 用反向归纳直接吸收余段 |

### 3.3 与 3.4　反分支

在同心四分之一盘上，$I_{h+D}=I_h I_D$ 的像落在 $I_D(B)$ 内。故
\[
 I_h I_D=I_{h+D}=I_D P^D I_{h+D}=I_D I_h.
\]
这样不用另外证明 $P^{h+D}$ 在内盘上单叶。正向回归的等式 $P^h I_D(z)=I_D(w)$ 经 $P^{D-h}$ 投影即得 $I_h(w)=z$。正文用 Rouché 定理保证覆盖，Lean 通过倒数函数的最大模原理得到同一内盘包含关系。

**条件说明**　把上下文的正滞后约定 $D>0$ 写入引理 3.3 的陈述。归纳要从 $j$ 降到 $j-D$。原 Lean 已有这个前提，$D=0$ 的相容式本身不给出递降。此处属于陈述澄清，未把它计作证明段的缩短。

[传播](lean/MathGenome/Internal/ExponentialMapsRigidity/YeChenExp/CPropagate.lean) · [正向识别](lean/MathGenome/Internal/ExponentialMapsRigidity/YeChenExp/CForward.lean) · [重复步骤](lean/MathGenome/Internal/ExponentialMapsRigidity/YeChenExp/CRepeat.lean) 共 507 → 401 分。

### 4.5　公共周期点

圆柱坐标下 $Y\ne y$ 已经排除边界上的不动点。在保持 $Y$ 的同时把 $X$ 移到内部截面，再在内盘收缩。同一个辐角原理论证同时给出零点计数和单重性。[CSlope](lean/MathGenome/Internal/ExponentialMapsRigidity/YeChenExp/CSlope.lean) 和 [CCenter](lean/MathGenome/Internal/ExponentialMapsRigidity/YeChenExp/CCenter.lean) 共 2,037 → 1,594 分。公开入口会导入 CCenter，四个主定理的实现文件并不依赖它。

### 7.1　周期跳跃

同时对跳跃界和整除性作深度归纳。令 $d=p(n-1)<s=p(n)$，反设 $d+s\le n$。浅层整除性给出 $d\mid s$，其中 $d=1$ 时直接成立。取
\[
 t=s-d,\qquad L=n-1-t\ge 2d-1.
\]
浅层跳跃界给出 $p(L)=d$。由 $a_t\in V_L$ 及 $f^d a_t=a_s\in V_{L+1-d}$，只回拉一次便得 $a_t\in V_{n-t}$。这与 $0<t<s=p(n)$ 矛盾。原来写成 $s=kd$ 后要走 $k-1$ 次。保留独立的多次回拉引理以供外部调用。

[一次回拉](lean/MathGenome/Internal/ExponentialMapsRigidity/YeChenExp/CPeriodLift.lean) · [最小周期](lean/MathGenome/Internal/ExponentialMapsRigidity/YeChenExp/CPeriods.lean) 共 355 → 316 分。

### 9.3　能量估计

写 $s_t=R_{m+t}/r_*$、$p=\gamma/2$、$Q=e^{-pj_0}<1$。从 $i$ 开始，取仍满足 $s_b^p\ge Qs_i^p$ 的最后一项 $b$。前段用已有的区间界，余段用反向归纳。合计
\[
 A s_i^p+KQ s_i^p=K s_i^p,\qquad K=A/(1-Q).
\]
原来的对数尺度分组、取整和几何级数求和随之消失。只在活跃滞后处应用半径估计，正文 $1/400$ 和附录 $1/64$ 的指数均保留。[CEnergy](lean/MathGenome/Internal/ExponentialMapsRigidity/YeChenExp/CEnergy.lean) 354 → 219 分。另有两个调用方改用共享半径引理，净增 1 分。

## Part II

| 位置 | 原 TeX → 新 TeX | 数学上的变化 |
|---|---:|---|
| 引理 5.1，第 19 页 | 4,293 → 1,994 | 偏心盘相交加对易，直接排除旋转极限 |
| 引理 10.1，第 42 页 | 2,022 → 1,191 | 两点导数检验和临界点到目标的单射计数 |
| 引理 13.4，第 51–52 页 | 1,048 → 927 | 奇偶块、交错和与配方 |

### 5.1　最近回返

在偏心盘 $D(t,t^2)$ 上选相交的两个迭代像，补足到同一时刻，在球面上得到 $M_a(W)=V$，其中 $|W-t|,|V-t|\le 2t^2$。若 $x=X_k$ 为最短非零位移，$y=X_a$，则 $0<|x|\le |y|=O(t)$。先让 $t$ 任意小以知 $x\to0$，再固定 $t$ 取充分晚的序号，得到 $|x|\le t^2$。

记 $\lambda_j=M_j'(0)$。统一畸变给出 $\lambda_a-1=-y/W+O(t)$。对易式 $M_k(y)=M_a(x)$ 给出
\[
 (\lambda_k-1)y=(\lambda_a-1)x+O(|y|^2)
 =-xy/W+O(t|y|).
\]
除以 $y$ 合法，因为误差保留了因子 $|y|$。因 $|W|\ge t/2$，故 $\lambda_k\to1$。缩放后即为平移。

此前已有的碰撞思路和割线代数在这里接到了完整证明。Lean 用割线恒等式实现上述消元。旧的旋转条件命题保留为兼容推论，代入 $z=1$ 比较极限即可。主证明的常量依赖图已不经过 `rtRotation` 或 `rtPrefixIsometries`。

[LatNearest](lean/MathGenome/Internal/RationalMapsRigidity/YeChenII/Returns/LatNearest.lean) · [RtRotation](lean/MathGenome/Internal/RationalMapsRigidity/YeChenII/Returns/RtRotation.lean) 共 1,331 → 378 分，缩短 71.60%。[附加推论](audit/extra/BoundedTranslations.lean) 证明有界的适当前缀与互补前缀极限是相反的平移，且平移量的模至少为一。

### 10.1　一个导数矛盾，外加一次鸽巢原理

令 $ve^a=-1$，$H=M^{\lfloor1/\varepsilon\rfloor}$。流从 $a+x$ 出发，时刻 $t$ 的值为 $a-\log(e^{-x}+t)$。取 $b=a+10$。由第 2 节的迭代逼近和 Cauchy 公式，
\[
 H(a)\notin D(a,1/10),\quad w=H(b)\in D(a,1/100),\quad
 H'(b)\longrightarrow(1+e^{10})^{-1}.
\]
若目标盘没有所需临界像，取逆支 $K(w)=b$，定义在 $D(w,1/20)$ 上。它遗漏 $a$ 及无穷远。Koebe 四分之一定理给出
\[
 |K'(w)|\le4|b-a|/(1/20)=800,
 \qquad |K'(w)|\longrightarrow 1+e^{10}>800 .
\]
这一步省去了逐层延拓逆支。形式化采用 $b=a+40$，对半径 $1/10$ 的盘做有限步误差估计，导数上界 $10^{-4}$ 足以使 $4\cdot40\cdot10^{-4}<1/20$。纸面和 Lean 使用同一个两点判据，常数选择不同。

再取 $\#\mathrm{Crit}(f)+1$ 个目标盘。整个时间范围 $0\le t\le2$ 内，$|x|\le1/10$ 保证 $\Re(e^{-x}+t)>1/2$ 且 $|e^{-x}+t|<4$，轨道留在半径 3 的盘内。若同一临界点先后命中两个目标，时间差写成 $qp+r$。$r=0$ 违反目标间距，$0<r<p$ 违反无适当回返假设。因此每个目标需要不同的临界点。只用临界集有限性，省去时间分箱及该步对总分歧数公式的依赖。后一个公式仍可用于全库的其他证明。

[两点检验](lean/MathGenome/Internal/RationalMapsRigidity/YeChenII/Returns/RtCriticalTargets.lean) 和 [单射计数](lean/MathGenome/Internal/RationalMapsRigidity/YeChenII/Returns/GenExp.lean) 共 919 → 568 分，缩短 38.19%。[加强推论](audit/extra/TargetsTimeOne.lean) 给出 $p\lfloor1/\varepsilon\rfloor$，公开规格仍为 $p\lfloor2/\varepsilon\rfloor$。[独立两点判据](audit/extra/TwoPoints.lean) 可用于其他坐标或尺度。

若偏好只跟踪实线段，[另一版完整论文](alternative/main.pdf) 通过 $H(a+[10,B])$ 缩入小盘与单叶畸变导出矛盾。对应 [RtCriticalTargets](alternative/RtCriticalTargets.lean) 和 [GenExp](alternative/GenExp.lean) 应成对使用。该版另有[重放日志](alternative/Kernel.log)，没有叠加到主结果。

### 13.4　能量块

每个块的向量和记为 $W_k$。加上交错和的平方，异奇偶块的交叉项相消，同奇偶异块的配对非正。因此
\[
 \left\|\sum_k W_k\right\|^2+
 \left\|\sum_k(-1)^kW_k\right\|^2
 \le 2\sum_k\|W_k\|^2 .
\]
这把中间估计的系数从 3 降到 2。再由 $0\le\|w-2Kg\|^2\le -KS+16K^2\gamma$ 得结论，连同 $S=0$ 一起处理。原公开常数不变。[分块](lean/MathGenome/Internal/RationalMapsRigidity/YeChenII/Histories/RbPair.lean) · [接触估计](lean/MathGenome/Internal/RationalMapsRigidity/YeChenII/Histories/HiEnergyContacts.lean) · [能量检验](lean/MathGenome/Internal/RationalMapsRigidity/YeChenII/Geometry/EnergyTest.lean) 等六个模块共 3,229 → 2,846 分。

## 仅在 Lean 中合并的重复证明

- Part I 的 `MNoClusterEffectiveGerms`、`M162ContinuationReduction`、`L221` 直接复用已建立的有效芽、解析延拓及时间群结果，共省 1,065 分。`CSpacing` 复用已有圆盘估计，再省 40 分。
- Part II 的 `HiInner` 和 `TrSmall` 共用扇形、径向非切向引理，省 389 分。`ClExpandRate` 和 `EnExpansion` 共用球面导数的连乘估计，省 66 分。
- `RtThinSpectrum` 与 `RtThinSolve` 两组实现和规格直接使用所需的 Fourier 基。换掉的是可展开的别名。新旧规格逐项做了定义相等检查。这四个文件合计增加 17 分，但两个公开入口不再需要 303 个公共模块。

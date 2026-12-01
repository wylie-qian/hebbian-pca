# 固定时间尺度的 Hebbian/anti-Hebbian 主子空间流

## 定理

设 $1\le k<n$，$A=A^\top\succ0$，$\lambda_1\ge\cdots\ge\lambda_n>0$ 且 $\lambda_k>\lambda_{k+1}$。固定 $0<\tau\le1/2$。对 Lebesgue 几乎每个 $(W_0,M_0)\in\mathbb R^{k\times n}\times\operatorname{Sym}_{++}(k)$，原方程

$$
\dot W=2(FA-W),\qquad \tau\dot M=FAF^\top-M,\qquad F=M^{-1}W                                      \tag{1}
$$

的唯一解趋于一个点 $(W_*,M_*)\in E_{\rm top}$。这里 $E_{\rm top}$ 是 (1) 的正定平衡点中，$F$ 行正交归一且行空间为 $A$ 的前 $k$ 主子空间的点集。特别地，到 $E_{\rm top}$ 的距离趋零。零测集可依赖于 $A,k,\tau$。这里和下文在对称矩阵空间只数上三角独立坐标。对每个固定 $\tau$ 单独断言几乎处处收敛。

证明有三个环节。先在全部初值上控制 $W,M,F$，用一个单调矩阵的极限识别所有可能退化的输出方向。再在保有正下界的方向上证明有限轨长，得到每条轨迹的单点极限，包括原状态空间边界上的极限。最后把边界变成光滑扩展系统里的不稳定平衡点，分别证明边界吸引域和内部错误平衡点的吸引域为零测集。

论文式 (3)–(5) 给出原 ODE 和下降–上升目标。其定理 1 给出所有 $\tau>0$ 的全局适定性及 $\tau=1/2$ 的几乎处处集合收敛。定理 2 是 $0<\tau\le1/2$ 的局部判别。第 5 节和附录 C 的长期估计使用 $\tau=1/2$。第 7 节和附录 E 分别讨论猜想、时间尺度极限与标量实验。下面给出的固定 $0<\tau<1/2$ 的证明也覆盖重根和非交换矩阵。端点另列计算，作为复现。[Lipshutz–Lipshutz，定理 1–2 和第 7 节](https://arxiv.org/html/2601.13170v1) · [期刊版](https://doi.org/10.1162/NECO.a.1524)

## 1. 两个积分恒等式和全时上界

写 $q=2\tau$，$\varepsilon=1-q$，$a=\lambda_n$，$b=\lambda_1$，$B=WW^\top$，$C=FAF^\top$，$D=B-qM^2$。$\|\cdot\|_{\rm op}$ 是算子范数，$\|\cdot\|_F$ 是 Frobenius 范数。矩阵序均指 Loewner 序。由 $W=MF$ 和对称性，

$$
\dot B=2(CM+MC)-4B,\qquad
\tau\,\frac{d(M^2)}{dt}=CM+MC-2M^2 .
$$

消去共同的乘积项得到

$$
\dot D=-4D+4\varepsilon M^2
       =\frac4q(\varepsilon B-D).                                      \tag{2}
$$

因此有两个精确积分式。令 $\alpha=4/q=2/\tau$，则

$$
\begin{aligned}
D(t)&=e^{-4t}D_0+4\varepsilon\int_0^t e^{-4(t-s)}M(s)^2\,ds,\\
D(t)&=e^{-\alpha t}D_0+\alpha\varepsilon\int_0^t e^{-\alpha(t-s)}B(s)\,ds .
\end{aligned}                                                          \tag{3}
$$

对 $q<1$，第一个积分项一般持续存在。第二式给出 $D(t)\succeq-d_-e^{-2t/\tau}I$，其中 $d_-=\max(0,-\lambda_{\min}(D_0))$。端点 $q=1$ 恰好有 $D=e^{-4t}D_0$，故论文式 (8) 的平方范数衰减为 $e^{-8t}$。

还可直接读出一类初值的全时正下界。若 $D_0\succeq0$，则 $B\succeq qM^2$，从而 $FF^\top\succeq qI$。代入 (1) 并积分得

$$
M(t)\succeq e^{-t/\tau}M_0+(1-e^{-t/\tau})\,qaI.
$$

此条件只覆盖部分初值。下文用 (3) 对任意 $D_0$ 的比较式处理整个原初值空间。

**全时上界。** 令 $d_+=\max(0,\lambda_{\max}(D_0))$，取 $R>\max(\|M_0\|_{\rm op},2b,\sqrt{d_+})$。在局部解上，$\tau\dot M\succeq-M$，因此 $M(t)\succeq e^{-t/\tau}M_0$。若 $\lambda_{\max}(M)$ 首次在 $t_0$ 达到 $R$，则之前直到 $t_0$ 有 $M^2\preceq R^2 I$。第一积分式给出 $D\preceq(d_++\varepsilon R^2)I$，进而 $B\preceq(R^2+d_+)I$。固定 $M(t_0)$ 的一个顶端单位特征向量 $v$。标量 $v^\top M(t)v$ 此时第一次碰到 $R$，故导数非负。但由 (1)，

$$
\tau v^\top\dot M(t_0)v
  =R^{-2}v^\top WAW^\top v-R
  \le b(1+d_+/R^2)-R<0 .
$$

故 $\|M(t)\|_{\rm op}<R$，$\|W(t)\|_{\rm op}\le\sqrt{R^2+d_+}$。这些估计也证明所需区间的全局适定性。右端在 $\mathcal D$ 光滑，有限时间 $[0,T]$ 上再用 $M\succeq e^{-T/\tau}M_0$，解处于 $\mathcal D$ 内的一个紧集，可继续延拓。长期非退化将在第 6 节得到。

## 2. 光滑扩展与全部滤波器的上界

置

$$
u=e^{t/\tau},\qquad \mu=u^{-1},\qquad K=\mu M^{-1},\qquad G=M^{-1}WA^{1/2}.
$$

用 $'$ 表示对 $u$ 求导，上点仍表示对 $t$ 求导。由 $\frac{d}{dt}M^{-1}=-M^{-1}\dot M M^{-1}$ 及 (1)，$\dot F=\tau^{-1}M^{-1}F A(qI-F^\top F)+(\tau^{-1}-2)F$。乘上 $dt/du=\tau\mu$ 得

$$
K'=-KGG^\top K,\qquad
G'=KG(qA-G^\top G)+\varepsilon\mu G,\qquad
\mu'=-\mu^2 .                                                        \tag{4}
$$

式 (4) 的右端在整个 $\operatorname{Sym}(k)\times\mathbb R^{k\times n}\times\mathbb R$ 上是多项式。由原解得到的 $K$ 正定，按矩阵序递减，故在有限维中趋于某个 $K_\infty\succeq0$。又 $K\succeq(\mu/R)I$。

令 $\Phi(G)=\frac14\|G^\top G-qA\|_F^2$，则 $\nabla\Phi=G(G^\top G-qA)$ 且

$$
\langle\nabla\Phi,G\rangle
 \ge k^{-1}\|G\|_F^4-qb\|G\|_F^2 .
$$

这里用了 $\operatorname{rank}(G^\top G)\le k$ 及 Cauchy–Schwarz。特别地，$\Phi$ 强制有界子水平集，并且 $\|\nabla\Phi\|_F/\|G\|_F$ 在 $\|G\|_F\to\infty$ 时趋于无穷。沿 (4)，

$$
\Phi'\le\mu\|\nabla\Phi\|_F
       \bigl(\varepsilon\|G\|_F-\|\nabla\Phi\|_F/R\bigr).
$$

于是某一固定球外 $\Phi'<0$。$\Phi$ 沿轨迹的上界可取初值与该球上最大值的较大者，故 $G$ 有界，$F=GA^{-1/2}$ 也有界。对 (4) 的第一式取迹可得

$$
\int_1^\infty\|KG\|_F^2\,du=\operatorname{tr}(K(1)-K_\infty)<\infty .
$$

$K,G,\mu$ 有界，其多项式右端有界，故 $KG$ 一致连续。在半直线上一致连续且平方可积的函数趋零：否则可找出无穷多个互不相交的固定长度区间，使其范数在其上有同一正下界。因此 $KG\to0$，并由 $G$ 有界得到 $K_\infty G\to0$。

## 3. 在固定子空间上识别奇异方向

作轨迹依赖、与时间无关的正交分解

$$
\mathbb R^k=U\oplus V,\qquad U=\operatorname{ran}K_\infty,\quad V=\ker K_\infty,\quad r=\dim V .
$$

下标 $UV,VV$ 等表示在固定正交基中的块。对矩形矩阵写 $G_U,G_V$ 表示相应的行。若 $U\ne0$，$K_\infty$ 在 $U$ 上正定，故 $G_U\to0$。设其最小正特征值为 $\kappa$。由 $K\succeq K_\infty\succeq\kappa P_U$ 得

$$
\mu I=M^{1/2} K M^{1/2}\succeq\kappa M^{1/2}P_U M^{1/2}.
$$

$M^{1/2}P_U$ 的算子范数平方等于 $\|M_{UU}\|_{\rm op}$，故 $M_{UU}=O(\mu)$。正矩阵的块 Cauchy–Schwarz 不等式给出 $\|M_{UV}\|_{\rm op}^2\le\|M_{UU}\|_{\rm op}\|M_{VV}\|_{\rm op}$，所以 $M_{UV}=O(\sqrt\mu)$。若 $U=0$，所有含 $U$ 的误差项直接取零。

另一方面，(3) 给出 $B\succeq qM^2-d_-\mu^2 I$。对这个序关系左右同乘 $M^{-1}$，得

$$
\tau\dot M=FAF^\top-M\succeq aq I-a d_-K^2-M .                     \tag{5}
$$

在 $V$ 上，$(K^2)_{VV}\to0$。压缩 (5) 并用积分因子 $e^{t/\tau}$，得到 $\liminf_{t\to\infty}\lambda_{\min}(M_{VV}(t))\ge aq$（当 $r>0$）。例如，对任意 $\eta>0$，取 $t_1$ 使尾部强迫项至少为 $(aq-\eta)I_V$，积分后让 $t\to\infty$ 再让 $\eta\downarrow0$。从而尾部 $M_{VV}\succeq cI_V$，可取 $c=aq/2$。

若 $r=0$，上述估计给出 $M\to0$、$G\to0$、$W=MG A^{-1/2}\to0$。设 $r>0$。以下在 $V$ 上证明点收敛。选取该固定子空间只用于分析同一条原解，所有耦合项均按原方程计入。

## 4. 压缩方程的耗散和有限轨长

先设 $0<q<1$。写 $Y=W_V$，$T=(D/\varepsilon)_{VV}$，并取正定平方根

$$
N=\left(\frac{YY^\top-\varepsilon T}{q}\right)^{1/2}
  =\bigl((M^2)_{VV}\bigr)^{1/2},\qquad
N^2=M_{VV}^2+M_{VU}M_{UV}.                                        \tag{6}
$$

注意这里压缩的是 $M^2$。$N$ 和 $M_{VV}$ 的特征值在尾部同属某个紧区间 $[c,C]\subset(0,\infty)$，而两者平方之差为 $O(\mu)$，故 $N-M_{VV}=O(\mu)$。具体地，$\Delta=N-M_{VV}$ 解 $N\Delta+\Delta M_{VV}=N^2-M_{VV}^2$，与 $\Delta$ 作 Frobenius 内积即给出 $2c\|\Delta\|_F\le\|N^2-M_{VV}^2\|_F$（$\Delta=0$ 时直接成立）。

由 (2)，$\dot T=4(N^2-T)$。因为 $N^2\succeq c^2I_V$ 在尾部成立，积分给出 $T\succeq(c^2/2)I_V$ 在更靠后的尾部成立，$T$ 也有统一上界。这一步允许 $D_0$ 任意不定。由 $Y=M_{VV}F_V+M_{VU}F_U$、$F$ 有界和块估计，

$$
F_V=N^{-1}Y+O(\sqrt\mu),\qquad
\dot Y=2(N^{-1}YA-Y)+O(e^{-t/(2\tau)}),\qquad \dot T=4(N^2-T).    \tag{7}
$$

因此 $(Y,T)$ 的尾部位于开集 $\{T\succ0,\ YY^\top-\varepsilon T\succ0\}$ 的一个紧子集中。取该开集上的实解析函数

$$
H(Y,T)=\tfrac12\operatorname{tr}(YA^{-1}Y^\top)
       -q\operatorname{tr} N-\varepsilon\operatorname{tr} T^{1/2}.   \tag{8}
$$

正矩阵平方根的解析性可由隐函数定理得到，因 $Z\mapsto SZ+ZS$ 在 $S\succ0$ 时可逆。对 $S^2=P$ 微分并取迹得 $d\,\operatorname{tr}\sqrt P=\frac12\operatorname{tr}(P^{-1/2}\,dP)$。令 $S=T^{1/2}$。在矩形矩阵和对称矩阵的 Frobenius 内积下，

$$
H_Y=YA^{-1}-N^{-1}Y,\qquad
H_T=\tfrac{\varepsilon}{2}(N^{-1}-S^{-1}).
$$

去掉 (7) 中的指数误差，得到向量场 $f=(-2H_Y A,\,4(N^2-S^2))$。它在 (8) 上的耗散严格控制整个梯度。事实上，写 $\Delta=N-S$，由 $N^2-S^2=S\Delta+\Delta N$ 和 $N^{-1}-S^{-1}=-N^{-1}\Delta S^{-1}$ 得

$$
\operatorname{tr}[(N^{-1}-S^{-1})(N^2-S^2)]
 =-\operatorname{tr}(\Delta N^{-1}\Delta)
  -\operatorname{tr}(\Delta S^{-1}\Delta).                           \tag{9}
$$

这里只用迹的循环性。两项均为平方范数的负数。由于 $N,S$ 及其逆在所用紧集上有界，$\|N^{-1}-S^{-1}\|_F$ 与 $\|\Delta\|_F$ 双向可比，$\|N^2-S^2\|_F\le C_1\|\Delta\|_F$。结合 $\operatorname{tr}(H_Y A H_Y^\top)\ge a\|H_Y\|_F^2$，得到某些 $b_1,b_2>0$ 使

$$
\langle\nabla H,f\rangle\le-b_1\|\nabla H\|^2,\qquad
\|f\|\le b_2\|\nabla H\| .                                         \tag{10}
$$

在 $X=D/\varepsilon\succ0$ 的原始全维区域，直接取 $Y=W,T=X$，(8) 就是原方程的严格 Lyapunov 函数。还可以由下降–上升速度直接导出它。将 $\dot W=2(FA-W)$ 做 $A^{-1}$ 加权配方，并用 $q\dot M=2(C-M)$，得到

$$
\frac{d}{dt}\left[\tfrac12\operatorname{tr}(WA^{-1}W^\top)-q\operatorname{tr}M\right]
   +\tfrac12\|\dot W A^{-1/2}\|_F^2
 =2\operatorname{tr}(M-M^{-1}B)
 =2\varepsilon\operatorname{tr}\!\left[M^{-1}(M^2-X)\right].
$$

由于 $\dot X=4(M^2-X)$，从方括号中的函数减去 $\varepsilon\operatorname{tr}\sqrt X$，其导数恰为 $-\frac12\|\dot W A^{-1/2}\|_F^2$ 加上 (9) 的 $2\varepsilon$ 倍，其中 $N=M,S=\sqrt X$。这给出 (8) 的来源，也说明正定条件在应用该函数之前为何需要证明。

**端点复现。** 当 $q=1$ 时，改取 $Y=W_V$、$N=(YY^\top)^{1/2}$。由 (3)，$YY^\top=M_{VV}^2+M_{VU}M_{UV}+e^{-4t}(D_0)_{VV}$，尾部有统一正下界。这里 $\mu=e^{-2t}$，故同样 $N-M_{VV}=O(\mu)$。方程为 $\dot Y=2(N^{-1}YA-Y)+O(e^{-t/(2\tau)})$。在满行秩开集上用

$$
H_1(Y)=\tfrac12\operatorname{tr}(YA^{-1}Y^\top)-\operatorname{tr}(YY^\top)^{1/2}.
$$

有 $(H_1)_Y=YA^{-1}-N^{-1}Y$，(10) 对 $f=-2(H_1)_Y A$ 成立。此处省去了只在 $q<1$ 时定义的变量 $T$。

**带指数误差的有限轨长引理。** 在有限维欧氏开集内设 $H$ 实解析。设 $C^1$ 曲线 $x(t)$ 的尾部包含在开集内的紧子集中，$\dot x=f(x)+e(t)$，$\|e(t)\|\le C e^{-\beta t}$，$\beta>0$，且尾部满足 (10)。则 $x(t)$ 收敛到 $H$ 的一个临界点。

证明。记 $g=\|\nabla H(x(t))\|$。由 Young 不等式有 $\dot H\le-b_1g^2/2+C' e^{-2\beta t}$。取常数 $d>0$ 充分大，使 $J=H+d e^{-2\beta t}$ 满足 $-\dot J\ge b_1 g^2/2+e^{-2\beta t}$。由紧性，$J$ 下降到某个 $\ell\in\mathbb R$，且 $\int g^2\,dt<\infty$。$\dot x$ 有界，梯度在该紧集上一致连续，故 $g\to0$。所有聚点 $p$ 均有 $\nabla H(p)=0$ 且 $H(p)=\ell$。

有限维 Łojasiewicz 梯度不等式在每个这样的 $p$ 的邻域给出 $|H-\ell|^{1-\theta_p}\le C_p\|\nabla H\|$，在 $|H-\ell|\le1$ 时可把左侧的指数 $1-\theta_p$ 增大至至少 $1/2$，因而可取 $0<\theta_p\le1/2$。取聚点集的有限子覆盖，用最小的 $\theta_p$，并令 $|H-\ell|\le1$，便在整条尾部取得统一的 $\theta,C$。这里用到预紧曲线最终进入聚点集的任意开邻域。[Absil–Mahony–Andrews，引理 2.1](https://sites.uclouvain.be/absil/Publi/Convergence_SIOPT/13-60526.pdf#page=3)

置 $h=J-\ell$。有限时刻 $h>0$，因为 $J$ 之后还严格下降。于是

$$
h^{1-\theta}\le |H-\ell|^{1-\theta}+d^{1-\theta}e^{-2\beta(1-\theta)t}
 \le C_2(g+e^{-\beta t}).
$$

再用 $-\dot h\ge b_1 g^2/2+e^{-2\beta t}$ 及 $(v+w)^2\le2(v^2+w^2)$，得 $-\frac{d}{dt}(h^\theta)\ge C_3(g+e^{-\beta t})$。积分即得 $\int\|\dot x\|\,dt<\infty$。故 $x$ 是 Cauchy 曲线，其极限为上述临界点。证毕。

## 5. 每一条轨迹的极限

将引理用于 (7) 或端点方程，$Y\to Y_*$，在 $q<1$ 时还有 $T\to T_*$。由 (6) 或端点定义及第 4 节的估计，$M_{VV}\to N_*\succ0$，$F_V\to H_*=N_*^{-1}Y_*$。临界方程 $H_Y=0$ 给出 $Y_*A=N_*Y_*$。当 $q<1$ 时，$H_T=0$ 给出 $T_*=N_*^2$，代回 (6) 得 $Y_*Y_*^\top=N_*^2$。端点处该等式由 $N$ 的定义直接成立。因此

$$
H_*H_*^\top=I_r,\qquad H_* A=N_* H_* .                             \tag{11}
$$

故 $H_*$ 的行空间为 $A$ 的一个 $r$ 维不变子空间。$G_U\to0$ 给出 $F_U\to0$，而 $W_U=M_{UU}F_U+M_{UV}F_V\to0$。综上，在 $U\oplus V$ 坐标中 $M_*\!=\operatorname{diag}(0,N_*)$，$W_*=\binom{0}{Y_*}$，且 $K,G$ 自身也都趋于单点。$r=0$ 时第 3 节已给出极限。这证明了全部合法初值的点收敛，其中 $r<k$ 的极限在原状态空间边界。若 $r=k$，(11) 给出 $F_* A F_*^\top=M_*$ 和 $F_*A=M_* F_*=W_*$，两条原方程的右端确实均为零。

## 6. 两个零测结论

先说明所用的中心稳定流形论证。设 $C^1$ 向量场定义在有限维欧氏开集上，$\mathcal S$ 为平衡点的任一集合，且每个 $p\in\mathcal S$ 的线性化都有正实部特征值。则**趋于 $\mathcal S$ 中某一个点**的初值包含在一个 Lebesgue 零测集中。用局部时间一映射，其在 $p$ 的微分为 $\exp(Df(p))$，有模大于 1 的特征值。局部中心稳定流形定理给出 $p$ 的开邻域和一个正余维 $C^1$ 圆盘，凡所有非负整数迭代保持在该邻域的点均属于此盘。取覆盖 $\mathcal S$ 的这样的开邻域的可数子覆盖。若轨迹趋于其中某个点，它的整数尾部终会留在覆盖该点的一个邻域。初值于是位于相应圆盘在某个整数时间流下的原像。各有限时间流在其开放定义域上是局部微分同胚，保持零测集的原像为零测，取可数并即可。此论证同时处理连续的平衡点族。[Shub，定理 III.7(2)](https://shub.ccny.cuny.edu/articles/1986-Global_Stability_of_Dynamical_Systems.pdf#page=78) · [Panageas–Piliouras，定理 9 和式 (2)–(3) 的可数覆盖](https://arxiv.org/pdf/1605.00405#page=6)

**排除奇异边界。** 第 3–5 节说明，发生边界收敛当且仅当 $K_\infty\ne0$。在扩展系统 (4) 中这类轨迹趋于点 $p=(K_\infty,G_*,0)$，满足 $K_\infty G_*=0$。它是光滑向量场 (4) 的平衡点。在其线性化中取 $\delta K=0,\ \delta\mu=0$。由于 $KGG^\top K=(KG)(KG)^\top$ 且 $K_\infty G_*=0$，这个扰动子空间不变，其上的线性化是

$$
\delta G\ \longmapsto\ K_\infty\,\delta G\, (qA-G_*^\top G_*).      \tag{12}
$$

$K_\infty\succeq0$ 且非零，故有正特征值。$n>k$ 保证存在 $0\ne v\in\ker G_*$，而 $v^\top(qA-G_*^\top G_*)v=qv^\top Av>0$，故右侧对称因子也有正特征值。两因子各取一个正特征值的特征向量，它们的外积就是 (12) 的正特征方向。上述中心稳定论证可用于整个扩展空间，即使 $p$ 在 $K\succ0$ 区域的边界。取 $\mathcal S_b=\{(K,G,0):K\succeq0,\ K\ne0,\ KG=0\}$。上述论证给出一个 Borel 零测集 $\mathcal N$，覆盖扩展空间中所有趋于 $\mathcal S_b$ 内任一点的初值。

还需回到原始初值所对应的固定切片 $\mu=1$。对该切片上任一点，(4) 有 $\mu'=-1$。故局部映射 $(z,s)\mapsto\Phi_s(z,1)$ 是从切片坐标和小时间区间到扩展空间的微分同胚，$\Phi$ 为 (4) 的流。若 $z$ 在切片上的坏集合内，该局部时间段的所有像点也都趋于同一坏平衡点。在坐标流盒 $B\times I$ 中拉回 $\mathcal N$。每个坏 $z\in B$ 的整段时间纤维 $\{z\}\times I$ 都在拉回中。Fubini 定理给出一个 $s_0\in I$，使该拉回的 $s_0$ 截面为零测集，且覆盖所有这样的 $z$。以可数个流盒覆盖切片即可。最后 $(W_0,M_0)\mapsto(K(1),G(1))=(M_0^{-1},M_0^{-1}W_0 A^{1/2})$ 是开集间光滑微分同胚，逆为 $M_0=K(1)^{-1}$、$W_0=K(1)^{-1}G(1) A^{-1/2}$。因此奇异边界的吸引域在**原初值空间**中为零测集。其补集上 $M(t)$ 趋于正定矩阵，再结合初始紧时间段的正定性，得到 $\inf_{t\ge0}\lambda_{\min}M(t)>0$。

**排除错误子空间。** 若内部平衡点对应的 $k$ 维不变子空间并非前 $k$ 子空间，由于实对称矩阵在该子空间及其正交补上都可正交对角化，谱隙给出一个在正交补内的单位特征向量 $v$，其特征值 $\lambda$ 大于某个被选中的特征值 $\sigma$。取 $M_*$ 的 $\sigma$ 单位特征向量 $w$。沿 $\delta W=w v^\top$、$\delta M=0$，因 $W_*v=W_*Av=0$，式 (1) 的 $M$ 方程的一阶变化为零。$W$ 方程的一阶变化为 $2(\lambda/\sigma-1)\delta W$。这给出原光滑流的正特征值。由第 5 节的点收敛和本节开头的中心稳定论证，趋于任一错误内部平衡点的初值联合起来仍为零测集。

取两个原空间零测集之并。其外从任何合法初值出发的唯一解都趋于一个满足 (11) 且行空间正确的内部平衡点。显式选取前 $k$ 个正交特征向量即可构造这样的平衡点，见 [GOAL.md](../GOAL.md)。点收敛蕴含到该非空集合的距离趋零。定理得证。

## 7. 对边界机制与非交换估计的检验

取 $W_0=0$、$M_0\succ0$，原解恰为 $W=0$、$M=e^{-t/\tau}M_0$。此时 $K_\infty=M_0^{-1}$，$r=0$，有限时刻正定与边界极限同时出现。该初值族本身为零测集。第 6 节控制了所有其余可能的边界初值。第 5 节的逐轨道点收敛也排除了非恒定周期解。

在任一内部平衡点，$D=\varepsilon M^2$。因此只要 $\tau<1/2$，$D$ 就可恒定非零。下面给出另一项检验，说明在附录 C 引理 6 的对数行列式估计中，直接将 $WAW^\top\succeq a B$ 代入含非对称因子 $B^{-1}M^{-1}$ 的迹会出错。取 $k=2,n=3$，

$$
W=\begin{pmatrix}1&0&0\\0&4&0\end{pmatrix},\quad
M^{-1}=\begin{pmatrix}2&3/2\\3/2&2\end{pmatrix},\quad
u=(1,-1/2,0)^\top,\quad z=(1/2,1,0)^\top,\quad
A=I+16uu^\top+zz^\top .
$$

$A$ 的特征值为 $21,9/4,1$。$WAW^\top$ 的对角元为 $69/4,96$，非对角元为 $-30$，它与 $M^{-1}$ 不交换。$B=\operatorname{diag}(1,16)$。直接相乘有

$$
(Wu)^\top B^{-1}M^{-1}Wu=-11/16,\quad
(Wz)^\top B^{-1}M^{-1}Wz=91/16 .
$$

因此 $\operatorname{tr}(B^{-1}M^{-1}WAW^\top)=4+16(-11/16)+91/16=-21/16$，而 $a\operatorname{tr}(M^{-1})=4$。此时 $\frac d{dt}\log\det B=4[\operatorname{tr}(B^{-1}M^{-1}WAW^\top)-k]=-53/4$。该计算定位了原文式 (14) 后逐行估计中的矩阵序问题。本文第 1–6 节的端点复现和开区间证明均独立于此步。[Lipshutz–Lipshutz，附录 C 引理 6](https://arxiv.org/html/2601.13170v1#A3)

**结果范围。** 相对于所核查的前作，新增部分为固定 $0<\tau<1/2$ 时原始耦合 ODE 的全空间几乎处处收敛，以及允许退化初值时的极限分类。端点在同一套论证中恢复。证明确立了论文所要求的集合收敛，并给出榜单所述的单点极限。第 7 节关于全局两阶段不变流形的附加猜想及随机离散算法仍是另外的问题。形式化的具体覆盖范围见 [Lean 验证记录](../GOAL.md#lean-验证记录)。

### 固定时钟切片的等价证明与 Lean 对照

第 6 节中从扩展零测集返回原初值切片的步骤，还可使用时钟缩放。按式 (4) 的变量顺序写 $S_r(K,G,\mu)=(rK,G,r\mu)$。若 $Y$ 是该方程的向量场，直接代入各项有 $Y(S_r z)=r S_rY(z)$。故对从 $u=1$ 出发的扩展解 $z$，$s\mapsto S_r z(1+rs)$ 在 $s\ge0$ 上解同一方程。若 $z$ 趋于奇异平衡点，则对每个 $r>0$，新解也趋于奇异平衡点，因 $rK_\infty\ne0$ 且 $(rK_\infty)G_\infty=0$。

取 $C=A^{1/2}$。在 $M\succ0,\ r>0$ 上，$(W,M,r)\mapsto(rM^{-1},M^{-1}WC,r)$ 是开集间的光滑微分同胚，逆变换为 $M=rK^{-1}$、$W=MG C^{-1}$。扩展坏吸引域的原像零测，并且包含原始坏初值集与 $(1,2)$ 的笛卡尔积。取一个可测零测包络，用 Fubini 选择一个零测切片，遂得原始坏初值集零测。此步骤适用于包括重特征值在内的全部情形。[ClockScaling.lean](../HebbianPCA/ClockScaling.lean) · [BadBasins.lean](../HebbianPCA/BadBasins.lean)

严格区间的有限轨长论证所用局部梯度不等式另有直接的谱投影证明，给出指数 $1/2$，并适用于有重根的协方差矩阵。[梯度不等式的证明](gradient-inequality.md)

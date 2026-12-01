# 压缩势函数的平方根梯度界

设 $A=A^\top\succ0$，$0<q\le1$，$\varepsilon=1-q$。固定压缩的行数 $r>0$。当 $q<1$ 时，在 $T\succ0$、$YY^\top-\varepsilon T\succ0$ 的开集内写

$$
S=T^{1/2},\qquad N=\left(\frac{YY^\top-\varepsilon T}{q}\right)^{1/2},\qquad
H(Y,T)=\tfrac12\operatorname{tr}(YA^{-1}Y^\top)-q\operatorname{tr}N-\varepsilon\operatorname{tr}S.
$$

当 $q=1$ 时取 $H=H_1$，其中 $H_1(Y)=\tfrac12\operatorname{tr}(YA^{-1}Y^\top)-\operatorname{tr}(YY^\top)^{1/2}$，定义在满行秩开集。对任一临界点 $p_*$，存在它的邻域和常数 $C>0$，使得其中有

$$
|H(p)-H(p_*)|^{1/2}\le C\|\nabla H(p)\|_F .                       \tag{1}
$$

该估计允许 $A$ 有重特征值。下文的梯度均使用矩形空间和对称空间的 Frobenius 内积。

## 1. 把压缩势函数约化到端点势函数

令 $R=(YY^\top)^{1/2}$、$Q=R^{-1}Y$ 和 $P=Q^\top Q$。有 $QQ^\top=I_r$ 且 $\operatorname{ran}P$ 是 $Y$ 的行空间。对正定对称矩阵 $X,Z$，记 $D=X-Z$，利用 $XD+DZ=X^2-Z^2$ 得

$$
(\lambda_{\min}(X)+\lambda_{\min}(Z))\|X-Z\|_F
\le\|X^2-Z^2\|_F .                                                   \tag{2}
$$

这是对等式两侧与 $D$ 作内积并使用 Cauchy–Schwarz 的结果。以下在临界点的一个较小邻域内取正定矩阵的共同正下界和统一上界。

若 $q<1$，置 $L=qN+\varepsilon S$。直接展开得到

$$
 R^2-L^2=q\varepsilon (N-S)^2,\qquad R^2-N^2=\varepsilon(S^2-N^2).
$$

由 (2)，$\|R-L\|_F\le C_1\|N-S\|_F^2$，且 $\|R-N\|_F\le C_2\|N-S\|_F$。又 $H_T=\tfrac\varepsilon2(N^{-1}-S^{-1})$，故 $\|N-S\|_F\le C_3\|H_T\|_F$。因此

$$
|H-H_1|\le C_4\|H_T\|_F^2,qquad
\|(H_1)_Y\|_F\le \|H_Y\|_F+C_5\|H_T\|_F.                          \tag{3}
$$

第二式使用 $(H_1)_Y=YA^{-1}-Q$、$H_Y=YA^{-1}-N^{-1}Y$ 和逆矩阵差公式。在 $p_*$ 处，$H_T=0$ 给出 $S_*=N_*=R_*$。于是 $H(p_*)=H_1(Y_*)$，且 $(H_1)_Y(Y_*)=0$。当 $q=1$ 时直接使用 $H_1$。

## 2. 势函数与投影迹

配方给出精确恒等式

$$
H_1(Y)=\tfrac12\|(YA^{-1}-Q)A^{1/2}\|_F^2-\tfrac12\operatorname{tr}(AP).
                                                                        \tag{4}
$$

交叉项等于 $-\operatorname{tr}(YQ^\top)=-\operatorname{tr}R$。此外，$Y(I-P)=0$，所以 $Q A(I-P)=-(H_1)_Y A(I-P)$。将 $A$ 写成相对 $\operatorname{ran}P$ 和其正交补的块矩阵，有

$$
\|[A,P]\|_F^2=2\|P A(I-P)\|_F^2=2\|Q A(I-P)\|_F^2
              \le 2\|A\|_{\rm op}^2\|(H_1)_Y\|_F^2 .                 \tag{5}
$$

故临界点的 $P_*$ 与 $A$ 交换。

## 3. 谱块迹的舍入

把 $A$ 写成不同特征值的谱分解 $A=\sum_j\lambda_j E_j$。若只有一个特征值，则 $\operatorname{tr}(AP)=\operatorname{tr}(AP_*)=\lambda_1 r$。否则令 $\gamma=\min_{j\ne l}|\lambda_j-\lambda_l|>0$。在 $\operatorname{ran}E_j$ 上取压缩 $P_j=E_j P E_j$。它的特征值 $x$ 属于 $[0,1]$。令 $m_j(P)$ 为其中满足 $x\ge1/2$ 的特征值数，按重数计。逐个特征值使用 $|x-\mathbf 1_{x\ge1/2}|\le2x(1-x)$，得到

$$
 |\operatorname{tr}P_j-m_j(P)|\le 2\operatorname{tr}(P_j-P_j^2).
                                                                        \tag{6}
$$

在 $P_*$ 处，每个 $(P_*)_j$ 都是投影，所以 $m_j(P_*)=\operatorname{tr}(P_*)_j$ 是整数。当 $P$ 充分接近 $P_*$ 时，$|\operatorname{tr}P_j-\operatorname{tr}(P_*)_j|<1/4$ 且 $2\operatorname{tr}(P_j-P_j^2)<1/4$。由 (6) 和整数性，$m_j(P)=m_j(P_*)$。这里仅使用谱块的迹和二次多项式的连续性。

正交投影的等式 $P^2=P$ 还给出

$$
\operatorname{tr}(P_j-P_j^2)=\sum_{l\ne j}\|E_l P E_j\|_F^2,\qquad
\sum_j\operatorname{tr}(P_j-P_j^2)\le\gamma^{-2}\|[A,P]\|_F^2 .      \tag{7}
$$

第一式把 $E_jP^2E_j$ 按中间谱块分解并取迹。第二式在每个非对角谱块用 $[A,P]_{lj}=(\lambda_l-\lambda_j)P_{lj}$。代入 (6) 得

$$
|\operatorname{tr}(AP)-\operatorname{tr}(AP_*)|
\le 2\lambda_{\max}(A)\gamma^{-2}\|[A,P]\|_F^2 .                      \tag{8}
$$

由 (4)、(5) 和 (8)，$|H_1(Y)-H_1(Y_*)|\le C_6\|(H_1)_Y\|_F^2$。严格时间尺度再用 (3)，即得 (1)。端点直接使用此 $H_1$ 界。

在[主证明第 4 节](proof.md)的预紧轨迹上，耗散先给出能量极限 $\ell$ 和梯度趋零。每个聚点都是能量为 $\ell$ 的临界点。用 (1) 的邻域覆盖聚点集，取有限子覆盖和最大的常数，得到整条尾轨道的统一估计 $|H-\ell|^{1/2}\le C\|\nabla H\|_F$。这给有限轨长论证所用的指数 $\theta=1/2$。

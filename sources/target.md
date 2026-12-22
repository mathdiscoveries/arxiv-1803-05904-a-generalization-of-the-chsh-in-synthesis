# Robust state certification without cross penalties

## Source and scope

Andrea Coladangelo, [arXiv:1803.05904v2](https://arxiv.org/pdf/1803.05904v2),
Phys. Rev. A **98**, 052115 (2018), §3, p. 9. The printed conjecture reads

> **Conjecture 1 (Quantum bound and self-testing).** For any \(d\) even and any \(p\in C_q^{3,4,d,d}\):
> \[
> [\mathrm{tB}(c_0,..,c_{d-1})]_p\le 1+\mathbf 1_{\{d>2\}}
> \]
> Moreover, there is a unique quantum correlation achieving the bound, and it self-tests the state \(|\Psi\rangle=\sum_{i=0}^{d-1} c_i|ii\rangle\).

The separate question immediately following it is

> An open question that applies to both the maximally entangled and the tilted Bell operators is to determine if cross terms are necessary for the self-testing property to hold true (i.e. whether, in (7) and (22), \(\delta>0\) is necessary or \(\delta=0\) suffices).

The main theorem answers the state question for (7), including odd dimensions. The tilted results below concern (22) in even dimensions. State certification, uniqueness of the probability table and identification of the measurements are distinct properties.

## Definitions

A strategy uses a unit vector \(\psi\in\mathcal H_A\otimes\mathcal H_B\) on arbitrary complex Hilbert spaces and projective measurements \((A_x^a)_a,(B_y^b)_b\) (orthogonal projections summing to identity for each question). Answers belong to \(V=\{0,\ldots,d-1\}\), \(d\ge2\). Write
\[
p(a,b|x,y)=\langle\psi,A_x^a\otimes B_y^b\psi\rangle,\qquad
p_i=\sum_b p(i,b|0,y).
\]
All these probabilities form the correlation. A score self-tests a state \(\phi\) if every maximizing strategy admits local isometries into the target spaces tensored with auxiliary spaces, sending \(\psi\) to \(\phi\otimes\xi\) for some auxiliary unit vector \(\xi\), with factors regrouped. Extraction error means the Hilbert norm of the difference under such isometries. Put \(\Phi_d=d^{-1/2}\sum_i|ii\rangle\).

Take any finite number \(L\ge1\) of layers. Each layer \(l=0,\ldots,L-1\) partitions \(V\) into ordered pairs and singletons. Its questions are \(x_0=0,x_1=l+1\) and \(y_s=2l+s\) for \(s=0,1\). For a pair \(e=(i,j)\), let \(s_e=1_{\{i\}}-1_{\{j\}}\) and define
\[
H_e=\sum_{r,s=0}^1(-1)^{rs}\sum_{a,b}s_e(a)s_e(b)p(a,b|x_r,y_s).
\]
For a singleton \(i\), let \(D_i=\tfrac14\sum_{r,s=0}^1 p(i,i|x_r,y_s)\).
All sums over blocks count each occurrence in its own layer. Define
\[
 G=\sum_e H_e/\sqrt8+\sum_{\text{singletons }i}D_i.
\]
The graph on \(V\) has the pairs as undirected edges.

For the paper use \(L=1+\mathbf1_{\{d>2\}}\) and pairs
\((2m+l,(2m+l+1)\bmod d)\), \(0\le m<\lfloor d/2\rfloor\).
Unpaired labels are singletons. Then \(G\) is (7) divided by \(\sqrt8\) at zero penalty. The full paper table also includes the unused questions \(x=2,y=2,3\) when \(d=2\). Both local signs on the second layer use first-label positive, giving the same product as parity. For odd \(d\) the paper's (5)–(6) do not except the singleton diagonal from the cross sets. No odd-dimensional positive penalty is used here.

## Main theorem

1. The quantum maximum of \(G\) is \(L\). It self-tests \(\Phi_d\) **if and only if the graph is connected**. For a connected graph every strategy with \(G\ge L-\varepsilon\), \(\varepsilon\ge0\), has extraction error at most \(24d\sqrt\varepsilon\) for suitable isometries and auxiliary vector.
2. For the paper's layers this rate is optimal up to absolute factors. For every \(d\ge3\) there are strategies with arbitrarily small positive deficit \(\varepsilon=L-G\) for which every extraction has error at least \(d\sqrt\varepsilon/(2\sqrt2\,\pi)\).
3. For those layers and every \(d\ge4\), there are two maximizing correlations with different probabilities that the answers belong to different blocks at \((x,y)=(0,0)\), respectively zero and \(1/d\).

## Tilted consequences and extension

For even \(d\ge4\) use the paper's two layers. Let \(C\) be the sum over their eight question pairs of the probabilities of different blocks. Write
\[
 J(u)=\sqrt{8+2u^2},\quad
 F=\sum_{e=(i,j)}\frac{H_e+u_e(p_i-p_j)}{J(u_e)}-\delta C.
\]
In (22) the parameters are \(0<c_i<1\), \(\sum c_i^2=1\), \(\delta>0\),
\(t_e=(c_i^2-c_j^2)/(c_i^2+c_j^2)\),
\(u_e=2|t_e|/\sqrt{2-t_e^2}\). Equivalently the nonnegative tilt satisfies
\(\sin(2\arctan(c_j/c_i))=\sqrt{(4-u_e^2)/(4+u_e^2)}\).
The wrap is \((d-1,0)\), including in the marginal term. At \(d=2\) the paper omits the second tilted sum and both cross sets are empty. The following tilted results are restricted to even \(d\ge4\). We also allow the zero-penalty extension and arbitrary real \(|u_e|<2\).

4. For any common tilt \(u_e=u\) and \(\delta\ge0\), the maximum is \(2\sqrt8/J(u)\). Deficit \(\varepsilon\) permits extraction of \(\Phi_d\) with error at most \(24d\sqrt{J(u)\varepsilon/\sqrt8}\). For alternating printed coefficients proportional to \((1,r,1,r,\ldots,1,r)\), \(0<r<1\), the actual maximum fails to self-test the specified state even at zero penalty.
5. For **every** tilt list above, compatible or otherwise, and \(\delta\ge1/2\), the true maximum is \(M=\max_z W(z)\) on the probability simplex, where
\[
 W(z)=\sum_{e=(i,j)}
 \frac{2\sqrt{(z_i+z_j)^2+4z_i z_j}+u_e(z_i-z_j)}{J(u_e)}.
\]
There is a unique maximizer \(z^*\), strictly positive. The full maximizing correlation is unique. Every quantum maximizer has \(C=0\) and \(p_i=z_i^*\). Even when \(M<2\), the score robustly self-tests \(\sum_i\sqrt{z_i^*}|ii\rangle\) with extraction error at most \(K(d,u)\sqrt{M-F}\) for a finite constant independent of the strategy and of \(\delta\ge1/2\). One has \(M=2\) exactly when \(\prod_e(1-b_e)/(1+b_e)=1\), \(b_e=2u_e/J(u_e)\). Thus for nonuniform printed coefficients \(M<2\). The penalty in this assertion is sufficient, with no claim of optimality.

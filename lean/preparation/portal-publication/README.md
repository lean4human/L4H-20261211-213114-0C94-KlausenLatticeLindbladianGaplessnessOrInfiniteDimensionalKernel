# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Klausen’s question on gaplessness or infinite-dimensional kernels for lattice Lindbladians

## Original statement

    Let $\mathcal L$ be any finite-range, translation-invariant, single-particle lattice Lindblad generator on the complex Hilbert–Schmidt space $\operatorname{HS}(\ell^2(\mathbb Z))$, with the model specified below. Assume $0\in\sigma_{\mathbb C}(\mathcal L)$. Does the alternative in Klausen’s gaplessness theorem hold for arbitrary ranks of the jump operators? That is, must $\mathcal L$ be gapless at zero or have an infinite-dimensional complex kernel?
    
    Here gaplessness at zero means that for every $\varepsilon>0$ there is $\lambda\in\sigma_{\mathbb C}(\mathcal L)$ with $0<|\lambda|<\varepsilon$.

## Source or original work

    Frederik Ravn Klausen, Spectra of generators of Markovian evolution in the thermodynamic limit: From non-Hermitian to full evolution via tridiagonal Laurent matrices, arXiv:2206.09879v3 (29 September 2025), DOI 10.48550/arXiv.2206.09879. Section Six, subsection Two, Further questions, page fourteen, fifth bullet, applied to Theorem Four dot Three in Section Four, subsection One, page six.

## Definitions and assumptions

    Write $\mathcal H=\ell^2(\mathbb Z)$, with standard basis $(\delta_x)_{x\in\mathbb Z}$, and define the unit shift by $(S\psi)(x)=\psi(x-1)$. Take any bounded self-adjoint $H$ on $\mathcal H$, any real coupling $G>0$, and any family $(L_k)_{k\in\mathbb Z}$ of bounded jump operators on $\mathcal H$ satisfying $SHS^*=H$ and $SL_kS^*=L_{k+1}$ for every $k\in\mathbb Z$. The finite-range condition means that there is a common $r\in\mathbb N$ such that for all $x,y,k\in\mathbb Z$,
    
    $$
    \langle\delta_x,H\delta_y\rangle=0\quad\text{if }|x-y|>r,\qquad
    \langle\delta_x,L_k\delta_y\rangle=0\quad\text{if }\max\{|x-k|,|y-k|\}>r.
    $$
    
    The operator acts on $\operatorname{HS}(\mathcal H)$ by
    
    $$
    \mathcal L(\rho)=-i[H,\rho]+G\sum_{k\in\mathbb Z}
    \left(L_k\rho L_k^*-\tfrac12\bigl(L_k^*L_k\rho+\rho L_k^*L_k\bigr)\right).
    $$
    
    Here $[H,\rho]=H\rho-\rho H$ and $*$ denotes the adjoint. These support and translation conditions give a bounded generator on that space. The spectrum is taken in the complex algebra of bounded operators on $\operatorname{HS}(\mathcal H)$.

## Source attribution

Authors: Frederik Ravn Klausen

Location: Section Six, subsection Two, Further questions, page fourteen, fifth bullet, applied to Theorem Four dot Three in Section Four, subsection One, page six.

Frederik Ravn Klausen proved the rank-one case in Theorem Four dot Three and asked about removing rank one in the fifth item of Further questions in the third arXiv version. The fixed Trureturing result proves bounded realization and spectral membership of zero for the finite-range translation-invariant model.

Previous manuscript commit: `0a6e2c84228861fe408a51761510c7cda1135b31`

## 中文题面

设 $\mathcal L$ 是复 Hilbert–Schmidt 空间 $\operatorname{HS}(\ell^2(\mathbb Z))$ 上任意一个有限程、平移不变的单粒子格点 Lindblad 生成元，模型如下。假设 $0\in\sigma_{\mathbb C}(\mathcal L)$。当跳跃算子的秩任意时，Klausen 无谱隙定理的析取结论是否仍成立？即 $\mathcal L$ 是否必在零点无谱隙，或其核作为复向量空间是无限维的？

这里，零点无谱隙是指对每个 $\varepsilon>0$，都存在 $\lambda\in\sigma_{\mathbb C}(\mathcal L)$ 满足 $0<|\lambda|<\varepsilon$。

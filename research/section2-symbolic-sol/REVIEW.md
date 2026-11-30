VERDICT: mine is better

Both versions give the same short recurrence. The merged list (a)–(c) and the separate exchange identity make the proof easier to audit. For William's hand-transcription test, my version puts the five exchange positions directly in a formula and verifies the recursion in one pass. Both sections start on page 4, but the merged proof extends farther down page 5 with the second figure and the comparison with the direct order. [Merged PDF](../../paper/bressan.pdf) · [Round 1 Section 2](section2.tex)

## Errors and gaps

Line numbers refer to the merged source. [bressan.tex](../../paper/bressan.tex)

- **Closed supports and pointwise claims (lines 159, 161, 169, 184 and 189–191).** The endpoint $1$ in the base shift wraps to $x_1=0$. For $n=4$, $a=w=1/4$ and $j=0$, the written shift moves $(0,1/4)$ to $(0,3/4)$, although the point lies to the left of $D$. Closed turn squares also share grid lines, so their pointwise actions require a boundary convention. An almost-everywhere convention resolves both issues and suffices for the appendix.
- **Figure 5 and the empty product (lines 171–178).** For $n=4$, the product has two factors. Figure 5 shows the $k=3$ factor in its first three arrows and the $k=2$ factor in its last arrow. The reference to four factors counts arrows. For $n=2$, the product is empty. Saying so explicitly makes the smallest even input quick to transcribe.
- **Input to (a) (line 183).** The induction uses (a) when the input agrees with $A_w$ on $D$ and can be arbitrary outside $D$. As written, (a) can also be read as an assertion about starting from $A_w$ on the whole torus. Property (b) and bijectivity ensure that the image on $D$ depends only on the input there. State that local form directly.
- **Substitution in the direct order (line 197).** The argument works by replacing the blocks $S_j(D_k)\sigma_{k-1}$ in decreasing order. Each replacement yields the same set at the next block, where the direct-order invariant again applies. The text leaves that iteration implicit.
- **Index conventions (line 159).** The tiling and recursion use nonnegative integers $m$ and $j$. If depth zero is included, replacing odd $n$ by $n+1$ leaves $n^{-J}$ equal to $1$ there.

With the almost-everywhere convention, the exchange identity, stripe induction and cost estimate hold. In Step 2 the exchange commutes with translation by $w/2$ because it applies the same half-turn geometry in every row and $w/2$ is a multiple of the row height.

## Transcription test

Yes. Section 2 specifies all move coordinates and directions, including the exchange columns through their centers. The generator in [check_merged.py](check_merged.py) translates (2.1) directly. The checker uses the merged paper's definitions of the stripe phase and shift cost from Section 1 (lines 87 and 96–99). I used cell interiors for the unspecified boundary values. For a call of width $w=n^{-m}$ at depth $j$, the grid has $2n^{m+j}$ cells on each side, so each move acts exactly on whole cells.

`python3 check_merged.py` passed 12 torus cases with even $n=2,4,6,8$, depths through 5, and odd inputs $1,3,5$ rounded up as in the paper. It also passed two interior-column tests of (a)–(c) and three tests of the Step 2 map identity using distinct labels for every cell. The costs satisfy the merged bound and equal $w[n+(23-40/n)j]$, as obtained by counting the moves in Step 1. `python3 check_merged.py 4 2` emits 1,658 commands, counting each square half turn as one command at twice the quarter-turn cost, and checks period $1/16$ at cost $30$.

## Five exact edits

### 1. Give the boundary and index conventions in the opening paragraph

**Current**

```tex
We may assume that $n$ is even, since replacing an odd $n$ by $n+1$ decreases $n^{-J}$ and at most doubles $n+J$. We use the coordinate $x_1\in[0,1)$, and we write a sequence of moves from left to right in the order in which the moves are made. For $m\geq0$, the columns of width $w\coloneqq n^{-m}$ are the sets $([a,a+w]\times\R)\bmod\Z^2$ with $a\in\{0,w,\dots,1-w\}$. Such a column $D$ is the union of $n$ columns $D_1,\dots,D_n$ of width $\nf wn$, from left to right, its \textbf{subcolumns}, and the torus is the column of width $1$. For each column $D$ and each $j\geq0$, we define a sequence $S_j(D)$ of moves, and we show that $S_J(\T^2)$ carries $A$ to $A_{n^{-J}}$ at cost at most $n+23J$. Since $n+23J\leq23(n+J)$, this proves Proposition~\ref{p.discrete}.
```

**Replacement**

```tex
We may assume that $n$ is even, since replacing an odd $n$ by $n+1$ gives a period at most $n^{-J}$ and at most doubles $n+J$. We use coordinates in $[0,1)^2$, take sets and maps up to sets of area zero, and read products of moves from left to right. For each nonnegative integer $m$, the columns of width $w=n^{-m}$ are the sets $([a,a+w]\times\R)\bmod\Z^2$ with $a\in\{0,w,\dots,1-w\}$. Each column $D$ has $n$ \textbf{subcolumns} $D_1,\dots,D_n$ of width $\nf wn$, numbered from left to right. The torus is the column of width $1$. We define $S_j(D)$ for each column $D$ and nonnegative integer $j$.
```

### 2. Give the left edges of the five exchange columns

**Current**

```tex
To \textbf{exchange} around a column $C$ of width $\ell$, we turn the two columns of width $\ell$ centered at the edges of $C$ by a half turn, then $C$, and then the first two columns again, at cost $10\ell$.
```

**Replacement**

```tex
To \textbf{exchange} around a column $C$ of width $\ell$ and left edge $b$, we make column half turns at left edges $b-\ell/2,b+\ell/2,b,b-\ell/2,b+\ell/2$, in that order. The five columns have width $\ell$, so the cost is $10\ell$.
```

### 3. Clarify the descending product and Figure 5

**Current**

```tex
where the factors of the product are made in the order $k=n-1,n-2,\dots,2$. Figure~\ref{f.scales} shows four of these factors.

\begin{figure}[ht]
\centering
\includegraphics[width=\textwidth]{figures/scales}
\caption{The moves $\xi_k$, $S_j(D_k)$ and $\xi_k\rho_{k-1}$, followed by the moves for $D_{k-1}$, in $S_2(\T^2)$ for $n=4$ and $k=3$, computed exactly. The columns $R$ and $P$ of the exchange $\xi_k$ are outlined.}\label{f.scales}
\end{figure}
```

**Replacement**

```tex
where the product runs in decreasing order of $k$ and is empty for $n=2$. Figure~\ref{f.scales} shows the two factors for $n=4$.

\begin{figure}[ht]
\centering
\includegraphics[width=\textwidth]{figures/scales}
\caption{The factor at $k=3$ (first three arrows) and the factor at $k=2$ (last arrow) in $S_2(\T^2)$ for $n=4$. The outlined strips $R$ and $P$ are the halves exchanged at $k=3$.}\label{f.scales}
\end{figure}
```

### 4. State the local hypothesis of (a)

**Current**

```tex
\item[(a)] $S_j(D)$ carries $A_w$ to $A_{n^{-j}w}$ on $D$.
```

**Replacement**

```tex
\item[(a)] If the input set agrees with $A_w$ on $D$, then its image under $S_j(D)$ agrees with $A_{n^{-j}w}$ on $D$.
```

### 5. Specify the order of the substitutions in Step 3

**Current**

```tex
By Step~2, $\xi_k\,S_j(D_k)\,\xi_k$ has the same effect on our set as $\sigma_{k-1}S_j(D_k)=S_j(D_k)\,\sigma_{k-1}$, since it differs only on the left half of $D_{k+1}$, where our set is $A_h$ and the shift by $\nf w2$ does not change it. Since $\sigma_{k-1}\rho_{k-1}=\nu_{k-1}$, the sequence $S_{j+1}(D)$ has the same effect on our set as~\eqref{e.direct}.
```

**Replacement**

```tex
In~\eqref{e.direct}, replace $S_j(D_k)\,\sigma_{k-1}$ by $\xi_k\,S_j(D_k)\,\xi_k$ in decreasing order from $k=n-1$ to $2$. By (b), $\sigma_{k-1}$ commutes with $S_j(D_k)$. By Step~2, the two blocks agree outside the left half of $D_{k+1}$. On that half, both preserve the input stripes $A_h$. Each replacement therefore preserves the set entering the next block. These replacements give~\eqref{e.recursion}.
```

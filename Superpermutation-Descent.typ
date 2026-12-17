#set document(title: "An exact group extremum and a stronger superpermutation bound", author:"OpenAI ChatGPT", date: datetime(year: 2026, month: 12, day: 16))
#let ink=rgb("#142D3D")
#let teal=rgb("#006C65")
#let mute=rgb("#456070")
#let rule=rgb("#C5D9D8")
#let wash=rgb("#EDF7F5")
#let sans="DejaVu Sans"
#let label(body)=text(font:sans,weight:"bold",size:8.1pt,fill:teal,tracking:0.55pt,body)
#let small(body)=text(font:sans,size:8.6pt,fill:mute,body)
#let hdr(body)=block(above:13pt,below:7pt)[#text(font:sans,weight:"bold",size:12pt,fill:teal,body)]
#let title(body)=block(above:0pt,below:14pt)[#set par(leading:0.42em)
#text(size:23pt,weight:"bold",fill:ink,body)]
#let callout(body)=block(width:100%,breakable:false,inset:(x:13pt,y:10pt),fill:wash,stroke:(left:2.1pt+teal),above:9pt,below:9pt,body)
#let url(u,body)=link(u)[#text(fill:teal)[#underline(offset:2pt,stroke:0.45pt+teal)[#body]]]
#let code(s)=text(font:"DejaVu Sans Mono",size:8.8pt,fill:teal,s)
#set page(paper:"us-letter",margin:(x:0.86in,top:0.88in,bottom:0.85in),
  header:[#label[COMBINATORICS] #h(6pt) #small[Superpermutations] #h(1fr) #small[16 December 2026]
  #v(-3pt)#line(length:100%,stroke:0.6pt+rule)],
  footer:context [#line(length:100%,stroke:0.6pt+rule)
  #v(-2pt)#small[Research note II  /  Sharp bounds for group walks] #h(1fr) #label[#counter(page).display("1")  /  #counter(page).final().first()]])
#set text(font:"Libertinus Serif",size:12pt,fill:ink,lang:"en")
#set par(justify:true,leading:0.62em,spacing:0.77em)
#show math.equation.where(block:true):set block(above:10pt,below:10pt)
#set table(stroke:(x,y)=>(bottom:0.55pt+rule),inset:(x:6pt,y:6pt),fill:(x,y)=>if y==0 {wash})
#title[An exact group extremum and \ a stronger superpermutation bound]
Let $S(n)$ be the shortest length of a word containing every permutation of $n$ symbols consecutively. The first note [I] identified three forbidden patterns and attained the resulting local maximum in a binary model. We now use a constraint on whole sequences of pieces. It has an exact solution for arbitrary groups.
#callout[
#label[THEOREM 1  /  ORDINARY COVERING WORDS]#v(5pt)
For $m >= 6$, $m != 7$, put $s=3m$, $n=s+1$, $F=s!$. Write $L(n)$ for the first note’s bound. The explicit integer $L_(star)(n)$ below satisfies
$ S(n) >= L_(star)(n) >= L(n)+ceil(F/(r R^2 s^6)) >= L(n)+ceil((64F)/s^12). $
At $n=22$ retain $L(22)$. The exact superpermutation lengths in this range remain open.
]
#hdr[Evaluation]
Set $b=2m-1$. If $7 divides s$ put $R=2s/7$. Otherwise set $R=u(s-u)$, where $1<=u<s$ and $7u equiv 1 mod s$. Take $r=28$ for $s=18$. For $s>=24$ take the least common multiple of the cycle lengths on page 4. Define
$ alpha = r-1/(R-1), quad w=2/alpha, quad D=2R-7, quad C=D-w, quad E=14+3w, $
$ p=b+3/2+(1+E)/(2C), quad t=2b-1-1/C. $
The resulting bound uses Pantone’s transfer as in [I, p. 2],
$ L_(star)(n) = s-2+(s+2)F+ceil((t((s-2)F-2(s-1))-2F-4p)/((s^2-2s-2)t-2s)). $
#hdr[First improvements over note I]
#block[
#set text(size:10pt)
#table(columns:(auto,auto,auto,1fr,auto),align:(center,right,right,right,right),
table.header([$n$],[$R$],[$r$],[*New lower bound*],[*Additional gain*]),
[19],[65],[28],[128,405,663,872,118,245],[3,399],
[25],[119],[21],[16,157,609,068,779,159,060,331,688],[19,178,162,492],
[28],[92],[182],[316,181,706,933,664,775,314,617,207,782],[31,139,642,519,828],
)]
#hdr[Why two periods matter]
A longest permitted internal piece acts by a permutation $X$ of order $r$. Shortening a piece by two letters introduces one power of a second permutation $Y$ of period $R$. A row of $r$ copies of $X$ is forbidden. The new count also detects a return across several interruptions of that row, even when no individual row is too long.

#pagebreak()
#title[The exact extremum in a group]
Take any group and $X^r=Y^q=1$ with integers $r,q>=3$. Consider finite lists of steps $X^(x_i) Y^(y_i)$ with integer $x_i>=1$, $y_i>=2(x_i-1)$. Call a list admissible if no nonempty interval of whole steps has product one. Write $U=sum_i x_i$, $V=sum_i y_i$.
#callout[
#label[THEOREM 2  /  OPTIMIZED OVER ALL GROUPS]#v(4pt)
For fixed $r,q,V$ the maximum of $U$ is $r-1$ if $V=0$. For $V>=1$ it is
$ r(V+1)-ceil(V/(q-1)). $
Finite permutation groups attain this value even with every $x_i=1$ and $y_i in {0,1}$.
]
#hdr[Upper bound by a scan]
Group the $k$ consecutive plain steps $X$ before each step with $y>0$ together with that step. Its block has product $X^(k+x) Y^y$ and cost $d=r y-k-x$. We have $k<r$ and $d>=2(y-1)$ since $x-1<=floor(y/2)<=y-1$. Keep the final $j<r$ plain steps apart. Then $U+sum d=r V+j$.

Start a counter $a=0$. Keep a suffix of complete blocks of product $Y^a$ or $X^(-1)Y^a$, empty only at $a=0$. Maintain $a<=q$. If $a=q$, only the second product is possible and even one next plain $X$ would complete an identity. Thus $k=0$ there, or $j=0$ at the end. At each block choose $a'$ so that $a+y<=a'+(q-1)d$.
#enum(spacing:4pt,
[For $d=0$, $y=x=1$ and $k=r-1$. Append the block of product $Y$. Take $a'=a+1$, valid because $k>0$.],
[For $d=1$, $y=x=1$ and $k=r-2>0$. Keep this block alone, of product $X^(-1)Y$, and set $a'=1$. Here $a<=q-1$.],
[For $d>=2$, reset to zero. For $d>=3$ use $a<=q$ and $y<=1+d/2$ to get $a+y<=(q-1)d$. For $d=2$, $y<=2$. The only possible failure is $q=a=3$, $y=2$. Then $k=0$ and $x<=2$, forcing $d>=4$.],
)
Summing and using the final $a<=(q-1)(r-j)$ gives $V<=(q-1)(r(V+1)-U)$. For $V=0$ all steps are plain, proving the stronger endpoint claim.

#hdr[Attainment]
Use a right action. Give $X$ one disjoint $r$-cycle for each of $V+1$ visits. In each of the first $V$ visits take $r-1$ plain steps followed by $X Y$, except that at visits $q,2q-1,3q-2,dots.c$ take one fewer plain step. Finish with $r-1$ plain steps. Connect the visits in batches of $q-1$ jumps by a $Y$-cycle through the departure point and successive arrivals. At a batch change the shortened visit departs from a point different from its arrival, so these cycles are disjoint. Pad a final partial cycle with fresh points and fix unused points. All observed step boundaries are distinct. There are $ceil(V/(q-1))-1$ shortened visits for $V>0$, as required. #h(1fr) $square$


#pagebreak()
#title[Applying the extremum to covering words]
#hdr[Which sequences occur]
We use the realized chain lists of [I, pp. 2–4]. They arise by looking at complete rotation classes along a path of distinct permutations. The path may be obtained by choosing one occurrence of every permutation in an arbitrary covering word. Let $x_1,dots.c,x_ell$ be a realized list of chain lengths and put $a=b-1$. For $ell>=3$ work inside the interior of the list. Remove entries outside $ {a,b}$ and cut at $b b$, as in [I]. In any remaining group, cut at $a a$ to get alternating pieces.

Every piece has at most $2R-1=D+6$ letters. Each internal piece starts and ends with $a$ and is $P_i=(a b)^(i-1) a$. When its two neighbors have at least three letters, each supplies an adjacent $a b a$. The three exclusions of [I] imply $i<=R-3$.
#hdr[The two permutations]
Use the normalization of [I, p. 3], acting rightmost first. Its inverse generators in one-line notation on $0,dots.c,s$ are
$ G^(-1)=(0,s,s-2,s-1,2,1,3,dots.c,s-3), quad H^(-1)=(0,1,s,2,dots.c,s-1). $
Put $A=H G^a$, $B=H G^b$. We have $G^(2m)=1$, $(B A)^R=1$. A completed piece $P_i$ has normalization $M_i=A(B A)^(i-1)$. Define
$ X=M_(R-3), quad Y=(B A)^(-1), quad z_i=R-3-i. $
Then $M_i=X Y^(z_i)$ and the length of this piece is $D-2z_i$. For any consecutive sequence of these pieces with $z_i>=0$, read the products in reverse piece order. A nonempty identity interval would repeat a permutation, by the completed-cell return lemma of [I]. The chain after the interval exists because we work in the interior. Thus Theorem 2 applies with $q=R$ and all first exponents one.

#hdr[Counting the pieces]
For a sequence of $v$ such pieces put $V=sum z_i$. Theorem 2 gives $v<=alpha V+r<=alpha(V+1)+1$. Hence the total length satisfies
$ D v-2V <= (D-w)v+2+w. $
If every piece has length at least three, apply this to the internal sequence. Restoring two ends costs at most $2(6+w)$ beyond their allowances $C$. This proves a total of at most $C v+E$ for a group with $v$ pieces, also immediate for zero or one piece.

If there is a short piece, delete it and use induction on both sides. At an end we lose at most two letters. In the interior a short piece has length one, so the second allowance $E$ and this letter fit into $C$. Indeed $R>=12$ on our domain and $r>=5$ by page 4. Thus $0<w<=1/2$, $C>=16$ and $E+1<=C$.

#pagebreak()
#title[A period from a table of 23 positions]
The order $r$ of $X$ can be found without iterating a permutation on $s$ symbols. Ignore the fixed point zero. On $1,dots.c,s$ write $sigma$ for cyclic addition of one, $rho=(1 thin 2 thin 3)$ and $T_i$ for the swap of $i$ and $i+1$, with subscripts read cyclically.

Substituting $B=H G^(-1)$ and $A=H G^(-2)$ into the maps on page 3 gives
$ rho^(-1) B rho=sigma^(-2), quad rho^(-1)(B A)rho=sigma^(-7) T_5. $
In particular the second map sends $5,6$ to $s-1,s-2$ respectively, with ordinary cyclic subtraction of seven elsewhere. Since $M_(R-k)^(-1)=(B A)^k B$, moving all shifts to the left yields
$ rho^(-1) M_(R-k)^(-1) rho=sigma^(-(7k+2)) T_(7k) dots.c T_14 T_7 $
for $1<=k<R$, where the product has one swap per multiple of seven up to $7k$. For $k=3$, $s=18$ the two cycle lengths are $4,14$ by direct substitution. Hence $r=28$.
#hdr[Cycle lengths for $k=3$, $s>=24$]
Put $s=23h+c$, $-11<=c<=11$. In a row with $|c|>0$, use the upper signs when $c>0$, the lower signs otherwise. A superscript in brackets indicates multiplicity. Take the least common multiple of the displayed lengths.
#block[
#set text(size:10.9pt)
#table(columns:(auto,1fr,auto,1fr),align:(center,left,center,left),inset:(x:8pt,y:4.5pt),
table.header([$|c|$],[*Cycle lengths*],[$|c|$],[*Cycle lengths*]),
[0],[$h^([17]), (2h)^([3])$],[6],[$11h plus.minus 3, (4h plus.minus 1)^([3])$],
[1],[$20h plus.minus 1,h^([3])$],[7],[$10h plus.minus 3,13h plus.minus 4$],
[2],[$10h plus.minus 1,13h plus.minus 1$],[8],[$17h plus.minus 6,6h plus.minus 2$],
[3],[$15h plus.minus 2,8h plus.minus 1$],[9],[$5h plus.minus 2,18h plus.minus 7$],
[4],[$11h plus.minus 2,12h plus.minus 2$],[10],[$16h plus.minus 7,7h plus.minus 3$],
[5],[$18h plus.minus 4,5h plus.minus 1$],[11],[$17h plus.minus 8,(2h plus.minus 1)^([3])$],
)]
#hdr[Derivation and size]
Write $s=23l+d$ with $0<=d<23$. Stack labels by residue $i=1,dots.c,23$, with $i$ at the bottom and $l+[i<=d]$ labels in the stack. Above the bottom the map moves down one level. At the bottom it jumps to the top of stack
$ pi(i)=1+((T_21 T_14 T_7 (i)+d-1) mod 23). $
Sum the stack heights on each cycle of $pi$. This gives the table by a finite enumeration of the 23 residues. For example, $d=1$ fixes $8,15,22$ and has one remaining 20-cycle. The same calculation works with $7k+2$ stacks for any $k$ with $7k+2<=s$.

For $c=0$, $3 divides h$ and $r=2h>=6$. Otherwise there are at most four cycles and at most two distinct lengths. The largest is at least $s/4$ and the least common multiple is at most $s^2/4$ by the product bound. Thus $5<=r<=s^2/4$ in all cases.

#pagebreak()
#title[From the count to a strict improvement]
#hdr[The transfer]
In the notation of [I, p. 4], let $U$ count the removed interior entries, $Z$ the $b b$ cuts, $J$ the $a a$ cuts, and $H_0=sum_i(b-x_i)$. Write $B_0$ for the number of entries from $2$ to $b-2$ in the entire list and $O$ for the number of ones. The group estimate and the weighted inequality of [I] imply
$ ell-2 &<= C J+(C+E)(U+Z+1)+U \
 &<= C(J+2B_0+8O+1)+E <= C(2H_0-ell+4)+E. $
Here $U<=B_0+O$, $Z<=2O$ and $E+1<=C$. Rearranging gives $2sum_i x_i<=2p+t(ell-1)$. The two short lists use $p>=b+1$ and $2p+t>=4b$. As $p<=b+2$, $t>=2b-2$ and $s>=18$, Pantone’s transfer [I, p. 2] gives the claimed word bound.
#hdr[Comparing rounded values]
Note I uses $C=D$ and $E=12$ on this domain. Call its slope $t_0$. For either slope $z$ put $d(z)=(s^2-2s-2)z-2s$, $f(z)=((s-2)z-2) F/d(z)$. The ceiling term is within one of $f(z)$ since $0<=(2(s-1)z+4p)/d(z)<=1$ for the corresponding intercept. Now $d(z)<=(4s^3)/3$, $w>=2/r$ and $D C<=4R^2$. Therefore
$ f(t)-f(t_0)=(4F w)/(D C d(t)d(t_0)) >= 9/8 dot F/(r R^2 s^6). $
The fraction after $9/8$ is at least $64F/s^12$ since $4R,4r<=s^2$. Also $s!>=s^12$ by induction from $18$, using $(1+1/s)^12<2$. The extra eighth absorbs both rounding errors, proving Theorem 1. #h(1fr) $square$

#hdr[Formal verification and related work]
The #url("https://github.com/aspendesign/permutation-superviber")[public project] includes #code("Descent.window") for the integer upper inequality and #code("Descent.window_lower") for the covering-word lower bound. Lean uses the order of $X$ when it is at least five, otherwise five times that order. Page 4 shows that fallback is unnecessary. The construction attaining the group bound, the cycle table and the final rounded comparison here have written proofs. The exact group extremizers need not occur on actual paths.

An earlier argument in #code("Descent.walk") gives $U<=alpha_j(r,q)(V+1)+1$ for $alpha_0(r,q)=r$, $alpha_(j+1)(r,q)=r-1/alpha_j(q,r)$. Grouping the same blocks, reversing and inverting them replaces $(x,y)$ by $(y,d)$ and swaps the two periods. The scan on page 2 improves this by tracking a possible identity across a partial block.

#small[[I] #url("https://github.com/aspendesign/permutation-superviber/blob/main/Superpermutation-Bound.pdf")[A stronger lower bound for superpermutations on 3m + 1 symbols], 16 December 2026. The underlying results include #url("https://superpermutations.com/b/34")[Pantone], #url("https://superpermutations.com/b/55")[Jung] and #url("https://superpermutations.com/b/65")[Bucciotti]. Developed with OpenAI ChatGPT at Ava’s request. Independent preprint, priority unconfirmed.]

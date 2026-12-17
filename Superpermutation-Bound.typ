#set document(title: "A stronger lower bound for superpermutations on 3m + 1 symbols", author:"OpenAI ChatGPT", date: datetime(year: 2026, month: 12, day: 16))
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
  #v(-2pt)#small[Research note  /  Lower bounds for $n = 3m + 1$] #h(1fr) #label[#counter(page).display("1")  /  #counter(page).final().first()]])
#set text(font:"Libertinus Serif",size:12pt,fill:ink,lang:"en")
#set par(justify:true,leading:0.62em,spacing:0.77em)
#show math.equation.where(block:true):set block(above:10pt,below:10pt)
#set table(stroke:(x,y)=>(bottom:0.55pt+rule),inset:(x:6pt,y:6pt),fill:(x,y)=>if y==0 {wash})
#title[A stronger lower bound for superpermutations on $3m+1$ symbols]
Let $S(n)$ be the least length of a word on $n$ symbols that contains all $n!$ permutations as contiguous substrings. Write $L_65(n)$ for Bucciotti’s three-branch lower bound of 12 December 2026 [4]. We improve its value on an infinite arithmetic progression.
#callout[
#label[THEOREM 1  /  WORD LENGTH]#v(5pt)
For every integer $m >= 6$, set $s=3m$, $n=s+1$ and $F=s!$. The explicit integer $L(n)$ defined below satisfies
$ S(n) >= L(n) >= L_65(n) + ceil(F/(R^2 s^6)) >= L_65(n) + ceil((16F)/s^10). $
These inequalities hold for every covering word, including words with repeated permutations. The improvement grows without bound.
]
#hdr[How to evaluate the bound]
Put $b=2m-1$. If $7$ divides $s$, take $R=(2s)/7$. Otherwise let $u$ be the unique integer in $[1,s-1]$ with $7u equiv 1 mod s$, and take $R=u(s-u)$. This is the alternating return parameter from [1, 3]. Define
$ K=cases(6 & "if " R>=11, 3 & "if " R<11), quad D=2R-1-K, quad
p=b+3/2+(1+2K)/(2D), quad t=2b-1-1/D. $
With these parameters the new bound is
$ L(n) = s-2+(s+2)F+ceil((t((s-2)F-2(s-1))-2F-4p)/((s^2-2s-2)t-2s)). $
For example, $n=19$ gives $s=18$, $u=13$, $R=65$ and $D=123$. Substituting $p=1544/123$ and $t=2582/123$ yields the first row below.
#hdr[First values]
#block[
#set text(size:10.6pt)
#table(columns:(auto,1fr,auto),align:(center,right,right),
  table.header([$n$],[*New lower bound $L(n)$*],[*Gain over $L_65(n)$*]),
  [19],[128,405,663,872,114,846],[228,370],
  [22],[1,177,536,880,740,074,185,137],[52,783,792,213],
  [25],[16,157,609,068,779,139,882,169,196],[984,714,677,195],
  [28],[316,181,706,933,664,744,174,974,687,954],[16,246,268,612,897,918],
)]
#hdr[What forces the increase]
A cheap sequence of overlaps alternates between two chain lengths. Even when that sequence stops short of a full return, its neighbors can force a permutation to occur twice on a path of distinct permutations. Three such obstructions give a stronger count. The gain concerns a lower-order term. The exact minimum remains unknown for these sizes.

#pagebreak()
#title[From a covering word to a list of lengths]
#hdr[The reduction used here]
An edge from one permutation to the next costs $n$ minus the length of their longest suffix–prefix overlap. Choose one occurrence of each permutation in a covering word and sort by start position. Consecutive starts differ by at least the edge cost. This gives a path of distinct permutations with total cost at most the word length minus $n$.

Pantone’s reduction [1] handles paths whose rotation classes are interleaved. It reduces a sufficient inequality to segments of paths organized into complete blocks. Each block visits all cyclic rotations of one permutation. A *run* consists of blocks joined at cost two. Consecutive runs within a light segment are joined at cost three. A run containing $d$ blocks has deficit $s-d$.

In the deficit list of such a segment take any contiguous factor of the form
$ 0 thin 2 thin 0^(g_1) thin 2 thin 0^(g_2) thin dots.c thin 2 thin 0, quad g_i in {s-3,s-4}. $
Allow also the single occurrence $0 thin 2 thin 0$. Each gap of $s-3$ zeros links two consecutive twos within a chain. Each gap of $s-4$ zeros separates two chains. Write $x_1,dots.c,x_q$ for the numbers of twos in successive chains. Call any such list *realized*.

For example, at $n=19$, the four gap sizes $(15,15,14,15)$ join five twos into two chains of lengths $(3,2)$. The only short gap separates the third and fourth twos.
#callout[
#label[TRANSFER  /  PANTONE]#v(5pt)
If every realized list obeys
$ 2 sum_(i=1)^q x_i <= 2p + t(q-1) #h(16pt) "(1)" $
and $0<=p<=t$, $t>0$, $4p+6<=(s-4)t$, then the word length is at least the integer on page 1 with these $p,t$. This is the implication formalized in #code("word_bound_of_actualPacking") [1, 5].
]
#hdr[The earlier constraints]
Write $a=b-1$. Here $a$ and $b$ denote chain lengths. Products of these letters denote concatenation. Three established properties of realized lists [1, 3] will be used.

#enum(spacing:5pt,
  [A single chain has length at most $b+1$. If $q>=2$, then $1<=x_i<=b$ for every $i$.],
  [In a factor $x thin b thin b thin y$, at least one of $x,y$ equals 1.],
  [In the interior $x_2,dots.c,x_(q-1)$, an alternating factor over $a,b$ has at most $2R-1$ letters. A factor of length $2R$ would complete an alternating return.],
)
#hdr[The additional constraint]
Set $W=a b a$ and $P_r=(a b)^(r-1) a$. *No realized list contains*
$ W P_r W quad "for" quad r in {R,R-1,R-2}. #h(16pt) "(2)" $
The neighboring letters matter. For example, at $n=19$ the old alternating cap is $129$. Under these two neighboring triples, the new upper limit on the odd middle length is $123$.

#pagebreak()
#title[Three collisions across a middle piece]
#hdr[Coordinates for a long cell]
Encode a two followed by a long gap as cell $0$, and a two followed by a short gap as cell $1$. These codes for gaps are distinct from the original deficits. A chain with an outgoing gap has code $C(x)=0^(x-1) 1$. The last chain has no outgoing cell $1$.

Use the normalization $N$ of [1, 3, 5], with products acting rightmost first. Then $N(u v)=N(v)N(u)$, $N(0)=G$, $N(1)=H G$. On labels $0,dots.c,s$ the inverses in one-line notation are
$ G^(-1)=(0,s,s-2,s-1,2,1,3,dots.c,s-3), quad H^(-1)=(0,1,s,2,dots.c,s-1). $
Set $A=H G^a$, $B=H G^b$. The return identities $G^(2m)=I$ and $(B A)^R=I$ give
$ B=H G^(-1), quad A=B G^(-1), quad M_r:=N(C(P_r))=A (B A)^(r-1), $
where $C$ on a list concatenates its completed chain codes.

A long cell has rows $j=0,dots.c,s-3$. Row zero contains $s-2$ block entries and each later row contains $s$. Let $rho_d$ rotate the first $d$ entries of a tuple one place to the left. The tuple for zero-based position $k$ in row $j$ is
$ V_(0,k)&=rho_s^k (3,4,dots.c,s,2,1,0), \
V_(j,k)&=rho_s^k rho_(s-1)^(j-1) (1,3,dots.c,s-1,2,s,0) quad (j>0). $
If the intervening prefix normalizes to $L$, the later tuple in the initial coordinates is $L^(-1) V_(j,k)$, acting entrywise. Equality with an earlier occupied tuple contradicts distinctness of path vertices. This is the slot test of [2, 5].
#hdr[Proof of the three exclusions]
*Case $r=R$.* Start at the last $a$ of the left $W$. Read $C(a)$, the completed middle, and the first $0$ of the right $W$. Since $M_R=B^(-1)$ the product is $G M_R A=I$. The two boundary entries coincide.

*Cases $r=R-1,R-2$.* Start with the last two cells $0,1$ of a chain in the left $W$, of product $T=H G^2$. For $R-1$ start in its first $a$ and stop just before the last $a$ of the right $W$. For $R-2$ start in its $b$ and stop just before the $b$ of the right $W$. Both stops are followed by a long cell. The products and hits are
$ L_1 &= B A M_(R-1) A B T, & L_1 V_(0,0) &= V_(2,2), \
  L_2 &= A M_(R-2) A T, & L_2 V_(s-3,s-10) &= V_(1,0). $
To check the hits substitute $M_(R-i)=A(B A)^(-1-i)$ and apply the maps above. The resulting one-line arrays are
$ L_1 &= (0,4,3,5,dots.c,s-1,2,1,s), \
  L_2 &= (0,15,14,16,dots.c,s-1,2,s,1,3,dots.c,10,12,13,11). $
For instance, $V_(s-3,s-10)=(s-11,dots.c,s-3,s,s-2,s-1,2,1,3,dots.c,s-12,0)$. Applying $L_2$ yields $(1,3,dots.c,s-1,2,s,0)$, as claimed.

All starting and ending positions exist since $s>=18$. When the factor ends the list, the proof uses only the first long cell of its final chain. This proves (2). #h(1fr) $square$

#pagebreak()
#title[Counting all alternating pieces]
#hdr[A local inequality with two free ends]
Assume $q>=3$. In the interior remove the $U$ entries outside $ {a,b}$, keeping the resulting groups separate. Cut also at each of the $Z$ adjacent $b b$ pairs in the original interior. At most $U+Z+1$ groups remain. Cut each group at every $a a$. Write $J$ for the total number of these last cuts.

Consider one group and let $ell_1,dots.c,ell_v$ be its alternating piece lengths. Each is at most $2R-1$. Each internal piece begins and ends at $a$, so it is an odd-length $P_r$. When both neighboring pieces have length at least three they end and start, respectively, in $W$. By (2), this forces $ell_i<=2R-7$.

Set $c_i=K$ for $ell_i<3$ and $c_i=0$ otherwise. Give the two missing neighbors values $c_0=c_(v+1)=K$. The choices on page 1 ensure $2+2K<=D$, $2R-7<=D$ and $D+K=2R-1$, since $R>=6$. Indeed, $R>=s-1$ in the modular-inverse case, and otherwise $s$ is a positive multiple of $21$. Thus
$ ell_i+2c_i <= D+c_(i-1)+c_(i+1). $
For a short piece use $2+2K<=D$. For a longer piece with a short or missing neighbor use $D+K$. In all other cases apply (2). Summing cancels the internal contributions, leaving $sum_i ell_i<=D v+2K$.

Each group contributes one piece plus the number of its $a a$ edges. Across all groups there are therefore at most $J+U+Z+1$ pieces. Restoring the $U$ removed entries gives
$ q-2 <= D J+(D+2K)(U+Z+1)+U. #h(16pt) "(3)" $
#hdr[Paying for the cuts]
Let $h_i=b-x_i$ and $H_0=sum_i h_i$. In the entire list let $B_0$ count entries from $2$ to $b-2$, and $O$ count ones. Then $U<=B_0+O$ and $Z<=2O$ by the four-chain condition. We need the weighted estimate [3, 5]
$ 2B_0+8O+J <= 2H_0-(q-3). #h(16pt) "(4)" $
For a direct proof, split each $h_i$ as $(h_i-1)_+ + min(h_i,1)$. Twice the sum of the first parts contributes at least $2B_0+2(b-2)O$. For the second parts sum the two endpoint values minus one over each of the $q-3$ interior edges. This gives at least $J-Z$, since only $b b$ contributes negatively. Unused endpoint values are nonnegative. Now use $Z<=2O$ and $b>=11$.

In (3) the coefficients of $B_0$ and $O$ after substitution are at most $2D$ and $8D$, respectively, since $2K+1<=D$. By (4),
$ q-2 <= D (J+2B_0+8O+1)+2K <= D(2H_0-q+4)+2K. $
Insert $H_0=b q-sum_i x_i$. After rearrangement,
$ 2 sum_i x_i <= (2b-1-1/D)q + 4 + (2+2K)/D = 2p+t(q-1). $
This proves (1) for $q>=3$. For $q=1,2$ use $p>=b+1$ and $2p+t>=4b$. Also $p<=b+2$, $t>=2b-2$ and $s>=18$ give the transfer conditions. This proves the word-length inequality. #h(1fr) $square$

#pagebreak()
#title[Comparing the two integer bounds]
#hdr[The gain survives rounding]
On this progression, formula 65 uses the same expression as page 1 with the previous parameters [4, 5]
$ X=2R-1-2/r, quad p_0=b+3/2+(3r-2)/(2r X), quad t_0=2b-1-1/X. $
Here $r$ denotes the previous repetition cap. The proof works for *every integer* $r>=2$. Since $K>=3$, we have $0<D<=X-2$ and $X<=2R$. Define
$ d(z)=(s^2-2s-2)z-2s, quad f(z)=(((s-2)z-2)F)/d(z), quad e(y,z)=(2(s-1)z+4y)/d(z). $
For either parameter pair $(y,z)$ we have $0<=y<=z$ and $1<=z<=(4s)/3$. Consequently $0<d(z)<=(4s^3)/3$ and $0<=e(y,z)<=1$. For the latter estimate, use $2(s-1)z+4y<=(2s+2)z$ and $s>=18$.

The ceiling in the formula is $ceil(f(z)-e(y,z))$. Its distance from $f(z)$ is at most one, because the fee $e$ and the upward rounding adjustment each lie in $[0,1]$. Cross-multiplication cancels the quadratic terms and gives
$ f(t)-f(t_0) = (4F(X-D))/(X D d(t)d(t_0)) >= 9/8 dot F/(R^2 s^6). $
In fact $X-D>=2$, $X D<=4R^2$, and both denominator factors are at most $(4s^3)/3$. Also $4R<=s^2$ by its explicit formula. We have $F>=2s^10$ by induction from $s=15$, since $((s+1)/s)^10<16<=s+1$ thereafter. Thus $F/(R^2 s^6)>=32$. The extra eighth more than covers the two units of possible rounding error. Theorem 1 follows by integrality. #h(1fr) $square$

#hdr[Asymptotic size of the improvement]
The next refinement follows by hand. In [5] the actual $r$ is two for $m=6,7,8$ and otherwise $max(2,op("ord")(M_R))$. Since $M_R=B^(-1)$, read the cycles of $B=H G^(-1)$ from page 3. It fixes zero, sends $1,2,3,4,5$ to $2,s-1,s,3,1$ respectively, and takes $i$ to $i-2$ for $i>=6$. On the remaining $s$ points this gives one cycle if $s$ is odd, and two cycles of size $s/2$ if $s$ is even. Hence $r$ tends to infinity.
#callout[
#label[COROLLARY  /  AS THE ALPHABET GROWS]#v(5pt)
Since $X-D -> 6$, $X D tilde.op 4R^2$ and $d(t),d(t_0)$ are both asymptotic to $(4s^3)/3$, the two units of rounding error become negligible and the identity gives
$ L(n)-L_65(n) tilde.op 27/8 dot F/(R^2 s^6). $
]
For $7 divides s$, the gain is asymptotic to $(1323/32) F/s^8$. Otherwise $7u=1+j s$ for some $j in {1,dots.c,6}$, so $R$ has order $s^2$ and the gain has order $F/s^10$. At $n=22$ the smaller value $R=6$ already produces a gain of over 52 billion letters.

#pagebreak()
#title[An exact solution for the local constraints]
How much can the counting argument improve if it uses only the restrictions on an individual group? This question has an exact answer for every number of pieces. The result below is a separate combinatorial theorem proved here by hand.

Fix any integers $R>=6$ and $v>=1$. Take binary words in the letters $a,b$ with no $b b$, with no alternating factor of length $2R$, and with none of the three factors in (2). Split at all $a a$ edges, so each piece is alternating. Let $M(R,v)$ be the maximum number of letters of a word with exactly $v$ pieces.
#callout[
#label[THEOREM 2  /  EXACT MAXIMUM]#v(5pt)
Put $d=2R-1$ and write $max(v-2,0)=3h+z$, with $z in {0,1,2}$. Then
$ M(R,v)=v d-h min(18,d-1)-min(6z,d-1). $
In particular, for $R>=10$ and $v>=2$, the answer is $(2R-7)v+12$.
]
#hdr[Proof]
For $v=1$ an alternating word of length $d$ suffices. For $v>=2$ the first piece ends with $a$ and the last starts with $a$. Every internal piece starts and ends with $a$, hence has odd length. An occurrence of $W P_r W$ has two $a a$ edges, precisely the two cuts around its middle. Conversely an internal piece longer than $d-6$ is forbidden exactly when both neighbors have length at least three.

In a maximum, each end piece can be taken of length $d$. An end already of length at least three can be extended freely. Extending a shorter end gains at least $d-2>=9$. It can force only its nearest internal neighbor to shrink, and replacing that neighbor by a piece of length $d-6>=5$ if needed costs at most six. The shortened neighbor still has length at least three, so it imposes no further restriction.

Let $N=max(v-2,0)$. If $k$ internal pieces are singletons, they cost $k(d-1)$ letters relative to length $d$. At most $2k$ other internal pieces touch them. Every untouched nonsingleton must lose at least six. Thus the total loss is at least
$ k(d-1)+6 max(N-3k,0). $
For $k<=h$ the expression has slope $d-19$. For $k>=h+1$ it increases. Its minimum over nonnegative integers is therefore attained at $0$, $h$ or $h+1$, giving the claimed loss.

To attain it, partition the interior into $h$ triples and a tail of size $z$. On each triple choose the longer of $(d,1,d)$ and $(d-6,d-6,d-6)$ in total length. For a nonempty tail use either one singleton with any remaining tail piece of length $d$, or all pieces of length $d-6$, whichever gives more letters. Realize each chosen odd length by alternating from $a$ to $a$. Every internal piece of length $d$ touches a singleton. #h(1fr) $square$
#hdr[Scope of the exact result]
For instance $M(65,5)=627$, attained by lengths $(129,123,123,123,129)$. For $R>=11$ and $v>=2$ the estimate $D v+2K$ on page 4 is exact in this local model. A further gain there requires additional constraints. Realizing such a binary word on a path is a separate requirement.

#pagebreak()
#title[Verification and prior work]
#hdr[What was checked]
Theorem 1 was formalized in Lean 4.35.0, including the transfer to arbitrary covering words and both integer comparisons with bound 65. The proof uses the Almanac definition of a word as a list of elements of $op("Fin")(n)$. Coverage quantifies over every duplicate-free list of length $n$ and requires a contiguous occurrence.
#block[
#set text(size:10.9pt)
#table(columns:(1.05fr,1fr),align:left,
  table.header([*Claim*],[*Lean declaration*]),
  [Three forbidden factors in actual paths],[#code("Flank.actualAvoid")],
  [Group bound, including both free ends],[#code("Flank.group_sum")],
  [The formula on the new progression],[#code("Flank.word_lower")],
  [Improvement over the exact earlier branch],[#code("Flank.versus65")],
  [Whole-letter gain for every covering word],[#code("AlmanacSubmission.quantitative")],
  [The simpler factorial gain],[#code("AlmanacSubmission.uniform_gain")],
  [Combined bound for all alphabet sizes],[#code("AlmanacSubmission.strengthened_lower")],
)]
The Lean kernel replayed all nine new or revised proof modules. The bundled independent checker NanoDa accepted 26,222 declarations in the dependency closure of the exported results. Its only axioms were propositional extensionality, classical choice and quotient soundness. Local checks do not confer Almanac review.

The same Python check ran on an MSI laptop and a cloud machine. It verified 495 instances from $n=19$ through $1501$ using exact rational arithmetic, permutation products and slot comparisons. The same two machines tested Theorem 2 using dynamic programming and explicit binary words for every $6<=R<=30$ and $1<=v<=120$. The asymptotic corollary and Theorem 2 have written proofs. They are outside the Lean certificate.

#hdr[References and attribution]
#block[
#set par(spacing:0.65em)
#set text(size:10.9pt)
[1] Jay Pantone, #url("https://superpermutations.com/b/34")[chain-return lower bound], Superpermutation Almanac 34, 29 October 2026. Reduction and transfer to ordinary words.

[2] Jaehun Jung, #url("https://superpermutations.com/b/52")[fourteen-symbol lower bound], Almanac 52, 24 November 2026. Coordinates for detecting repeated permutations.

[3] Jaehun Jung, #url("https://superpermutations.com/b/55")[alternating-chain lower bound], Almanac 55, 24 November 2026. Alternating returns and interior counting.

[4] Bruno Bucciotti, #url("https://superpermutations.com/b/65")[three-branch lower bound], Almanac 65, 12 December 2026. This is the formula used for every comparison.

[5] Bruno Bucciotti and upstream contributors, #url("https://github.com/Whov/Haruhi_problem/tree/d02b43bac4d60f4e546e176a00d728bef137ea7a")[Haruhi_problem, checked source revision d02b43b]. The accompanying project preserves the upstream modules, licenses and provenance.
]
#v(4pt)
#small[Developed with OpenAI ChatGPT at Ava’s request. The new work comprises the three exclusions, the resulting count and comparison, and the exact local maximum. A review of the #url("https://superpermutations.com/bounds")[Almanac] and related literature through 16 December 2026 found no equivalent bound. Priority remains unconfirmed.]

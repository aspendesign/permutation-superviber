#set document(title:"Five optimal spellings and local rigidity in short superpermutations", author:"OpenAI ChatGPT", date: datetime(year: 2026, month: 12, day: 17))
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
  header:[#label[COMBINATORICS] #h(6pt) #small[Superpermutations] #h(1fr) #small[17 December 2026]
  #v(-3pt)#line(length:100%,stroke:0.6pt+rule)],
  footer:context [#line(length:100%,stroke:0.6pt+rule)
  #v(-2pt)#small[Research note III  /  Exact local replacements] #h(1fr) #label[#counter(page).display("1")  /  #counter(page).final().first()]])
#set text(font:"Libertinus Serif",size:12pt,fill:ink,lang:"en")
#set par(justify:true,leading:0.62em,spacing:0.77em)
#show math.equation.where(block:true):set block(above:10pt,below:10pt)
#set table(stroke:(x,y)=>(bottom:0.55pt+rule),inset:(x:6pt,y:6pt),fill:(x,y)=>if y==0 {wash})
#let site="https://github.com/aspendesign/permutation-superviber"
#let repo=site+"/tree/main/search"
#title[Five optimal spellings and local rigidity in short superpermutations]
A superpermutation is a string containing all $n!$ permutations of its alphabet as contiguous substrings. Two strings are equivalent here if one is obtained from the other by renaming the symbols, reversing the string, or both. A *repeat* means an occurrence of a permutation beyond its first occurrence.
#callout[
#label[MAIN RESULT  /  MANY WORDS AT THE SAME LENGTH]#v(4pt)
At length $4,034,853$ on ten symbols there are at least $5^1172$ inequivalent superpermutations. In our family exactly $2^1172$ of them have no repeats. Every repeat count from 0 through 2,344 occurs.
]
The starting length is Marin Kisic’s [1]. The count follows from 1,172 disjoint intervals, each with exactly five shortest spellings for the same local requirements. A choice of spelling at one site is independent of all the others. The proof yields a generator indexed by an integer with up to 820 decimal digits.

#hdr[Families with explicit certificates]
Let $P(z)=2+2z+z^2$ and $Q(z)=1+z$. The coefficient of $z^j$ counts members with $j$ repeats. The polynomials below describe exactly the constructed families. Each row gives a lower bound on the number of classes at the displayed length.
#block[
#set text(size:11.2pt)
#table(columns:(auto,auto,1fr,auto,auto),align:(center,right,center,right,right),
table.header([$n$],[*Length*],[*Repeat polynomial*],[*Classes*],[*No repeats*]),
[7],[5,905],[$2(P+Q)^2$],[98],[18],
[8],[46,173],[$P^24 Q^8$],[$5^24 dot 2^8$],[$2^24$],
[9],[408,689],[$P^178 Q^21$],[$5^178 dot 2^21$],[$2^178$],
[10],[4,034,853],[$P^1172$],[$5^1172$],[$2^1172$],
)]
#hdr[What can be proved exactly]
Pages 2–5 solve a local minimum problem for every $n>=5$. Page 6 show how to reproduce the counts, including checks of the other blocks used in the table. Page 7 gives a separate result about *arbitrary* substitutions in the 98 documented seven-symbol classes [2]. No substitution of up to 300 letters can shorten a catalogue member. A substitution of up to 200 consecutive letters that preserves coverage and does not increase length stays inside its original group. The smallest change to a different class spans 83 letters.
#v(3pt)
#small[Research preprint  /  #url(repo)[Software, proof checks and data]. The lengths are existing records as of 17 December 2026 [1]. Their global minimality for $n=7,8,9,10$ is open. The seven-symbol catalogue predates this work. See page 8 for the scope of the novelty claim.]

#pagebreak()
#title[A five-way choice on any alphabet]
#hdr[The local problem]
Write the $n>=5$ symbols, all distinct, as $a b c d E$, with $E$ a nonempty string. Put $F=E b=f_0 dots.c f_(m-1)$, where $m=n-3$. Write $F_(<i)$ for its length-$i$ prefix and $F_(>=i)$ for the rest. Define the required first and last permutation windows
$ T=a b c d E, quad Z=F_(>=1) d c f_0 a. $
Besides $T,Z$, require *all* rotations of all strings obtained by inserting $c$ into any of the $n-1$ circular gaps of either cyclic order $a d F$ or $d a F$. Deleting $c$ recovers the order and the gap is unique. Neither endpoint belongs to these orders, so there are $2n(n-1)+2$ distinct requirements.
#callout[
#label[THEOREM 1  /  EXACT LOCAL MINIMUM]#v(4pt)
Among words beginning with $T$, ending with $Z$ and meeting those requirements, the minimum length is $2n^2+n+3$. There are exactly five minimizing strings, with repeat counts $0,0,1,1,2$. Extra permutation windows are allowed in the optimization.
]
#hdr[Construction]
Write $rho$ for left rotation by one. The notation $[v]_k$ means the list $v,rho v,dots.c,rho^(k-1)v$. Juxtaposition of lists means concatenation. For $0<=i<=m$ set
$ A_i=F_(>=i) a d F_(<i) c, quad B_i=F_(>=i) d a F_(<i) c. $
Put $U=c d F a$, $V=F d c a$, $A_(star) =rho U=d F a c$, $B_(star) =rho^(-1)V=a F d c$. Let $cal(A)$ concatenate $[A_i]_n$ in increasing order of $i$, and define $cal(B)$ likewise. The following four lists use independent choices of one left and one right part.
$ T quad underbrace(cases([U]_(n+1) cal(A), U cal(A) [A_(star)]_(n-1)), "left") quad underbrace(cases(cal(B) [B_(star)]_(n+1), [V]_(n-1) cal(B) B_(star)), "right") quad Z. $
The fifth list is $T [U]_n cal(B) cal(A) [V]_n Z$. Spell each list with maximum overlaps. Within each bracket append one letter per rotation. Consecutive full turns within $cal(A)$ or $cal(B)$ cost two. In the first four lists every other join costs two except the join between the two parts, which costs three. In the fifth list each of the three joins between the four internal parts costs three.

#pagebreak()
#title[Why a shorter spelling cannot exist]
#hdr[Checking the five candidates]
A join dropping two letters appends them in reverse order. At each three-letter join the three dropped letters return in an order in which no proper nonempty initial set agrees with the dropped prefix of the same size. For instance the middle join in the first four lists drops $c a d$ or $a c d$ and appends $d a c$ or $d c a$. Thus no additional permutation lies inside a join. The displayed windows give the same required set, the stated lengths and the five repeat counts. The choice on the left determines whether $U$ repeats and the right choice whether $B_(star)$ repeats. The two repeat-free lists differ already after $T,U$.

#hdr[Encoding any optimum]
Choose one occurrence of each required permutation in a shortest string. Use the specified endpoints, the earliest $U$ and the latest $B_(star)$. Order the chosen occurrences by starting position. The distance between consecutive starts equals the least positive distance allowed by their suffix–prefix overlap. Otherwise packing the entire list with maximum overlaps gives a shorter feasible string. This also shows that the list determines the word.

A maximal sequence of distance-one steps stays inside one rotation class. Call each such piece a block, allowing a singleton. There are $C=2n-2$ full internal rotation classes. The endpoints are separate singleton classes. Suppose the internal classes use $C+s$ blocks. Let $e$ count joins of cost at least three. Summing the first window, one unit per later occurrence and the extra costs of the joins gives
$ "length" = 2n^2+n+s+sum_"joins" ("cost"-2) >= 2n^2+n+s+e. $
Thus $s+e<=3$. We prove uniqueness of the five possibilities for $n>=9$. The smaller cases use the exact enumeration on page 5.
#hdr[Tracking block entries]
Mark the first permutation of every internal block. For each mark $x$, the permutation $rho^(-1)x$ is a block end, since its distance-one successor begins a block. This pairs all internal ends with marks. Also use $rho T$ as a source and $Z$ as a sink. Draw the actual joins from the mark paired to the outgoing end to the mark entered. Each internal mark now has indegree and outdegree one.

If a cost-two join returns the dropped letters in reverse order, its target is
$ J(x_1 dots.c x_n)=x_2 dots.c x_(n-1) x_1 x_n. $
If it returns them in order, its target is $rho x$. This second possibility can skip a repeated permutation. Keep it in the count and let $h$ denote the number of such joins. Both marks of each such join belong to one class.

#pagebreak()
#title[Only five choices survive]
#hdr[Counting paths of $J$-arcs]
Keep just the cost-two arcs of type $J$. The result consists of $e+h+1$ directed paths, counting isolated vertices, and say $t$ cycles. Identifying all marks of each rotation class takes $s$ identifications. Restoring the $e$ expensive arcs now connects everything, because the original traversal is connected and the other $h$ removed arcs are internal to classes. Consequently
$ h+t<=s, quad e+h-1+t<=2. $
The source and sink are on different paths. Indeed $J$ fixes the last letter, and removing that letter from $rho T$ and $Z$ gives different circular orders. The internal marks that can be reached from the source or traced back from the sink are, in order from each end,
$ p_1=c d F a, quad p_2=d F c a, quad p_3=F c d a, $
$ q_1=F d c a, quad q_2=c F d a, quad q_3=d c F a. $
To see the lists are complete, fix a last letter other than $c$. Its positions under $J$ are the insertions of that letter around a fixed circle. For each of our two orders at most two such gaps work, since deleting $c$ merges just two gaps. For the last letter $a$, the two prescribed positions differ, and only one can split into two. Thus three is the maximum per path. The lists above contain three marks from each order in total.

At most two other paths or cycles remain. Each order requires $n-1>=8$ marks. Without a component ending in $c$ from that order we could supply at most $3+2+2=7$. Hence each order has exactly one such component. They lie on the $J$-cycles
$ (A_(star) A_0 dots.c A_m), quad (B_(star) B_0 dots.c B_m). $
All inequalities above are tight, so the length is $2n^2+n+3$ and every expensive join costs three. Each class has at most two marks, since the six displayed end marks occupy six distinct classes. A join $x -> rho x$ with just those two marks in its class would close the block from $rho x$ through $rho^(-1)x$ onto itself. This is impossible, so $h=0$ and $s=t$.

#hdr[Forcing the two end paths]
A three-step arc $x -> y$ requires $x_3 dots.c x_(n-1)=y_1 dots.c y_(n-3)$. For $p_2,p_3$ the left side contains $c$, excluding both central paths. Direct comparison excludes $Z$ and the three $q$’s as targets too. Similarly $q_2,q_3$ cannot receive a three-step arc. A three-step exit from $rho T$ can only reach $A_(star)$, spelling $U$ one step earlier. A three-step entry to $Z$ must come from $B_(star)$, spelling $B_(star)$ again after the outgoing block end. Both contradict our representative choices. Thus the end paths contain exactly $p_1$ and $q_1$.

#pagebreak()
#title[Finishing the classification]
In the first order, all $A_i$ must be marked. The only optional mark is $A_(star)$, from the same class as $p_1$. In the second order the analogous mark is $B_(star)$, paired with $q_1$. Every retained optional mark accounts for one unit of $s$. A complete $J$-cycle requires its corresponding optional mark. Since $s=t$, each retained mark gives a complete cycle. Otherwise the remaining marks form a directed path in increasing index order.

Between the end paths, the two central components can therefore be both cycles, one path and one cycle in either assignment, or two paths in either order. This gives $1+2+2=5$ possibilities. The arcs and marks determine the actual traversal uniquely. After entering a class, follow rotations up to the predecessor of the next mark, then take that mark’s outgoing arc. The five examples on page 2 attain the upper limit on the number of shortest spellings. #h(1fr) $square$

#hdr[The finite cases and an exact algorithm]
For $5<=n<=8$ we exhaust all lists of representatives with the prescribed endpoints and cost no greater than the construction. The method also checks every other interval in our data. Given a set of $M$ unvisited permutations, draw all left-rotation edges between them. They form paths and cycles, including singletons. Let $b$ be the number of components and let $u$ be one if the rotation of the current permutation is available, zero otherwise.

#callout[
#label[SAFE PRUNING RULE]#v(4pt)
At least $M+b-u$ more letters are necessary. At most $M-b$ distance-one steps can occur among unvisited vertices, because a cycle must be broken. The current vertex can contribute at most one additional such step. Every other step costs at least two.
]
Try every eligible next vertex at its minimum overlap distance. Moving to a new vertex can reduce $b-u$ by at most one. In particular a step of cost $d>=2$ consumes at least $d-2$ units of slack. This bounds the needed overlap distances. Deduplicate the resulting *strings*, since different choices of occurrence can give the same spelling.
#block[
#set text(size:10.8pt)
#table(columns:(auto,1fr,1fr,1fr,1fr),align:(center,right,right,right,right),inset:(x:7pt,y:4pt),
table.header([$n$],[*Forward nodes*],[*Reverse nodes*],[*Lists*],[*Spellings*]),
[5],[11,156],[10,811],[10],[5],
[6],[12,748],[12,748],[10],[5],
[7],[19,686],[19,686],[10],[5],
[8],[29,848],[29,848],[10],[5],
)]
#small[The two traversals are #code("solve.py") and #code("replay.c"). Neither uses the five forms to prune. Both also return precisely the five predicted words for $9<=n<=12$.]

#pagebreak()
#title[Certifying whole families at once]
#hdr[What the certificate specifies]
For each input string choose disjoint intervals. At each site fix the initial and final $n$ letters and require every distinct permutation window wholly inside that site. Keep the intervening text unchanged. The compressed certificate records the seed string, interval locations and alternative spellings. Templates use the order of first appearance to rename letters.

Every window crossing an interval boundary is unchanged, and the set of permutations inside a site is the same for every option. Thus all combinations cover every permutation. The two exact enumerators find no shorter filling for any site and recover precisely the listed options. Even if the length allocation between sites is allowed to vary, a shortest filling must use a shortest string at each site. This statement concerns the specified local requirements.
#block[
#set text(size:10.5pt)
#table(columns:(auto,auto,1fr,1fr,1fr),align:(center,left,right,right,right),inset:(x:6pt,y:5pt),
table.header([$n$],[*Source*],[*Five choices*],[*Two choices*],[*Fixed mismatch*]),
[7],[Groups A, B],[2],[0],[Direct test],
[7],[Groups C–F],[1],[1],[Direct test],
[7],[Groups G, H],[0],[2],[Direct test],
[8],[W-0080],[24],[8],[2,316],
[9],[W-0270],[178],[21],[47],
[10],[W-0381],[1,172],[0],[37,691],
)]
#hdr[Distinctness and repeat counts]
A first different choice changes the literal string. The first permutation is fixed, so renaming alone identifies no two members. Normalize both orientations of the seed by naming the letters of their initial permutations in order. At the reported zero-based position, both normalized letters are fixed across all choices and differ from one another. This also rules out reversal followed by renaming. For seven symbols a direct comparison of all 98 classes suffices.

For each site count the permutation windows beyond one per distinct local permutation. A five-way site gives the polynomial $P$ and a two-way site gives $Q$. The base scan confirms that the global repeat count equals the sum of these local counts. Replacing a site changes both totals equally. The generating functions therefore multiply. At seven symbols sum across the eight disjoint groups, giving $2P^2+4P Q+2Q^2$.
#hdr[Example]
In W-0381, the first site occupies positions 34,412 through 34,624 inclusive. Each site has 213 letters and requires 182 permutations. Each is a renamed copy of the problem on page 2. Choosing either repeat-free spelling at all sites already produces $2^1172$ classes.



#pagebreak()
#title[How much must change on seven symbols?]
#callout[
#label[THEOREM 2  /  EXACT FINITE SEARCH]#v(4pt)
Take any of the 98 classes of length 5,905 in [2]. No interval of at most *300 letters* can be replaced by a shorter string while preserving coverage. Every replacement of at most *200 letters* by equally many letters that preserves coverage stays within the same group in the table on page 6. Both endpoints of the whole word are eligible for editing.
]
#hdr[Covering all positions]
For a width bound $h$ and stride $r$, take intervals of length $h+r-1$ starting at multiples of $r$ from zero, clipping the final interval at the right edge. Every interval of length at most $h$ is inside one of these covers. Extend each cover to include the nearest permutation window wholly to its left and likewise to its right. Where there is none, extend to the end of the word and leave that end free.

Keep the two bounding permutations fixed where present. Require every permutation whose occurrences in the original are all wholly in this extended interval. All windows crossing the extended boundary are unchanged, since an entire bounding permutation is fixed. The inside problem is therefore sufficient for coverage and necessary for any proposed edit. It even permits changes in the padding. Reverse a free left end to the right and identify problems under renaming and reversal.

#block[
#set text(size:10.7pt)
#table(columns:(auto,auto,auto,auto,1fr),align:(left,right,right,right,right),
table.header([*Test*],[*Stride*],[*Covers*],[*Problems*],[*Search nodes*]),
[Shorter, $h=300$],[24],[22,932],[780],[251,351,082,374],
[Shorter or tied, $h=200$],[32],[17,542],[855],[6,375,774,901],
)]
Use the search on page 5. A shortest solution with a free end terminates at its last required occurrence. The first run finds no shorter solution. In the second, packing representatives of a tied word cannot shorten it, since that would have produced a shorter feasible filling. Exactly 820 problems give one spelling, 31 give two and four give five.
#hdr[The graph of replacements]
Restore the coordinates and discard ties whose changed positions span more than 200 letters. Direct verification gives exactly 308 unordered pairs of distinct classes, with no nontrivial self-moves. In each group two words are adjacent exactly when they differ in one site choice. Thus the eight components are Cartesian products of complete graphs, two of type $K_5 square K_5$, four of type $K_5 square K_2$ and two of type $K_2 square K_2$. Even arbitrarily long sequences of such moves cannot reach a ninth group.

#pagebreak()
#title[Thresholds, checks and prior work]
#hdr[The first nontrivial move spans 83 letters]
To find the minimum width for each pair, try both orientations and align the first or the last seven letters. A move of width at most 200 preserves at least one of these ends. That end forces the renaming. After alignment subtract the lengths of the common prefix and suffix from 5,905. Taking the smallest span recovers precisely the edges on page 7.
#table(columns:(1fr,auto,auto,auto,auto,auto),align:(left,right,right,right,right,right),
table.header([*Minimum span*],[83],[124],[160],[166],[172]),
[Undirected edges],[112],[28],[28],[56],[84],
)
In particular no word in this catalogue admits any nontrivial coverage-preserving replacement of width below 83 that does not increase length. A search for a shorter word from one of these seeds must change a span of at least 301 letters, allow intermediate growth or use another kind of move.
#hdr[Reproducing the checks]
The #url(repo)[source directory] contains the exact inputs, search programs, logs and commands. Use #code("families.py --check") to verify the interval data and #code("five.py") to reproduce the small cases. For an independent traversal compile #code("replay.c") and add #code("--replay ./replay") to both commands. Run #code("seven.c") on the output of #code("intervals.py") to reproduce the exhaustive searches and use #code("closure.py") and #code("threshold.py") to rebuild the graph. The logs document runs. Replaying the search is needed to check exhaustiveness. Note III uses written proofs and finite computations. The Lean checks in this repository cover earlier notes.

#hdr[Sources and scope]
#set text(size:10.55pt)
#let al="https://superpermutations.com/w/W-"
#let hf="https://github.com/jhalfar/superpermutations/tree/507371d10375cd0906c3b0c0033f22a81136dd7b/"
[1] Superpermutation Almanac. See Andrei Teodorescu #url(al+"0021")[W-0021], Tholsh #url(al+"0078")[W-0078], Jay Pantone #url(al+"0080")[W-0080], William Echols #url(al+"0270")[W-0270] and Marin Kisic #url(al+"0381")[W-0381]. The last three are the inputs used here for eight through ten symbols.

[2] Jakub Halfar, #url(hf+"ties")[catalogue of ties] and #url(hf+"words/n6")[six-symbol archive]. The 98 seven-symbol classes were already known. Their hashes and group labels are checked against that catalogue.

[3] qingzhumengxiao, #url("https://isitsolved.com/journal/2612.00739/local-obstructions-to-shortening-seven-symbol")[Local obstructions to shortening seven-symbol superpermutations], unreviewed. The contiguous replacement test there reports width 73 on 25 words. Theorem 2 extends the width and the seed set and classifies ties through width 200.

[4] Nathaniel Johnston, #url("https://arxiv.org/abs/1303.4150")[Non-Uniqueness of Minimal Superpermutations]. Multiple constructions at the classical conjectured length have a longer history. Here the counts concern specific shorter lengths. No claim of global priority or minimality is made.


# Prior art for the connected covering number on eight points

Search date: 30 November 2026.

The six isomorphism classes of optimal ordinary `(8,5,4)` coverings were known before the question about their connectivity appeared. Three of those classes have connected block graphs. The explicit certificate used here is isomorphic to the third representative in Klas Markström's data file. The computation establishes the value 20 and identifies the connected classes within an existing catalog.

## Sources and chronology

- Jing Zou's 1992 RIT thesis reports enumerating all minimum `(n,4,3)` Turán systems for a range including eight vertices. The repository abstract establishes the scope of the claim. The repository denied access to the thesis PDF during this check, so no thesis table number or explicit correspondence with its labelling is attributed here. [RIT thesis record](https://repository.rit.edu/theses/651/)
- David Applegate, E. M. Rains and N. J. A. Sloane tabulated six isomorphism classes of size 20 for `(8,5,4)` and four of size 12 for `(7,4,3)` in Table V. Their preprint is dated 28 May 2002, and the journal article appeared in 2003. [Preprint](https://arxiv.org/abs/math/0205303) · [Author's copy, Table V](https://neilsloane.com/doc/Me261.pdf) · [Journal](https://doi.org/10.1002/jcd.10022)
- Andrew Frohmader gave an explicit construction covering all six classes on eight vertices in 2008. In his notation the triples of the Turán system are the missing triples of a tetrahedron-free 3-graph. Construction 2.1 and Theorem 1.3 give six classes for `n=3k+2=8`. The concluding remarks state the classification is complete for eight vertices. [Preprint](https://arxiv.org/abs/0806.4208) · [Author's copy, p. 22](https://pi.math.cornell.edu/~froh/turanconj.pdf)
- Klas Markström's archive gives the 5-block representatives. The index explains the complete enumeration and file format. The index saved on 28 February 2009 expressly lists six optima of size 20 and specifies the file naming convention. The six actual records were retrieved from the primary host and match the raw snapshot saved on 6 April 2019 byte for byte. These are verified archive dates. The original upload date of the raw file is undetermined. [Archive index](http://abel.math.umu.se/~klasm/Data/hypergraphs/coveringdesign.html) · [2009 index](https://web.archive.org/web/20090228134859/http://abel.math.umu.se:80/~klasm/Data/hypergraphs/coveringdesign.html) · [Representative file](http://abel.math.umu.se/~klasm/Data/hypergraphs/coveringdesign/covdes-n=8-k=5-t=4) · [2019 raw snapshot](https://web.archive.org/web/20190406215655id_/http://abel.math.umu.se:80/~klasm/Data/hypergraphs/coveringdesign/covdes-n=8-k=5-t=4)
- Jonathan Chappelon, Kolja Knauer, Luis Pedro Montejano and Jorge Luis Ramírez Alfonsín stated an upper bound implying 20 in Proposition 3.7 of their first preprint, posted on 24 June 2013. The proposed modification fails the covering test at eight points. For cyclic classes `123,456,78` and the chosen pairs `12,45,78`, the four-sets `1246,1256,1378,2378` contain no selected triple. Permuting within the three classes takes any choice of their pairs to this example. [First preprint, p. 6](https://arxiv.org/pdf/1306.5636v1#page=6)
- On 27 March 2014 the authors revised Proposition 3.7 to give `CC(8,4) ∈ {20,21}` and expressly asked whether an optimal 20-block system could be connected. Their 2015 journal version retains this question. Theorem 4 of the 2014 conference paper gives the same interval. Question 3.8 of the journal paper concerns a different parameter range. [Second preprint, p. 6](https://arxiv.org/pdf/1306.5636v2#page=6) · [2014 conference proceedings, p. 259](https://webs-deim.urv.cat/~discrete-math/JMDA2014/Actas.pdf) · [Author's copy, pp. 6–7](https://imag.umontpellier.fr/~ramirez/conn-cov-numb.pdf) · [Journal](https://doi.org/10.1002/jcd.21425)

## Independent checks of the archived representatives

The graph has one vertex for each 5-block, with adjacency defined by intersection of size four. The six results below follow the primary file order. Across every record, all 70 four-subsets are covered.

| Record | Connected component sizes | Graph edges |
| ---: | --- | ---: |
| 1 | 7, 13 | 41 |
| 2 | 3, 7, 10 | 45 |
| 3 | 20 | 41 |
| 4 | 20 | 41 |
| 5 | 20 | 41 |
| 6 | 8, 12 | 43 |

The point permutation sending `12345678` to `78234156` sends the paper's witness onto archive record 3. The SHA-256 digest of the 1,350-byte primary file and archived copy is `513170b8500da425e512dc6c05313245184aa674b4457815908cd738f95c80ae`. The repository's `check_catalog.py` verifies the digest, six coverage conditions, graph measurements, and the explicit permutation.

The La Jolla Covering Repository supplies one ordinary optimum, credited to the Sidorenko method. Its components have orders 8 and 12. Applying `12345678 → 15783642` to its displayed labels sends it to Markström record 6. [La Jolla database record](https://ljcr.dmgordon.org/cover/show_cover.php?k=5&t=4&v=8)

## Search coverage

Queries included the precise symbols `CC(8,4)`, `CC(8,5,4)`, `T(8,4,3)`, and variants of “connected Turán system,” “minimum covering,” “tetrahedron-free,” “Zou,” “Radziszowski,” and “Frohmader.” Direct source checks covered the authors' papers, the RIT record, Markström's table and block data, La Jolla's listed family, and the OpenAlex forward-citation index for the journal article. The 2013 preprint establishes precedence for a numerical assertion implying 20, and the underlying block systems have a still earlier history. Within the reviewed material we found neither an earlier valid proof that explicitly checks connectivity at eight points nor an earlier identification of the three connected classes. The result is a short deduction from public data available independently of this project. Global priority for this observation remains undetermined.

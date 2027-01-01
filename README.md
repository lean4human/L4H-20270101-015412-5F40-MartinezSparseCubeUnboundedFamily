# An unbounded family of sparse decimal cubes

## Original statement

Select a cube $c=x^3$ of a positive integer $x$ if its usual decimal expansion contains at most three distinct digits and its last digit is nonzero. Zeros elsewhere are allowed.

For every integer $m\ge0$ the cube $(10^m+1)^3$ is selected. These cubes are unbounded. For each integer $B\ge0$ there exists an integer $m\ge0$ with $(10^m+1)^3>B$.

## Source or original work

Gonzalo Martínez, OEIS A385175, fixed revision 22, July 10, 2025

## Definitions and assumptions

Use ordinary decimal digits without leading zeros and count different digits once.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Cubes with at most three distinct decimal digits and a nonzero last digit

https://raw.githubusercontent.com/oeis/oeisdata/9b59c758280f870fb681f548fc4827e5ee2fc91c/seq/A385/A385175.seq

Paper 6b369f46a963632cc7b95651 / 3 / root

SHA-256: d99c3452ab897d56bb082bfe284c4b035605988f7b14f42c5bb0c17e87dffae0

Gonzalo Martínez, OEIS A385175, revision twenty two, lines five and six, construction for every nonnegative exponent and its unbounded range.

Cubes using at most three distinct digits, not ending in 0.
This sequence has infinitely many terms since (10^m + 1)^3 is a term for all m >= 0.

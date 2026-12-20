# leanonme mark primitive

the leanonme mark is a lean and its prop. one stave leans on the ground line at slope 4/3, and a second stave, perpendicular to the first, presses against its center of mass across a boundary cut. each stave stands because the other holds it.

## frame

- viewbox `0 0 512 512`, one `<path id="mark">` with `fill-rule="evenodd"`, fill `#000000` in `assets/mark.svg` and `#ffffff` in `assets/mark-dark.svg`
- ink box `377 x 301.42`, centered on `(256, 256)`, with the ground line at `y = 406.71`
- stave width `s = 55` and boundary cut `g = 29`, the line weight of the colonytech marks, which holds the cut open down to 32 px
- unit `k = 7123 / 120 = 59.358...`, set by the ink width `5k + 35s / 24 = 377`

## construction

coordinates in this section run with y upward from the lean foot.

- lean direction `u = (-3/5, 4/5)` and normal `n = (4/5, 3/5)`
- lean foot `a = (0, 0)`, center of mass `m = a + 3k u`, top `b = a + 6k u`
- prop foot `c = m - 4k n = (-5k, 0)`
- triangle `a c m` is a 3-4-5 right triangle with `|am| = 3k`, `|cm| = 4k`, `|ac| = 5k` and its right angle at `m`
- both feet are level cuts on the ground line, the lean top is a square cut, and the prop end is a square cut centered on `m`
- the prop is perpendicular to the lean, so its square end runs parallel to the lean face; the cut between them is a band of width `g` at the lean's own slope, a leaning boundary cut

## statics

the statics treat each stave as a rigid body on its centerline. the lean carries weight `w` at `m`, the prop acts as a light strut, the cut is a smooth contact, and both feet sit in seats on the ground line.

- a smooth contact pushes along the normal to the lean and a strut pushes along its own axis; the prop satisfies both at once because it is perpendicular to the lean, so the right angle at `m` is the equilibrium condition itself
- moments about `a` give `w (9k/5) = t (3k)`, so the prop thrust is `t = 3w/5`
- weight and thrust both act at `m`, so the ground reaction at `a` passes through `m` and runs along the lean, with magnitude `r = 4w/5`
- the force triangle `w : t : r = 5 : 3 : 4` has its sides perpendicular to `ac`, `am` and `cm` in turn; the force diagram is triangle `a c m` itself turned a quarter turn, so the triangle is its own reciprocal figure in maxwell's sense
- the ground reactions are `(-12w/25, 16w/25)` at `a` and `(12w/25, 9w/25)` at `c`; their vertical parts sum to `w` and their horizontal parts cancel, so the ground works as the tie between the feet
- held by friction alone, the lean foot needs a coefficient of at least `3/4` and the prop foot at least `4/3`, a reciprocal pair

## readings

- each stave holds the other upright, the lean on me reading
- the long stave with the short stave meeting it at mid-length draws a lambda, `λ`
- the prop meets the lean at its midpoint at a right angle, as the crossbar of a turnstile `⊢` meets its stem (stem `6k`, crossbar `4k`, ratio `3 : 2`); the mark is that turnstile tipped onto the ground line, resting on the ends of its stem and crossbar
- the boundary cut runs at slope 4/3 and carries the thrust `t` from body to body

## path

the path holds two closed subpaths in lowercase relative commands, rounded to thousandths from the exact rational corners.

| body | corners in svg coordinates |
| :--- | :--- |
| lean | `(375.75, 406.71) (444.5, 406.71) (218.435, 105.29) (174.435, 138.29)` |
| prop | `(159.167, 406.71) (274.58, 320.15) (241.58, 276.15) (67.5, 406.71)` |

## checks

- resvg renders the mark at 512, 64 and 32 px on `#ffffff` and `#000000`; the cut reads as a clear band at 64 px and above, and at 32 px its darkest midline pixel holds 207 of 255 on `#ffffff` and 48 on `#000000`, so the band stays open
- evenodd and nonzero renders match pixel for pixel, since the two subpaths are disjoint
- the dark file differs from the light file in its fill value alone

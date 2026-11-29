#!/usr/bin/env python3
"""Make ChallengeFamily.lean.
The script copies the definitions from PeakSets/Defs.lean and PeakSets/Family.lean.
The script copies each theorem statement from PeakSets/Family.lean.
Thus the statement file and the proof files have the same text.
Usage: python3 tools/gen_family.py   (run in the directory lean/)"""
import pathlib, re
here = pathlib.Path(__file__).resolve().parent.parent
defs = (here / 'PeakSets' / 'Defs.lean').read_text()
fam = (here / 'PeakSets' / 'Family.lean').read_text()

def between(text, start, stop):
    a = text.index(start)
    return text[a:text.index(stop, a)].rstrip() + '\n'

core = between(defs, '/-- The index `i` is a peak of `π`.', '/-- Part (b) of the Equidistribution Conjecture for all')
sets = between(fam, '/-- The set `S ⊆ [3 * m + 15]` with the composition `κ(S) = (4, 4, 3^m, 4, 4)`.', '/-! ## More sets -/')

NAMES = ['kappa_badSet', 'kappa_goodSet', 'card_badSet', 'card_goodSet', 'badSet_one',
         'goodSet_one', 'isConjecturedForm_badSet', 'peakCount_ratio', 'peakCount_badSet_lt',
         'not_isMaximizer_badSet', 'equidistributionB_family_false',
         'equidistributionB_false_infinite']

def statement(name):
    m = re.search(r'(/--(?:(?!-/).)*-/\ntheorem ' + name + r'\b.*?) :=', fam, re.S)
    assert m, name
    return m.group(1) + ' := by\n  sorry\n'

HEAD = '''module

public import Mathlib

/-!
# Part (b) of the Equidistribution Conjecture for peak sets is false for infinitely many pairs

Source: S. Billey, K. Burdzy, B. E. Sagan, "Permutations with given peak set",
Journal of Integer Sequences 16 (2013), Article 13.6.1, Conjecture 19.
The preprint is arXiv:1209.0693v1. There the same statement is Conjecture 6.1.
The file `Challenge.lean` quotes the definitions and the conjecture from the paper.

Part (b) of the conjecture says this. Let `n` and `s` be fixed. The compositions `κ(S)` of the
sets `S` that maximize `#P(S; n)` among the sets with `s` elements are precisely the compositions
of the form `((q + 1)^{m₁}, q^{m₂}, (q + 1)^{m₃})`, where as many of `m₁` and `m₃` are positive as
possible.

The file `Challenge.lean` refutes part (b) for `n = 18` and `s = 4`. This file refutes part (b)
for `n = 3 * m + 15` and `s = m + 3`, for each `m ≥ 1`. The case `m = 1` is `n = 18` and `s = 4`.

The definitions `IsPeak`, `peakSet`, `peakCount`, `bounds`, `kappa`, `IsTuran`,
`IsConjecturedForm`, `IsMaximizer` and `EquidistributionB` are the definitions of
`Challenge.lean`. The text is the same.

The new definitions are two sets for each `m`.

* `badSet m` has the composition `(4, 4, 3^m, 4, 4)` for `n = 3 * m + 15`. See `kappa_badSet`.
  The quotient is `3`. The composition has the form of part (b) with `m₁ = 2`, `m₂ = m` and
  `m₃ = 2`.
* `goodSet m` has the composition `(4, 3^m, 4, 4, 4)` for `n = 3 * m + 15`. See `kappa_goodSet`.

The main theorem is `peakCount_badSet_lt`: the set `goodSet m` has more permutations than the set
`badSet m`. Thus the set `badSet m` does not maximize, and part (b) is false. The theorem
`peakCount_ratio` gives the ratio of the two numbers. The ratio is `89559 / 89180` for each `m`.

This file does not refute part (a). This file does not say that `goodSet m` maximizes.
-/

@[expose] public section

namespace PeakSets

'''
out = HEAD + core + '\n' + sets + '\nend PeakSets\n\nnamespace PeakSets\n\n'
out += '\n'.join(statement(n) for n in NAMES)
out += '\nend PeakSets\n\nend\n'
(here / 'ChallengeFamily.lean').write_text(out)
print('ChallengeFamily.lean:', len(out.splitlines()), 'lines,', len(out.encode()), 'bytes')

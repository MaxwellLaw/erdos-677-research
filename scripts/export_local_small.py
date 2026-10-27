#!/usr/bin/env python3
"""Export/replay small-prime local square-exclusion witnesses.

This untrusted exporter chooses bitmasks. Lean proves coverage of every square
and exclusion of every eligible x using ordinary kernel-replayed decide, with
only O(M) finite cases for each modulus, never an M-by-M point enumeration.
Author: MaxwellLaw.
"""
from pathlib import Path
import argparse
import hashlib
import json

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / 'cas/saturation/small_height_certificate.json'
SOURCE_SHA = '61dbc9566c9dee8a3e3cbfcbf5b34ca0c746e2a0dea4fba838d74a19730c5075'
TARGET = ROOT / 'LcmSix/LocalSmall.lean'
HEADER = '''/-
Copyright (c) 2026 MaxwellLaw. Released under the Apache 2.0 license.
-/
import Mathlib.Data.ZMod.Basic

/-!
# Kernel certificates for the eleven small-prime local exclusions

The square masks are untrusted witnesses exported by
`scripts/export_local_small.py`. Every square residue is covered, and every
covered cubic residue excludes simultaneous vanishing of Funit and Gunit.
Both finite checks use ordinary `decide`; the generic bridge removes the
mask and gives a theorem for all actual x,y in each residue ring. No field
cancellation is used for these composite prime-power moduli.
-/

namespace LcmSix.LocalSmall

/-- The affine integral cubic, interpreted in any commutative ring. -/
def f {R : Type*} [CommRing R] (a b c x : R) : R := x^3+a*x^2+b*x+c

/-- Quartic duplication numerator in the unit-denominator chart. -/
def Funit {R : Type*} [CommRing R] (a b c x : R) : R :=
  x^4-2*b*x^2-8*c*x+(b^2-4*a*c)

/-- Quartic duplication denominator in the unit-denominator chart. -/
def Gunit {R : Type*} [CommRing R] (a b c x : R) : R := 4*f a b c x

/-- A bitmask need only cover all squares; no converse is required. -/
def squareTable {M : ℕ} (mask : ℕ) (x : ZMod M) : Bool := mask.testBit x.val

/-- Two linear-size finite checks imply the full two-variable exclusion. -/
theorem exclude_of_square_table {M : ℕ} (a b c : ZMod M) (mask : ℕ)
    (cover : ∀ y : ZMod M, squareTable mask (y^2)=true)
    (exclude : ∀ x : ZMod M, squareTable mask (f a b c x)=true →
      ¬(Funit a b c x=0 ∧ Gunit a b c x=0))
    (x y : ZMod M) (hcurve : y^2=f a b c x) :
    ¬(Funit a b c x=0 ∧ Gunit a b c x=0) := by
  apply exclude x
  rw [← hcurve]
  exact cover y

set_option maxRecDepth 100000
set_option maxHeartbeats 0

'''


def generate():
    data = SOURCE.read_bytes()
    if hashlib.sha256(data).hexdigest() != SOURCE_SHA:
        raise SystemExit('pinned small-height source SHA mismatch')
    curves = json.loads(data)['curves']
    rows = []
    for curve in curves:
        pair = tuple(curve['pair'])
        abc = tuple(curve['a2_a4_a6'])
        for loc in curve['local_point_constraints']:
            if loc['prime'] <= 5:
                M = loc['prime'] ** (loc['gcd_exponent_bound'] + 1)
                rows.append((pair, abc, M))
    assert [(p, m) for p, _, m in rows] == [
        ((1,2),32),((1,2),27),((1,5),128),((1,5),27),((1,5),125),
        ((1,10),32),((1,10),2187),((1,10),125),
        ((2,5),32),((2,5),243),((2,5),125)]
    masks = {m: sum(1 << x for x in {y*y % m for y in range(m)})
             for _, _, m in rows}
    out = [HEADER]
    names = ['LcmSix.LocalSmall.exclude_of_square_table']
    for m, mask in sorted(masks.items()):
        out.append(f'def squareMask{m} : ℕ := {mask}\n\n')
        out.append(f'''/-- Kernel-checked forward coverage of all square residues modulo {m}. -/
theorem squares_mod{m} : ∀ y : ZMod {m}, squareTable squareMask{m} (y^2)=true := by
  decide

''')
        names.append(f'LcmSix.LocalSmall.squares_mod{m}')
    for pair, (a,b,c), m in rows:
        branch=f'Branch{pair[0]}_{pair[1]}'
        mask=masks[m]
        for x in range(m):
            fv=(x**3+a*x*x+b*x+c)%m
            F=(x**4-2*b*x*x-8*c*x+b*b-4*a*c)%m
            G=(4*fv)%m
            assert not ((mask >> fv)&1 and F == 0 and G == 0)
        args=f'({a}) ({b}) ({c})'
        out.append(f'''namespace {branch}

/-- Kernel-checked exclusion for each covered cubic residue modulo {m}. -/
theorem table_mod{m} : ∀ x : ZMod {m},
    squareTable squareMask{m} (f {args} x)=true →
      ¬(Funit {args} x=0 ∧ Gunit {args} x=0) := by
  decide

/-- Unconditional local-square exclusion on the entire residue ring. -/
theorem mod{m} (x y : ZMod {m}) (hcurve : y^2=f {args} x) :
    ¬(Funit {args} x=0 ∧ Gunit {args} x=0) :=
  exclude_of_square_table {args} squareMask{m} squares_mod{m} table_mod{m} x y hcurve

end {branch}

''')
        names.extend([f'LcmSix.LocalSmall.{branch}.table_mod{m}',
                      f'LcmSix.LocalSmall.{branch}.mod{m}'])
    out.append('end LcmSix.LocalSmall\n')
    return ''.join(out), names


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true',help='write generated Lean source')
    parser.add_argument('--names',action='store_true',help='print audited theorem names as JSON')
    args=parser.parse_args()
    text,names=generate()
    if args.write:
        TARGET.write_text(text)
    elif TARGET.read_text()!=text:
        raise SystemExit('generated LocalSmall.lean differs from checked-in source')
    if args.names:
        print(json.dumps(names,indent=2))
    else:
        print('PASS: six square-coverage masks and eleven complete one-variable exclusions match Lean source.')

if __name__=='__main__':
    main()

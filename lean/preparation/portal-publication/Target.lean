import Mathlib.Data.List.Basic

/-- Every contiguous factor has at most as many ones as its equal-length prefix. -/
def PrefixNormalExtension.PrefixNormal (w : List Bool) : Prop :=
  ∀ start len : Nat, start + len ≤ w.length →
    ((w.drop start).take len).count true ≤ (w.take len).count true

/-- The zero-based position of the one of rank `k`, with ranks starting at zero.
    It returns the word length when the rank is out of range. -/
def PrefixNormalExtension.onePosition : List Bool → Nat → Nat
  | [], _ => 0
  | false :: w, k => PrefixNormalExtension.onePosition w k + 1
  | true :: _, 0 => 0
  | true :: w, k + 1 => PrefixNormalExtension.onePosition w k + 1

/-- Superadditivity of the valid one positions. -/
def PrefixNormalExtension.SuperadditivePositions (w : List Bool) : Prop :=
  ∀ i j : Nat, i + j < w.count true →
    PrefixNormalExtension.onePosition w i + PrefixNormalExtension.onePosition w j ≤
      PrefixNormalExtension.onePosition w (i + j)

open PrefixNormalExtension in
/-- Maximum sum of complementary positive-rank one positions, or zero
    if the word has fewer than two ones. -/
def PrefixNormalExtension.extensionBound (w : List Bool) : Nat :=
  let m := w.count true
  (List.range (m - 1)).foldr
    (fun k bound => max (onePosition w (k + 1) + onePosition w (m - (k + 1))) bound)
    0

open PrefixNormalExtension in
/-- A prefix-normal word whose extension by one fails prefix normality. -/
def PrefixNormalExtension.ExtensionCritical (w : List Bool) : Prop :=
  PrefixNormal w ∧ ¬ PrefixNormal (w ++ [true])

open PrefixNormalExtension in
/-- The structural characterization of extension-critical prefix-normal words. -/
def wishpool_target_prop : Prop :=
  ∀ (w : List Bool) (t : Nat),
    ExtensionCritical (w ++ List.replicate t false) ↔
      SuperadditivePositions w ∧
        ((w.count true = 0 ∧ 0 < w.length + t) ∨ w.length + t < extensionBound w)

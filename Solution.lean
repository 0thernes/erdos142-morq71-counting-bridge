/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

PALOMAR SOLUTION FILE (`Solution.lean`) — MORQ71CountingBridge.
Discharges all 5 headline targets from `Challenge.lean` with byte-exact signatures,
zero `sorry`, zero `admit`, zero `native_decide`, zero `bv_decide`, and standard axioms only.
-/
module

public import MORQ71CountingBridge

@[expose] public section

namespace MORQ71.Palomar

def bitMem (i m : Nat) : Bool :=
  m.testBit i

def maskToList (N m : Nat) : List Nat :=
  (List.range N).filter (fun i => bitMem i m)

def popcount (N m : Nat) : Nat :=
  (maskToList N m).length

def hasAPAt (k a d m : Nat) : Bool :=
  (List.range k).all (fun j => bitMem (a + j * d) m)

def maskFree (k N m : Nat) : Bool :=
  (List.range N).all fun a =>
    (List.range N).all fun d =>
      if d == 0 then true
      else if a + (k - 1) * d < N then !(hasAPAt k a d m)
      else true

def freeMasks (k N : Nat) : List Nat :=
  (List.range (2 ^ N)).filter (fun m => maskFree k N m)

def countKAPFree (k N : Nat) : Nat :=
  (freeMasks k N).length

def rothNum (k N : Nat) : Nat :=
  (freeMasks k N).foldl (fun acc m => max acc (popcount N m)) 0

def isSubmask (N s m : Nat) : Bool :=
  (List.range N).all (fun i => !(bitMem i s) || bitMem i m)

def dyadicDefect (f : Nat → Nat) (j : Nat) : Nat :=
  2 * f (2 ^ j) - f (2 ^ (j + 1))

def weightedDefectSum (f : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => 0
  | s + 1 => 2 * weightedDefectSum f a s + dyadicDefect f (a + s)

def isBadScale (f : Nat → Nat) (u v j : Nat) : Bool :=
  decide (v * f (2 ^ (j + 1)) ≤ (2 * v - u) * f (2 ^ j))

def badScaleCount (f : Nat → Nat) (u v a : Nat) : Nat → Nat
  | 0 => 0
  | s + 1 => badScaleCount f u v a s + if isBadScale f u v (a + s) then 1 else 0

theorem target_hereditary_lower (k N : Nat) (hk : 2 ≤ k) :
    2 ^ rothNum k N ≤ countKAPFree k N :=
  MORQ71.hereditary_counting_lower k N hk

private theorem weightedDefectSum_eq (f : Nat → Nat) (a s : Nat) :
    weightedDefectSum f a s = MORQ71.weightedDefectSum f a s := by
  induction s with
  | zero => rfl
  | succ s ih => simp only [weightedDefectSum, MORQ71.weightedDefectSum, ih]; rfl

private theorem badScaleCount_eq (f : Nat → Nat) (u v a s : Nat) :
    badScaleCount f u v a s = MORQ71.badScaleCount f u v a s := by
  induction s with
  | zero => rfl
  | succ s ih => simp only [badScaleCount, MORQ71.badScaleCount, ih]; rfl

theorem target_dyadic_telescope (k a s : Nat) (hk : 2 ≤ k) :
    rothNum k (2 ^ (a + s)) + weightedDefectSum (rothNum k) a s =
      2 ^ s * rothNum k (2 ^ a) := by
  rw [weightedDefectSum_eq]
  exact MORQ71.rothNum_dyadic_defect_telescope k a s hk

theorem target_bad_scale_barrier (f : Nat → Nat) (u v a s : Nat)
    (hsub : ∀ j : Nat, f (2 ^ (j + 1)) ≤ 2 * f (2 ^ j)) :
    (2 * v) ^ badScaleCount f u v a s * f (2 ^ (a + s)) ≤
      (2 * v - u) ^ badScaleCount f u v a s * 2 ^ s * f (2 ^ a) := by
  rw [badScaleCount_eq]
  exact MORQ71.bad_scales_product_bound f u v hsub a s

theorem target_scale_stability_kills_defect (f : Nat → Nat) (u v a s : Nat)
    (huv : u ≤ 2 * v)
    (hgood : ∀ j : Nat, a ≤ j → j < a + s → (2 * v - u) * f (2 ^ j) ≤ v * f (2 ^ (j + 1))) :
    (2 * v - u) ^ s * (2 ^ s * f (2 ^ a) - f (2 ^ (a + s))) ≤
      ((2 * v) ^ s - (2 * v - u) ^ s) * f (2 ^ (a + s)) :=
  MORQ71.scale_stability_kills_defect f u v a s huv hgood

theorem target_container_coupling (k q m E : Nat) (C : List Nat) (hk : 2 ≤ k)
    (hR : ∀ c ∈ C, popcount (q * m) c ≤ q * rothNum k m + E)
    (hcov : ∀ s ∈ freeMasks k (q * m), ∃ c ∈ C, isSubmask (q * m) s c = true) :
    countKAPFree k (q * m) ≤
      C.length * 2 ^ (rothNum k (q * m) + (q * rothNum k m - rothNum k (q * m)) + E) :=
  MORQ71.coarse_scale_container_coupling k q m E C hk hR hcov

end MORQ71.Palomar

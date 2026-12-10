import Mathlib

abbrev Hardin229537Column (q k : ℕ) := Fin k → Fin q

-- Each row-index pair describes a bond from the earlier column to the next.
def hardin229537Between : Finset (Fin 4 × Fin 4) :=
  Finset.univ.filter fun e => e.1.val ≤ e.2.val + 1 ∧ e.2.val ≤ e.1.val + 1

def hardin229537BondDefects {q k : ℕ} (E : Finset (Fin k × Fin k))
    (r t : Hardin229537Column q k) : ℕ :=
  (E.filter fun e => r e.1 = t e.2).card

def hardin229537TailDefects {q k : ℕ} (H V : Finset (Fin k × Fin k)) :
    Hardin229537Column q k → List (Hardin229537Column q k) → ℕ
  | _, [] => 0
  | r, t :: ts =>
      hardin229537BondDefects V r t + hardin229537BondDefects H t t +
        hardin229537TailDefects H V t ts

def hardin229537Defects {q k : ℕ} (H V : Finset (Fin k × Fin k)) :
    List (Hardin229537Column q k) → ℕ
  | [] => 0
  | r :: rs => hardin229537BondDefects H r r + hardin229537TailDefects H V r rs

-- Every smaller colour must already have appeared.
def hardin229537Canonical {C : Type*} [LT C] {k : ℕ} (A : C → Fin k) : Prop :=
  ∀ i b, b < A i → ∃ j, j < i ∧ A j = b

-- Columns are swept left to right. The colour order uses the original row-major ranks.
def hardin229537Count (n : ℕ) : ℕ :=
  letI : DecidablePred (fun A : Fin 4 × Fin n → Fin 3 =>
    @hardin229537Canonical (Fin 4 × Fin n)
      (LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective).toLT 3 A) :=
    fun _ => by unfold hardin229537Canonical; infer_instance
  (Finset.univ.filter fun A : Fin 4 × Fin n → Fin 3 =>
    hardin229537Defects ∅ hardin229537Between (List.ofFn fun j i => A (i, j)) = 1 ∧
    (@hardin229537Canonical (Fin 4 × Fin n)
      (LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective).toLT 3 A)).card

def wishpool_target_prop : Prop :=
  ∀ t : ℕ,
    (hardin229537Count (t + 15) : ℤ) =
      6 * hardin229537Count (t + 14) + 23 * hardin229537Count (t + 13) -
      102 * hardin229537Count (t + 12) - 288 * hardin229537Count (t + 11) +
      250 * hardin229537Count (t + 10) + 787 * hardin229537Count (t + 9) -
      238 * hardin229537Count (t + 8) - 741 * hardin229537Count (t + 7) +
      124 * hardin229537Count (t + 6) + 196 * hardin229537Count (t + 5) -
      16 * hardin229537Count (t + 4) - 16 * hardin229537Count (t + 3)

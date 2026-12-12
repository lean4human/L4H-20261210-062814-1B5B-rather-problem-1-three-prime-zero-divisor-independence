import Mathlib

open scoped Classical

/-- The nonzero zero divisors of a commutative ring. -/
abbrev RatherProblemOneTarget.Vertex (R : Type*) [CommRing R] :=
  {x : R // x ≠ 0 ∧ ∃ y : R, y ≠ 0 ∧ x * y = 0}

/-- Two distinct residues are adjacent exactly when their product is zero. -/
def RatherProblemOneTarget.graph (R : Type*) [CommRing R] :
    SimpleGraph (RatherProblemOneTarget.Vertex R) where
  Adj u v := u ≠ v ∧ u.1 * v.1 = 0
  symm := ⟨by
    rintro u v ⟨hne, hmul⟩
    exact ⟨hne.symm, by simpa [mul_comm] using hmul⟩⟩
  loopless := ⟨by intro u h; exact h.1 rfl⟩

/-- The coefficient at index k counts independent subsets of size k. -/
noncomputable def RatherProblemOneTarget.coefficient {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) : ℤ :=
  (((Finset.univ : Finset V).powerset.filter
    (fun (S : Finset V) => G.IsIndepSet (S : Set V) ∧ S.card = k)).card : ℤ)

/-- The independence polynomial is log-concave and weakly unimodal. -/
def wishpool_target_prop : Prop :=
  ∀ (p q r : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r),
    p < q → q < r →
      letI : NeZero (p * q * r) :=
        ⟨Nat.mul_ne_zero (Nat.mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero⟩
      let G := RatherProblemOneTarget.graph (ZMod (p * q * r))
      let a := RatherProblemOneTarget.coefficient G
      let d := G.indepNum
      (∀ k : ℕ, 1 ≤ k → k < d → a (k - 1) * a (k + 1) ≤ (a k)^2) ∧
      (∃ m : ℕ, m ≤ d ∧ MonotoneOn a (Set.Iic m) ∧ AntitoneOn a (Set.Icc m d))

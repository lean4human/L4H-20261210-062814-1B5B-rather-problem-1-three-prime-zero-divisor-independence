-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.Combinatorics.Graph.ZeroDivisor.RatherProblemOne

open scoped Classical
open D5.S3.Combinatorics.Graph.ZeroDivisor
open D5.S3.StatisticalMechanics.HardCore.IndependentPartitionDeletion

private theorem ratherProblemOne_coefficient_eq (n : ℕ) [NeZero n] (k : ℕ) :
    RatherProblemOneTarget.coefficient (Support.graph (ZMod n)) k =
      (independencePolynomial (Support.graph (ZMod n)) Finset.univ).coeff k := by
  let V : Finset (Support.Vertex (ZMod n)) := Finset.univ
  let G := Support.graph (ZMod n)
  calc
    RatherProblemOneTarget.coefficient G k =
        (((configurations G V).filter fun S => S.card = k).card : ℤ) := by
      unfold RatherProblemOneTarget.coefficient
      refine congrArg
        (fun sets : Finset (Finset (Support.Vertex (ZMod n))) => (sets.card : ℤ)) ?_
      ext S
      simp only [V, configurations, Finset.mem_filter, Finset.mem_powerset,
        Finset.subset_univ, true_and]
    _ = (independencePolynomial G V).coeff k := by
      -- Expose the decision instances inferred in the upstream theorem.
      let coefficientMatches (eqDec : DecidableEq (Support.Vertex (ZMod n)))
          (adjDec : DecidableRel G.Adj) : Prop :=
        (((@configurations _ eqDec G adjDec V).filter fun S => S.card = k).card : ℤ) =
          (@independencePolynomial _ eqDec G adjDec V).coeff k
      let targetEq : DecidableEq (Support.Vertex (ZMod n)) := inferInstance
      let targetAdj : DecidableRel G.Adj := inferInstance
      change coefficientMatches targetEq targetAdj
      have h : ∃ eqDec adjDec, coefficientMatches eqDec adjDec :=
        ⟨_, _, (Support.coefficient_card (R := ZMod n) V k).symm⟩
      obtain ⟨eqDec, adjDec, hCount⟩ := h
      have hEq : eqDec = targetEq := Subsingleton.elim _ _
      have hAdj : adjDec = targetAdj := Subsingleton.elim _ _
      rw [hEq, hAdj] at hCount
      exact hCount

theorem wishpool_solution : wishpool_target_prop := by
  intro p q r hp hq hr hpq hqr
  letI : NeZero (p * q * r) :=
    ⟨Nat.mul_ne_zero (Nat.mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero⟩
  let G := Support.graph (ZMod (p * q * r))
  let a := RatherProblemOneTarget.coefficient G
  change (∀ k : ℕ, 1 ≤ k → k < G.indepNum → a (k - 1) * a (k + 1) ≤ (a k)^2) ∧
    (∃ m : ℕ, m ≤ G.indepNum ∧ MonotoneOn a (Set.Iic m) ∧
      AntitoneOn a (Set.Icc m G.indepNum))
  have hCoefficients : a = fun k => (independencePolynomial G Finset.univ).coeff k := by
    funext k
    exact ratherProblemOne_coefficient_eq (p * q * r) k
  rw [hCoefficients]
  obtain ⟨_, hDegree, _, _, _, hLog, m, hm, hUp, hDown⟩ :=
    RatherProblemOne.rather_problem_one p q r hp hq hr hpq hqr
  refine ⟨fun k hk _ => hLog k hk, ⟨m, ?_, hUp, ?_⟩⟩
  · rw [hDegree]
    exact hm
  · intro i hi j hj hij
    exact hDown hi.1 hj.1 hij

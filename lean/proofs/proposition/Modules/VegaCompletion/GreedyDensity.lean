import Mathlib

open scoped BigOperators

private theorem edge_card_delete {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.deleteIncidenceSet v).edgeSet.ncard + G.degree v = G.edgeSet.ncard := by
  have leEdges : G.degree v ≤ G.edgeFinset.card := by
    rw [← G.card_incidenceFinset_eq_degree]
    exact Finset.card_le_card (G.incidenceFinset_subset v)
  simp only [← G.coe_edgeFinset, ← (G.deleteIncidenceSet v).coe_edgeFinset,
    Set.ncard_coe_finset, G.card_edgeFinset_deleteIncidenceSet, Nat.sub_add_cancel leEdges]

theorem exists_density_nonincreasing_delete {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V)
    (support : G.support ⊆ (↑s : Set V)) (hs : 3 ≤ s.card) :
    ∃ v ∈ s, ((G.deleteIncidenceSet v).edgeSet.ncard : ℚ) /
      ((s.card - 1 : ℚ) * (s.card - 2 : ℚ)) ≤
        (G.edgeSet.ncard : ℚ) / ((s.card : ℚ) * (s.card - 1 : ℚ)) := by
  classical
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image s (fun w => G.degree w) (Finset.card_pos.mp (by omega))
  have hsum : ∑ w ∈ s, G.degree w = 2 * G.edgeFinset.card := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    apply Finset.sum_subset (Finset.subset_univ s)
    intro w _ hw
    exact (G.degree_eq_zero_iff_notMem_support w).2 (fun h => hw (support h))
  have havg : 2 * G.edgeFinset.card ≤ s.card * G.degree v := by
    rw [← hsum]
    calc
      _ ≤ ∑ _w ∈ s, G.degree v := Finset.sum_le_sum hmax
      _ = _ := by simp
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset] at *
  have haverage : 2 * (G.edgeFinset.card : ℚ) ≤ (s.card : ℚ) * (G.degree v : ℚ) := by
    exact_mod_cast havg
  have hedge := congrArg (fun n : ℕ => (n : ℚ)) (edge_card_delete G v)
  push_cast at hedge
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset] at hedge
  have hpos : (2 : ℚ) < s.card := by exact_mod_cast (by omega : 2 < s.card)
  have hstep : ((G.deleteIncidenceSet v).edgeSet.ncard : ℚ) * s.card ≤
      (G.edgeFinset.card : ℚ) * (s.card - 2) := by
    nlinarith only [haverage, congrArg (fun t : ℚ => t * s.card) hedge]
  refine ⟨v, hv, ?_⟩
  have one : 0 < (s.card : ℚ) - 1 := by linarith
  have two : 0 < (s.card : ℚ) - 2 := by linarith
  have card : 0 < (s.card : ℚ) := by linarith
  apply (div_le_div_iff₀ (mul_pos one two) (mul_pos card one)).2
  have goal := mul_le_mul_of_nonneg_right hstep (by linarith : 0 ≤ (s.card : ℚ) - 1)
  convert goal using 1 <;> ring

private theorem edge_card_induce_of_support {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (s : Finset V) (support : G.support ⊆ (↑s : Set V)) :
    (G.induce (↑s : Set V)).edgeSet.ncard = G.edgeSet.ncard := by
  classical
  have count := G.card_edgeFinset_induce_of_support_subset support
  simpa only [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset] using count

theorem exists_induced_edge_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (s : Finset V) (support : G.support ⊆ (↑s : Set V))
    {m : ℕ} (mTwo : 2 ≤ m) (hm : m ≤ s.card) :
    ∃ t ⊆ s, t.card = m ∧
      ((G.induce (↑t : Set V)).edgeSet.ncard : ℚ) /
          ((m : ℚ) * (m - 1 : ℚ)) ≤
        (G.edgeSet.ncard : ℚ) / ((s.card : ℚ) * (s.card - 1 : ℚ)) := by
  classical
  have reduce (k : ℕ) : ∀ (s : Finset V) (G : SimpleGraph V), s.card = k →
      G.support ⊆ (↑s : Set V) → m ≤ k →
      ∃ t ⊆ s, t.card = m ∧ ((G.induce (↑t : Set V)).edgeSet.ncard : ℚ) /
        ((m : ℚ) * (m - 1 : ℚ)) ≤
          (G.edgeSet.ncard : ℚ) / ((k : ℚ) * (k - 1 : ℚ)) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro s G hk support hm
      by_cases heq : s.card = m
      · refine ⟨s, Finset.Subset.rfl, heq, ?_⟩
        have count := edge_card_induce_of_support G s support
        rw [count, ← hk, heq]
      · obtain ⟨v, hv, hbound⟩ := exists_density_nonincreasing_delete G s support (by omega)
        let remaining := s.erase v
        have hsize : remaining.card + 1 = s.card := Finset.card_erase_add_one hv
        have support' : (G.deleteIncidenceSet v).support ⊆ (↑remaining : Set V) := by
          intro u hu
          have hu' := G.support_deleteIncidenceSet_subset v hu
          exact Finset.mem_erase.mpr ⟨hu'.2, support hu'.1⟩
        obtain ⟨t, ht, hcard, hsub⟩ := ih remaining.card (by omega) remaining
          (G.deleteIncidenceSet v) rfl support' (by omega)
        have hnot : v ∉ (↑t : Set V) := by
          intro ht'
          exact Finset.notMem_erase v s (ht ht')
        rw [G.induce_deleteIncidenceSet_of_notMem hnot] at hsub
        refine ⟨t, ht.trans (Finset.erase_subset _ _), hcard, hsub.trans ?_⟩
        have hsizeQ : (remaining.card : ℚ) + 1 = s.card := by exact_mod_cast hsize
        have hsize' : (remaining.card : ℚ) = s.card - 1 := by linarith
        rw [← hk, hsize', show (s.card : ℚ) - 1 - 1 = (s.card : ℚ) - 2 by ring]
        exact hbound
  exact reduce s.card s G rfl support hm

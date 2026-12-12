import VegaCompletion.GreedyDensity

open scoped Sym2

theorem card_edges_spanning_induce {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (s : Finset V) :
    ((G.induce (↑s : Set V)).spanningCoe).edgeSet.ncard =
      (G.induce (↑s : Set V)).edgeSet.ncard := by
  classical
  simp only [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, SimpleGraph.card_edgeFinset_map]

theorem card_edges_induce_union_of_no_new_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (s t : Finset V)
    (noNew : ∀ u v, u ∈ s ∪ t → v ∈ s ∪ t → G.Adj u v → u ∈ t ∧ v ∈ t) :
    (G.induce (↑(s ∪ t) : Set V)).edgeSet.ncard = (G.induce (↑t : Set V)).edgeSet.ncard := by
  have eqSpanning : (G.induce (↑(s ∪ t) : Set V)).spanningCoe =
      (G.induce (↑t : Set V)).spanningCoe := by
    ext u v
    rw [SimpleGraph.map_adj, SimpleGraph.map_adj]
    change (∃ a : (↑(s ∪ t) : Set V), ∃ b : (↑(s ∪ t) : Set V),
      G.Adj a b ∧ a.val = u ∧ b.val = v) ↔
      (∃ a : (↑t : Set V), ∃ b : (↑t : Set V), G.Adj a b ∧ a.val = u ∧ b.val = v)
    constructor
    · rintro ⟨a, b, hab, rfl, rfl⟩
      have hs := noNew a b a.property b.property hab
      exact ⟨⟨a, hs.1⟩, ⟨b, hs.2⟩, hab, rfl, rfl⟩
    · rintro ⟨a, b, hab, rfl, rfl⟩
      exact ⟨⟨a, Finset.mem_union_right _ a.property⟩,
        ⟨b, Finset.mem_union_right _ b.property⟩, hab, rfl, rfl⟩
  rw [← card_edges_spanning_induce G, eqSpanning, card_edges_spanning_induce]

theorem induced_edge_count_le_two_bipartite_products {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (s a b c d : Finset V)
    (cover : ∀ u v, u ∈ s → v ∈ s → G.Adj u v →
      (u ∈ a ∧ v ∈ b) ∨ (v ∈ a ∧ u ∈ b) ∨ (u ∈ c ∧ v ∈ d) ∨ (v ∈ c ∧ u ∈ d)) :
    (G.induce (↑s : Set V)).edgeSet.ncard ≤ a.card * b.card + c.card * d.card := by
  classical
  let lift := (G.induce (↑s : Set V)).spanningCoe
  let first := (a ×ˢ b).image (fun (u, v) => s(u, v))
  let second := (c ×ˢ d).image (fun (u, v) => s(u, v))
  have member_image (x y : V) (l r : Finset V) (hx : x ∈ l) (hy : y ∈ r) :
      s(x, y) ∈ (l ×ˢ r).image (fun (u, v) => s(u, v)) := by
    exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩
  have subset : lift.edgeFinset ⊆ first ∪ second := by
    intro e
    induction e using Sym2.inductionOn with
    | _ u v =>
      intro he
      have adj := lift.mem_edgeFinset.mp he
      change lift.Adj u v at adj
      rw [SimpleGraph.map_adj] at adj
      obtain ⟨x, y, hxy, rfl, rfl⟩ := adj
      change G.Adj x.val y.val at hxy
      rcases cover x y x.property y.property hxy with h | h | h | h
      · exact Finset.mem_union_left _ (member_image x y a b h.1 h.2)
      · rw [Sym2.eq_swap]
        exact Finset.mem_union_left _ (member_image y x a b h.1 h.2)
      · exact Finset.mem_union_right _ (member_image x y c d h.1 h.2)
      · rw [Sym2.eq_swap]
        exact Finset.mem_union_right _ (member_image y x c d h.1 h.2)
  rw [← card_edges_spanning_induce G, ← lift.coe_edgeFinset, Set.ncard_coe_finset]
  apply (Finset.card_le_card subset).trans
  apply (Finset.card_union_le first second).trans
  exact Nat.add_le_add
    (Finset.card_image_le.trans_eq (Finset.card_product a b))
    (Finset.card_image_le.trans_eq (Finset.card_product c d))

theorem exists_induced_with_scaled_edge_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (s : Finset V) {m : ℕ} (hm : m ≤ s.card) :
    ∃ t ⊆ s, t.card = m ∧
      ((G.induce (↑t : Set V)).edgeSet.ncard : ℚ) * (s.card : ℚ)^2 ≤
        ((G.induce (↑s : Set V)).edgeSet.ncard : ℚ) * (m : ℚ)^2 := by
  classical
  by_cases mTwo : 2 ≤ m
  · let lift := (G.induce (↑s : Set V)).spanningCoe
    have support : lift.support ⊆ (↑s : Set V) := by
      rw [SimpleGraph.support_spanningCoe]
      rintro _ ⟨u, _, rfl⟩
      exact u.property
    obtain ⟨t, ht, hcard, h⟩ := exists_induced_edge_bound lift s support mTwo hm
    have induceEq : lift.induce (↑t : Set V) = G.induce (↑t : Set V) := by
      ext u v
      change lift.Adj u.val v.val ↔ G.Adj u.val v.val
      rw [SimpleGraph.map_adj]
      constructor
      · rintro ⟨x, y, hxy, hx, hy⟩
        change G.Adj x.val y.val at hxy
        rw [← hx, ← hy]
        exact hxy
      · intro huv
        exact ⟨⟨u, ht u.property⟩, ⟨v, ht v.property⟩, huv, rfl, rfl⟩
    rw [induceEq, card_edges_spanning_induce] at h
    refine ⟨t, ht, hcard, ?_⟩
    let e : ℚ := (G.induce (↑t : Set V)).edgeSet.ncard
    let E : ℚ := (G.induce (↑s : Set V)).edgeSet.ncard
    let c : ℚ := s.card
    let r : ℚ := m
    change e / (r * (r - 1)) ≤ E / (c * (c - 1)) at h
    change e * c^2 ≤ E * r^2
    have htwo : 1 < r := by
      dsimp [r]
      exact_mod_cast (by omega : 1 < m)
    have horder : r ≤ c := by
      dsimp [r, c]
      exact_mod_cast hm
    have eNonneg : 0 ≤ E := by dsimp [E]; positivity
    have rpos : 0 < r := by linarith
    have cpos : 0 < c := by linarith
    have rsub : 0 < r - 1 := by linarith
    have csub : 0 < c - 1 := by linarith
    have hprod := (div_le_div_iff₀ (mul_pos rpos rsub) (mul_pos cpos csub)).mp h
    have hratio : r * (r - 1) * c^2 ≤ r^2 * (c * (c - 1)) := by
      have hdelta := mul_nonneg (mul_nonneg rpos.le cpos.le) (sub_nonneg.mpr horder)
      nlinarith only [hdelta]
    apply le_of_mul_le_mul_right _ (mul_pos cpos csub)
    calc
      e * c^2 * (c * (c - 1)) = (e * (c * (c - 1))) * c^2 := by ring
      _ ≤ (E * (r * (r - 1))) * c^2 := mul_le_mul_of_nonneg_right hprod (sq_nonneg c)
      _ ≤ E * r^2 * (c * (c - 1)) := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hratio eNonneg
  · obtain ⟨t, ht, hcard⟩ := Finset.exists_subset_card_eq hm
    refine ⟨t, ht, hcard, ?_⟩
    have h := (G.induce (↑t : Set V)).card_edgeFinset_le_card_choose_two
    change _ ≤ (Fintype.card (↑t : Set V)).choose 2 at h
    have hF : Fintype.card (↑t : Set V) = t.card := Fintype.card_coe t
    rw [hF, hcard, Nat.choose_eq_zero_of_lt (by omega)] at h
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, Nat.eq_zero_of_le_zero h]
    norm_num
    positivity

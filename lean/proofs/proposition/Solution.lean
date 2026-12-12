import Target
import VegaCompletion.EdgeBounds
import VegaCompletion.Numeric


/-
Availability lemmas adapted from chronoai-kai's Vega border completion proof (CC BY 4.0).
https://github.com/lean4human/L4H-20261212-210252-2F66-VegaBorderCompletionAvailability/blob/89f139e8ad9d9244c15c1ca0704eac0a20722170/lean/proofs/proposition/Solution.lean
https://creativecommons.org/licenses/by/4.0/
-/

inductive VegaPart where
  | border : VegaColor → VegaPart
  | cycleX : VegaColor → VegaPart
  | cycleY : VegaColor → VegaPart
  | apexX | apexY
  deriving DecidableEq

def vegaPart {i : ℕ} : VegaVertex i → VegaPart
  | .red _ => .border .red
  | .blue _ => .border .blue
  | .green _ => .border .green
  | .cycleX c => .cycleX c
  | .cycleY c => .cycleY c
  | .apexX => .apexX
  | .apexY => .apexY

noncomputable def partSize {n i : ℕ} (f : Fin n → VegaVertex i) (p : VegaPart) : ℕ :=
  {u | vegaPart (f u) = p}.ncard

theorem part_count {n i : ℕ} (f : Fin n → VegaVertex i)
    (parts : List VegaPart) (distinct : parts.Nodup) :
    {u | vegaPart (f u) ∈ parts}.ncard = (parts.map (partSize f)).sum := by
  induction parts with
  | nil => simp
  | cons part rest ih =>
    obtain ⟨fresh, distinctTail⟩ := List.nodup_cons.mp distinct
    have split : {u | vegaPart (f u) ∈ part :: rest} =
        {u | vegaPart (f u) = part} ∪ {u | vegaPart (f u) ∈ rest} := by
      ext u
      simp
    have disjoint : Disjoint {u | vegaPart (f u) = part} {u | vegaPart (f u) ∈ rest} := by
      refine Set.disjoint_left.mpr ?_
      intro u hu htail
      exact fresh ((show vegaPart (f u) = part from hu) ▸ htail)
    rw [split, Set.ncard_union_eq disjoint, ih distinctTail]
    rfl

theorem part_border {n i : ℕ} (f : Fin n → VegaVertex i) (c : VegaColor) :
    partSize f (.border c) = VegaBorderSize f c := by
  unfold partSize VegaBorderSize
  congr 1
  ext u
  simp only [Set.mem_ofPred_eq]
  cases f u <;> simp [vegaPart, VegaBorderColor]

theorem part_cycleX {n i : ℕ} (f : Fin n → VegaVertex i) (c : VegaColor) :
    partSize f (.cycleX c) = VegaClassSize f (.cycleX c) := by
  unfold partSize VegaClassSize
  congr 1
  ext u
  simp only [Set.mem_ofPred_eq]
  cases f u <;> simp [vegaPart]

theorem part_cycleY {n i : ℕ} (f : Fin n → VegaVertex i) (c : VegaColor) :
    partSize f (.cycleY c) = VegaClassSize f (.cycleY c) := by
  unfold partSize VegaClassSize
  congr 1
  ext u
  simp only [Set.mem_ofPred_eq]
  cases f u <;> simp [vegaPart]

theorem part_apexX {n i : ℕ} (f : Fin n → VegaVertex i) :
    partSize f .apexX = VegaClassSize f .apexX := by
  unfold partSize VegaClassSize
  congr 1
  ext u
  simp only [Set.mem_ofPred_eq]
  cases f u <;> simp [vegaPart]

theorem part_apexY {n i : ℕ} (f : Fin n → VegaVertex i) :
    partSize f .apexY = VegaClassSize f .apexY := by
  unfold partSize VegaClassSize
  congr 1
  ext u
  simp only [Set.mem_ofPred_eq]
  cases f u <;> simp [vegaPart]

private theorem other_colors {a b c : VegaColor}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x : VegaColor) :
    x ≠ a ↔ x = b ∨ x = c := by
  cases a <;> cases b <;> cases c <;> cases x <;> simp_all

private theorem all_parts {n i : ℕ} (f : Fin n → VegaVertex i) {a b c : VegaColor}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    n = partSize f (.border a) + partSize f (.border b) + partSize f (.border c) +
      partSize f (.cycleX a) + partSize f (.cycleX b) + partSize f (.cycleX c) +
      partSize f (.cycleY a) + partSize f (.cycleY b) + partSize f (.cycleY c) +
      partSize f .apexX + partSize f .apexY := by
  let parts : List VegaPart := [.border a, .border b, .border c,
    .cycleX a, .cycleX b, .cycleX c, .cycleY a, .cycleY b, .cycleY c, .apexX, .apexY]
  have distinct : parts.Nodup := by
    cases a <;> cases b <;> cases c <;> first | contradiction | decide
  have complete : {u | vegaPart (f u) ∈ parts} = Set.univ := by
    apply Set.eq_univ_of_forall
    intro u
    change vegaPart (f u) ∈ parts
    have color_mem (d : VegaColor) : d = a ∨ d = b ∨ d = c := by
      by_cases hd : d = a
      · exact Or.inl hd
      · exact Or.inr ((other_colors hab hac hbc d).mp hd)
    cases f u <;> simp [parts, vegaPart, color_mem]
  have counted := part_count f parts distinct
  rw [complete, Set.ncard_univ, Nat.card_fin] at counted
  simpa [parts, Nat.add_assoc] using counted

private theorem degree_count {n i : ℕ} {dY dR : Bool} {f : Fin n → VegaVertex i}
    (v : VegaVertex i) (parts : List VegaPart) (distinct : parts.Nodup)
    (correct : ∀ u, VegaAdj dY dR v (f u) ↔ vegaPart (f u) ∈ parts) :
    VegaDegree dY dR f v = (parts.map (partSize f)).sum := by
  unfold VegaDegree
  rw [← part_count f parts distinct]
  congr 1
  exact Set.ext correct

private theorem cycleX_degree {n i : ℕ} {dY dR : Bool} {f : Fin n → VegaVertex i}
    (allowed : ∀ u, VegaAllowed dY dR (f u)) {a b c : VegaColor}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    VegaDegree dY dR f (.cycleX a) =
      partSize f (.border a) + partSize f (.cycleY b) + partSize f (.cycleY c) + partSize f .apexX := by
  have others (d : VegaColor) : ¬ a = d ↔ b = d ∨ c = d := by
    simpa only [eq_comm, ne_comm] using other_colors hab hac hbc d
  have pattern := degree_count (.cycleX a) [.border a, .cycleY b, .cycleY c, .apexX]
    (by simp [hbc]) (dY := dY) (dR := dR) (f := f) (by
      intro u
      have hu := allowed u
      cases h : f u <;> simp_all [VegaAdj, VegaAllowed, VegaForward, vegaPart, eq_comm])
  simpa [Nat.add_assoc] using pattern

private theorem cycleY_degree {n i : ℕ} {dY dR : Bool} {f : Fin n → VegaVertex i}
    (allowed : ∀ u, VegaAllowed dY dR (f u)) {a b c : VegaColor}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    VegaDegree dY dR f (.cycleY a) =
      partSize f (.border a) + partSize f (.cycleX b) + partSize f (.cycleX c) + partSize f .apexY := by
  have pattern := degree_count (.cycleY a) [.border a, .cycleX b, .cycleX c, .apexY]
    (by simp [hbc]) (dY := dY) (dR := dR) (f := f) (by
      intro u
      have hu := allowed u
      cases h : f u <;> simp_all [VegaAdj, VegaAllowed, VegaForward, vegaPart,
        other_colors hab hac hbc, Ne.symm, eq_comm])
  simpa [Nat.add_assoc] using pattern

private theorem apexX_degree {n i : ℕ} {dY dR : Bool} {f : Fin n → VegaVertex i}
    (allowed : ∀ u, VegaAllowed dY dR (f u)) {a b c : VegaColor}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    VegaDegree dY dR f .apexX =
      partSize f (.cycleX a) + partSize f (.cycleX b) +
      partSize f (.cycleX c) + partSize f .apexY := by
  have pattern := degree_count .apexX [.cycleX a, .cycleX b, .cycleX c, .apexY]
    (by simp [hab, hac, hbc]) (dY := dY) (dR := dR) (f := f) (by
      intro u
      have hu := allowed u
      cases h : f u <;> simp_all [VegaAdj, VegaAllowed, VegaForward, vegaPart]
      rename_i d
      by_cases hd : d = a
      · exact Or.inl hd
      · exact Or.inr ((other_colors hab hac hbc d).mp hd))
  simpa [Nat.add_assoc] using pattern

theorem degree_lower {n i : ℕ} {G : SimpleGraph (Fin n)}
    {dY dR : Bool} {f : Fin n → VegaVertex i} (blowup : VegaBlowup G dY dR f)
    (minDegree : OneThirdMinimumDegree G) (v : VegaVertex i) (hv : VegaAllowed dY dR v) :
    (n : ℚ) / 3 < (VegaDegree dY dR f v : ℚ) := by
  obtain ⟨u, hu⟩ := blowup.2.1 v hv
  have equal : G.neighborSet u = {j | VegaAdj dY dR v (f j)} := by
    ext j
    change G.Adj u j ↔ VegaAdj dY dR v (f j)
    simpa only [hu] using blowup.2.2 u j
  have degree : n < 3 * VegaDegree dY dR f v := by
    have h := minDegree u
    rw [equal] at h
    exact h
  have castDegree : (n : ℚ) < 3 * (VegaDegree dY dR f v : ℚ) := by exact_mod_cast degree
  linarith

private theorem border_adjacent {i : ℕ} (hi : 2 ≤ i) (dY dR : Bool)
    {b c : VegaColor} (different : b ≠ c) :
    ∃ u v : VegaVertex i, VegaBorderColor u = some b ∧ VegaBorderColor v = some c ∧
      VegaAdj dY dR u v := by
  let R : VegaVertex i := .red ⟨i - 1, by omega⟩
  let B : VegaVertex i := .blue ⟨i - 1, by omega⟩
  let firstB : VegaVertex i := .blue ⟨0, by omega⟩
  let G : VegaVertex i := .green ⟨0, by omega⟩
  have positiveLast : i - 1 ≠ 0 := by omega
  have rb : VegaAdj dY dR R B := by simp [R, B, VegaAdj, VegaAllowed, VegaForward, positiveLast]
  have rg : VegaAdj dY dR R G := by simp [R, G, VegaAdj, VegaAllowed, VegaForward, Nat.pos_of_ne_zero positiveLast, positiveLast]
  have bg : VegaAdj dY dR firstB G := by simp [firstB, G, VegaAdj, VegaAllowed, VegaForward]
  have symm {u v : VegaVertex i} (hv : VegaAdj dY dR u v) : VegaAdj dY dR v u :=
    ⟨hv.2.1, hv.1, hv.2.2.symm⟩
  cases b <;> cases c
  · contradiction
  · exact ⟨R, B, rfl, rfl, rb⟩
  · exact ⟨R, G, rfl, rfl, rg⟩
  · exact ⟨B, R, rfl, rfl, symm rb⟩
  · contradiction
  · exact ⟨firstB, G, rfl, rfl, bg⟩
  · exact ⟨G, R, rfl, rfl, symm rg⟩
  · exact ⟨G, firstB, rfl, rfl, symm bg⟩
  · contradiction

private theorem border_nb_disjoint {i : ℕ} {dY dR : Bool}
    {u v w : VegaVertex i} {b c : VegaColor}
    (hu : VegaBorderColor u = some b) (hv : VegaBorderColor v = some c)
    (different : b ≠ c) (edge : VegaAdj dY dR u v)
    (uw : VegaAdj dY dR u w) (vw : VegaAdj dY dR v w) : False := by
  have uv := edge.2.2
  have uw' := uw.2.2
  have vw' := vw.2.2
  clear edge uw vw
  cases u <;> cases v <;> cases w <;>
    simp_all [VegaBorderColor, VegaForward] <;> omega

private theorem border_nb_parts {i : ℕ} {dY dR : Bool}
    {u v : VegaVertex i} {a b c : VegaColor}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (border : VegaBorderColor u = some b ∨ VegaBorderColor u = some c)
    (adjacent : VegaAdj dY dR u v) :
    vegaPart v ∈ [.border a, .border b, .border c,
      .cycleX b, .cycleY b, .cycleX c, .cycleY c] := by
  have color_mem (d : VegaColor) : d = a ∨ d = b ∨ d = c := by
    by_cases hd : d = a
    · exact Or.inl hd
    · exact Or.inr ((other_colors hab hac hbc d).mp hd)
  have uv := adjacent.2.2
  clear adjacent
  cases u <;> cases v <;> simp_all [VegaBorderColor, VegaForward, vegaPart]

private theorem adjacent_border_degree_sum {n i : ℕ} {dY dR : Bool}
    {f : Fin n → VegaVertex i} {u v : VegaVertex i} {a b c : VegaColor}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hu : VegaBorderColor u = some b) (hv : VegaBorderColor v = some c)
    (adjacent : VegaAdj dY dR u v) :
    VegaDegree dY dR f u + VegaDegree dY dR f v ≤
      partSize f (.border a) + partSize f (.border b) + partSize f (.border c) +
      partSize f (.cycleX b) + partSize f (.cycleY b) +
      partSize f (.cycleX c) + partSize f (.cycleY c) := by
  let A : Set (Fin n) := {x | VegaAdj dY dR u (f x)}
  let B : Set (Fin n) := {x | VegaAdj dY dR v (f x)}
  let parts : List VegaPart := [.border a, .border b, .border c,
    .cycleX b, .cycleY b, .cycleX c, .cycleY c]
  have distinct : parts.Nodup := by simp [parts, hab, hac, hbc]
  have disjoint : Disjoint A B := by
    refine Set.disjoint_left.mpr ?_
    intro x hx hy
    exact border_nb_disjoint hu hv hbc adjacent hx hy
  have contained : A ∪ B ⊆ {x | vegaPart (f x) ∈ parts} := by
    intro x hx
    change x ∈ A ∨ x ∈ B at hx
    change vegaPart (f x) ∈ parts
    rcases hx with hx | hx
    · simpa only [parts] using border_nb_parts hab hac hbc (Or.inl hu) hx
    · simpa only [parts] using border_nb_parts hab hac hbc (Or.inr hv) hx
  have compare := Set.ncard_le_ncard contained
  rw [Set.ncard_union_eq disjoint, part_count f parts distinct] at compare
  simpa [A, B, parts, VegaDegree, Nat.add_assoc] using compare

theorem vega_border_availability {n i : ℕ} {G : SimpleGraph (Fin n)} (hi : 2 ≤ i)
    {dY dR : Bool} {f : Fin n → VegaVertex i} (blowup : VegaBlowup G dY dR f)
    (minDegree : OneThirdMinimumDegree G) {t j k : VegaColor}
    (htj : t ≠ j) (htk : t ≠ k) (hjk : j ≠ k) :
    ((VegaClassSize f (.cycleX j) + VegaClassSize f (.cycleY j) +
      VegaClassSize f (.cycleX k) + VegaClassSize f (.cycleY k) : ℕ) : ℚ) =
      2 * (n : ℚ) / 3 - 2 * VegaBorderSize f t -
        (VegaColorSlack dY dR f j + VegaColorSlack dY dR f k) ∧
    2 * (VegaBorderSize f t : ℚ) + (VegaColorSlack dY dR f j + VegaColorSlack dY dR f k) ≤
      (VegaBorderSize f t + VegaBorderSize f j + VegaBorderSize f k : ℕ) ∧
    n ≤ 2 * (VegaBorderSize f t + (VegaClassSize f (.cycleX j) + VegaClassSize f (.cycleY j) +
      VegaClassSize f (.cycleX k) + VegaClassSize f (.cycleY k)) +
      (VegaClassSize f .apexX + VegaClassSize f .apexY)) := by
  let w := partSize f
  let D := VegaDegree dY dR f
  let slack := VegaColorSlack dY dR f
  let totalBorders := w (.border t) + w (.border j) + w (.border k)
  let cycles := w (.cycleX j) + w (.cycleY j) + w (.cycleX k) + w (.cycleY k)
  let centers := w .apexX + w .apexY
  simp only [← part_border, ← part_cycleX, ← part_cycleY, ← part_apexX, ← part_apexY]
  change (cycles : ℚ) = 2 * (n : ℚ) / 3 - 2 * w (.border t) - (slack j + slack k) ∧
    2 * (w (.border t) : ℚ) + (slack j + slack k) ≤ totalBorders ∧
    n ≤ 2 * (w (.border t) + cycles + centers)

  have dxT := congrArg (fun z : ℕ => (z : ℚ)) (cycleX_degree blowup.1 htj htk hjk)
  have dxJ := congrArg (fun z : ℕ => (z : ℚ)) (cycleX_degree blowup.1 htj.symm hjk htk)
  have dxK := congrArg (fun z : ℕ => (z : ℚ)) (cycleX_degree blowup.1 htk.symm hjk.symm htj)
  have dyT := congrArg (fun z : ℕ => (z : ℚ)) (cycleY_degree blowup.1 htj htk hjk)
  have dyJ := congrArg (fun z : ℕ => (z : ℚ)) (cycleY_degree blowup.1 htj.symm hjk htk)
  have dyK := congrArg (fun z : ℕ => (z : ℚ)) (cycleY_degree blowup.1 htk.symm hjk.symm htj)
  have dax := congrArg (fun z : ℕ => (z : ℚ)) (apexX_degree blowup.1 htj htk hjk)
  have total := congrArg (fun z : ℕ => (z : ℚ)) (all_parts f htj htk hjk)
  change (D (.cycleX t) : ℚ) = _ at dxT
  change (D (.cycleX j) : ℚ) = _ at dxJ
  change (D (.cycleX k) : ℚ) = _ at dxK
  change (D (.cycleY t) : ℚ) = _ at dyT
  change (D (.cycleY j) : ℚ) = _ at dyJ
  change (D (.cycleY k) : ℚ) = _ at dyK
  change (D .apexX : ℚ) = _ at dax
  push_cast at dxT dxJ dxK dyT dyJ dyK dax total
  have pxT : (n : ℚ) / 3 < (D (.cycleX t) : ℚ) := degree_lower blowup minDegree _ trivial
  have pxJ : (n : ℚ) / 3 < (D (.cycleX j) : ℚ) := degree_lower blowup minDegree _ trivial
  have pxK : (n : ℚ) / 3 < (D (.cycleX k) : ℚ) := degree_lower blowup minDegree _ trivial
  have pyT : (n : ℚ) / 3 < (D (.cycleY t) : ℚ) := degree_lower blowup minDegree _ trivial
  have pax : (n : ℚ) / 3 < (D .apexX : ℚ) := degree_lower blowup minDegree _ trivial
  have slack_formula (c : VegaColor) : slack c =
      (D (.cycleX c) : ℚ) + D (.cycleY c) - 2 * (n : ℚ) / 3 := by
    dsimp [slack, VegaColorSlack, VegaSlack, D]
    ring
  have cycle_formula : (cycles : ℚ) =
      2 * (n : ℚ) / 3 - 2 * w (.border t) - (slack j + slack k) := by
    dsimp [cycles, w]
    push_cast
    linarith only [slack_formula j, slack_formula k, dxJ, dxK, dyJ, dyK, total]
  have slack_sum : slack t + slack j + slack k = (centers : ℚ) := by
    dsimp [centers, w]
    push_cast
    linarith only [slack_formula t, slack_formula j, slack_formula k,
      dxT, dxJ, dxK, dyT, dyJ, dyK, total]
  have border_upper : (totalBorders : ℚ) ≤ (n : ℚ) / 3 + centers := by
    dsimp [totalBorders, centers, w]
    push_cast
    have y_nonnegative : 0 ≤ (partSize f .apexY : ℚ) := by positivity
    linarith only [total, dxT, dxJ, dxK, dax, pxT, pxJ, pxK, pax, y_nonnegative]

  obtain ⟨u, v, hu, hv, adjacent⟩ := border_adjacent hi dY dR hjk
  have bounds := adjacent_border_degree_sum (f := f) htj htk hjk hu hv adjacent
  have bord_deg : (D u : ℚ) + D v ≤ (totalBorders : ℚ) + cycles := by
    dsimp [D, totalBorders, cycles, w]
    push_cast
    exact_mod_cast (show VegaDegree dY dR f u + VegaDegree dY dR f v ≤ _ from by
      omega)
  have pu : (n : ℚ) / 3 < (D u : ℚ) := degree_lower blowup minDegree u adjacent.1
  have pv : (n : ℚ) / 3 < (D v : ℚ) := degree_lower blowup minDegree v adjacent.2.1
  have border_lower : 2 * (w (.border t) : ℚ) + (slack j + slack k) ≤ totalBorders := by
    linarith only [cycle_formula, bord_deg, pu, pv]
  refine ⟨cycle_formula, border_lower, ?_⟩
  have enough : (n : ℚ) ≤ 2 * ((w (.border t) : ℚ) + cycles + centers) := by
    linarith only [border_lower, border_upper, cycle_formula, slack_sum, slack_formula t, pxT, pyT]
  exact_mod_cast enough

theorem vega_borders_le_order {n i : ℕ} (f : Fin n → VegaVertex i)
    {t j k : VegaColor} (htj : t ≠ j) (htk : t ≠ k) (hjk : j ≠ k) :
    VegaBorderSize f t + VegaBorderSize f j + VegaBorderSize f k ≤ n := by
  rw [← part_border, ← part_border, ← part_border]
  have h := all_parts f htj htk hjk
  omega

open scoped BigOperators

private theorem ncard_eq_indicator_sum {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    {u | p u}.ncard = ∑ u, (if p u then (1 : ℕ) else 0) := by
  classical
  have hset : (↑(Finset.univ.filter p) : Set (Fin n)) = {u | p u} := by
    ext u
    simp
  calc
    _ = (↑(Finset.univ.filter p) : Set (Fin n)).ncard := congrArg Set.ncard hset.symm
    _ = (Finset.univ.filter p).card := Set.ncard_coe_finset _
    _ = _ := (Finset.sum_boole p Finset.univ).symm

private theorem paired_cycle_count {n i : ℕ} (dY dR : Bool)
    (f : Fin n → VegaVertex i) (ha : ∀ u, VegaAllowed dY dR (f u))
    (t j k : VegaColor) (htj : t ≠ j) (htk : t ≠ k) (hjk : j ≠ k) :
    VegaDegree dY dR f (.cycleY j) + VegaDegree dY dR f (.cycleX k) +
      VegaBorderSize f t + VegaClassSize f (.cycleX j) + VegaClassSize f (.cycleY k) = n := by
  classical
  unfold VegaDegree VegaBorderSize VegaClassSize
  simp_rw [ncard_eq_indicator_sum, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _u : Fin n, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro u _
      cases t <;> cases j <;> cases k <;>
        simp_all only [ne_eq, reduceCtorEq, not_false_eq_true, not_true_eq_false]
      all_goals
        have hu := ha u
        clear ha
        cases hf : f u <;>
          simp_all [VegaAdj, VegaAllowed, VegaForward, VegaBorderColor]
      all_goals (rename_i c; cases c <;> simp_all)
    _ = n := by simp

theorem paired_cycle_identity {n i : ℕ} (dY dR : Bool)
    (f : Fin n → VegaVertex i) (ha : ∀ u, VegaAllowed dY dR (f u))
    (t j k : VegaColor) (htj : t ≠ j) (htk : t ≠ k) (hjk : j ≠ k) :
    (VegaClassSize f (.cycleX j) + VegaClassSize f (.cycleY k) : ℚ) =
      (n : ℚ) / 3 - VegaBorderSize f t -
        VegaSlack dY dR f (.cycleY j) - VegaSlack dY dR f (.cycleX k) := by
  have h := congrArg (fun a : ℕ => (a : ℚ)) (paired_cycle_count dY dR f ha t j k htj htk hjk)
  push_cast at h
  unfold VegaSlack
  linarith


open Finset

noncomputable def vegaVertices {n i : ℕ} (f : Fin n → VegaVertex i) (ps : List VegaPart) :
    Finset (Fin n) := by
  classical
  exact univ.filter fun u => vegaPart (f u) ∈ ps

@[simp] theorem mem_vegaVertices {n i : ℕ} (f : Fin n → VegaVertex i) (ps : List VegaPart)
    (u : Fin n) : u ∈ vegaVertices f ps ↔ vegaPart (f u) ∈ ps := by
  classical
  simp [vegaVertices]

theorem card_vegaVertices {n i : ℕ} (f : Fin n → VegaVertex i) (ps : List VegaPart)
    (distinct : ps.Nodup) : (vegaVertices f ps).card = (ps.map (partSize f)).sum := by
  have eqSet : (↑(vegaVertices f ps) : Set (Fin n)) = {u | vegaPart (f u) ∈ ps} := by
    ext u
    exact mem_vegaVertices f ps u
  rw [← Set.ncard_coe_finset, eqSet, part_count f ps distinct]

@[simp] theorem card_vegaVertices_single {n i : ℕ} (f : Fin n → VegaVertex i) (p : VegaPart) :
    (vegaVertices f [p]).card = partSize f p := by
  rw [card_vegaVertices f [p] (by simp)]
  simp

def vegaCycleList (j k : VegaColor) : List VegaPart :=
  [.cycleX j, .cycleY j, .cycleX k, .cycleY k]

def vegaApexList : List VegaPart := [.apexX, .apexY]

theorem card_vegaCycles {n i : ℕ} (f : Fin n → VegaVertex i) {j k : VegaColor}
    (hjk : j ≠ k) :
    (vegaVertices f (vegaCycleList j k)).card =
      partSize f (.cycleX j) + partSize f (.cycleY j) +
      partSize f (.cycleX k) + partSize f (.cycleY k) := by
  rw [card_vegaVertices f _ (by simp [vegaCycleList, hjk])]
  simp [vegaCycleList, Nat.add_assoc]

theorem card_vegaApexes {n i : ℕ} (f : Fin n → VegaVertex i) :
    (vegaVertices f vegaApexList).card = partSize f .apexX + partSize f .apexY := by
  rw [card_vegaVertices f _ (by simp [vegaApexList])]
  simp [vegaApexList]

theorem vega_border_disjoint {n i : ℕ} (f : Fin n → VegaVertex i) (t j k : VegaColor)
    (u : Fin n) (hb : u ∈ vegaVertices f [.border t]) :
    u ∉ vegaVertices f (vegaCycleList j k) ∧ u ∉ vegaVertices f vegaApexList := by
  simp_all [vegaCycleList, vegaApexList]

theorem vega_cycle_apex_disjoint {n i : ℕ} (f : Fin n → VegaVertex i) (j k : VegaColor) :
    Disjoint (vegaVertices f (vegaCycleList j k)) (vegaVertices f vegaApexList) := by
  apply Finset.disjoint_left.mpr
  intro u hu hv
  simp only [mem_vegaVertices, vegaCycleList, vegaApexList, List.mem_cons, List.not_mem_nil, or_false] at hu hv
  rcases hu with h | h | h | h <;> simp_all

theorem vega_no_border_edges {i : ℕ} {dY dR : Bool} {t j k : VegaColor}
    (htj : t ≠ j) (htk : t ≠ k) {u v : VegaVertex i}
    (hu : vegaPart u = .border t)
    (hv : vegaPart v ∈ .border t :: (vegaCycleList j k ++ vegaApexList)) :
    ¬ VegaAdj dY dR u v := by
  simp only [vegaCycleList, vegaApexList, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hv
  cases u <;> cases v <;>
    simp_all [VegaAdj, VegaForward, vegaPart]
  all_goals aesop

theorem vega_edge_cover {i : ℕ} {dY dR : Bool} {j k : VegaColor} {u v : VegaVertex i}
    (hu : vegaPart u ∈ vegaCycleList j k ++ vegaApexList)
    (hv : vegaPart v ∈ vegaCycleList j k ++ vegaApexList)
    (adj : VegaAdj dY dR u v) :
    ((vegaPart u = .cycleX j ∨ vegaPart u = .apexY) ∧
        (vegaPart v = .cycleY k ∨ vegaPart v = .apexX)) ∨
      ((vegaPart v = .cycleX j ∨ vegaPart v = .apexY) ∧
        (vegaPart u = .cycleY k ∨ vegaPart u = .apexX)) ∨
      ((vegaPart u = .cycleX k ∨ vegaPart u = .apexY) ∧
        (vegaPart v = .cycleY j ∨ vegaPart v = .apexX)) ∨
      ((vegaPart v = .cycleX k ∨ vegaPart v = .apexY) ∧
        (vegaPart u = .cycleY j ∨ vegaPart u = .apexX)) := by
  simp only [vegaCycleList, vegaApexList, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hu hv
  cases u <;> cases v <;> simp_all [VegaAdj, VegaForward, vegaPart]
  all_goals aesop

noncomputable def vegaExtra {n i : ℕ} (f : Fin n → VegaVertex i)
    (s : Finset (Fin n)) (p : VegaPart) : Finset (Fin n) := by
  classical
  exact s ∩ vegaVertices f [p]

@[simp] theorem mem_vegaExtra {n i : ℕ} (f : Fin n → VegaVertex i)
    (s : Finset (Fin n)) (p : VegaPart) (u : Fin n) :
    u ∈ vegaExtra f s p ↔ u ∈ s ∧ vegaPart (f u) = p := by
  classical
  simp [vegaExtra]

theorem card_vegaExtra_sum {n i : ℕ} (f : Fin n → VegaVertex i)
    {s : Finset (Fin n)} (hs : s ⊆ vegaVertices f vegaApexList) :
    (vegaExtra f s .apexX).card + (vegaExtra f s .apexY).card = s.card := by
  have union : vegaExtra f s .apexX ∪ vegaExtra f s .apexY = s := by
    ext u
    have rel : u ∈ s → vegaPart (f u) = .apexX ∨ vegaPart (f u) = .apexY := by
      intro h
      simpa [vegaApexList] using hs h
    simp only [mem_union, mem_vegaExtra]
    tauto
  have disj : Disjoint (vegaExtra f s .apexX) (vegaExtra f s .apexY) := by
    apply Finset.disjoint_left.mpr
    intro u
    simp only [mem_vegaExtra]
    intro hx hy
    cases hx.2.symm.trans hy.2
  rw [← Finset.card_union_of_disjoint disj, union]

theorem card_cycle_side_with_apex {n i : ℕ} (f : Fin n → VegaVertex i)
    (s : Finset (Fin n)) (p q : VegaPart) (distinct : p ≠ q) :
    (vegaVertices f [p] ∪ vegaExtra f s q).card =
      partSize f p + (vegaExtra f s q).card := by
  have disj : Disjoint (vegaVertices f [p]) (vegaExtra f s q) := by
    apply Finset.disjoint_left.mpr
    intro u
    simp only [mem_vegaVertices, List.mem_singleton, mem_vegaExtra]
    intro hu hv
    exact distinct (hu.symm.trans hv.2)
  rw [card_union_of_disjoint disj, card_vegaVertices_single]

theorem vega_edge_upper {n i : ℕ} {G : SimpleGraph (Fin n)} {dY dR : Bool}
    {f : Fin n → VegaVertex i} (blowup : VegaBlowup G dY dR f)
    (j k : VegaColor) (s : Finset (Fin n)) (hs : s ⊆ vegaVertices f vegaApexList) :
    (G.induce (↑(vegaVertices f (vegaCycleList j k) ∪ s) : Set (Fin n))).edgeSet.ncard ≤
      (partSize f (.cycleX j) + (vegaExtra f s .apexY).card) *
        (partSize f (.cycleY k) + (vegaExtra f s .apexX).card) +
      (partSize f (.cycleX k) + (vegaExtra f s .apexY).card) *
        (partSize f (.cycleY j) + (vegaExtra f s .apexX).card) := by
  let a := vegaVertices f [.cycleX j] ∪ vegaExtra f s .apexY
  let b := vegaVertices f [.cycleY k] ∪ vegaExtra f s .apexX
  let c := vegaVertices f [.cycleX k] ∪ vegaExtra f s .apexY
  let d := vegaVertices f [.cycleY j] ∪ vegaExtra f s .apexX
  have info (u : Fin n) (hu : u ∈ vegaVertices f (vegaCycleList j k) ∪ s) :
      vegaPart (f u) ∈ vegaCycleList j k ++ vegaApexList ∧
      (vegaPart (f u) = .apexX ∨ vegaPart (f u) = .apexY → u ∈ s) := by
    rw [Finset.mem_union] at hu
    rcases hu with h | h
    · have hc := (mem_vegaVertices f _ u).mp h
      refine ⟨List.mem_append.mpr (Or.inl hc), ?_⟩
      simp [vegaCycleList] at hc
      rcases hc with h | h | h | h <;> simp [h]
    · exact ⟨List.mem_append.mpr (Or.inr ((mem_vegaVertices f _ u).mp (hs h))), fun _ => h⟩
  have cover (u v : Fin n) (hu : u ∈ vegaVertices f (vegaCycleList j k) ∪ s)
      (hv : v ∈ vegaVertices f (vegaCycleList j k) ∪ s) (adj : G.Adj u v) :
      (u ∈ a ∧ v ∈ b) ∨ (v ∈ a ∧ u ∈ b) ∨ (u ∈ c ∧ v ∈ d) ∨ (v ∈ c ∧ u ∈ d) := by
    obtain ⟨hu, up⟩ := info u hu
    obtain ⟨hv, vp⟩ := info v hv
    have h := vega_edge_cover hu hv ((blowup.2.2 u v).mp adj)
    have lift (w : Fin n) (hw : vegaPart (f w) = .apexX ∨
          vegaPart (f w) = .apexY → w ∈ s) (p q : VegaPart)
        (hq : q = .apexX ∨ q = .apexY) (h : vegaPart (f w) = p ∨ vegaPart (f w) = q) :
        w ∈ vegaVertices f [p] ∪ vegaExtra f s q := by
      rcases h with h | h
      · exact mem_union_left _ (by simpa using h)
      · exact mem_union_right _ ((mem_vegaExtra f s q w).mpr ⟨hw (h ▸ hq), h⟩)
    have left (w : Fin n) (hw : vegaPart (f w) = .apexX ∨
          vegaPart (f w) = .apexY → w ∈ s) (p : VegaColor) :=
      lift w hw (.cycleX p) .apexY (Or.inr rfl)
    have right (w : Fin n) (hw : vegaPart (f w) = .apexX ∨
          vegaPart (f w) = .apexY → w ∈ s) (p : VegaColor) :=
      lift w hw (.cycleY p) .apexX (Or.inl rfl)
    rcases h with h | h | h | h
    · exact Or.inl ⟨left u up j h.1, right v vp k h.2⟩
    · exact Or.inr (Or.inl ⟨left v vp j h.1, right u up k h.2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨left u up k h.1, right v vp j h.2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨left v vp k h.1, right u up j h.2⟩))
  have bound := induced_edge_count_le_two_bipartite_products G _ a b c d cover
  dsimp [a, b, c, d] at bound
  rw [card_cycle_side_with_apex f s (.cycleX j) .apexY (by simp),
    card_cycle_side_with_apex f s (.cycleY k) .apexX (by simp),
    card_cycle_side_with_apex f s (.cycleX k) .apexY (by simp),
    card_cycle_side_with_apex f s (.cycleY j) .apexX (by simp)] at bound
  exact bound

theorem vega_add_border {n i : ℕ} {G : SimpleGraph (Fin n)} {dY dR : Bool}
    {f : Fin n → VegaVertex i} (blowup : VegaBlowup G dY dR f)
    {t j k : VegaColor} (htj : t ≠ j) (htk : t ≠ k)
    (s : Finset (Fin n)) (hs : s ⊆ vegaVertices f (vegaCycleList j k ++ vegaApexList)) :
    Disjoint (vegaVertices f [.border t]) s ∧
      (G.induce (↑(vegaVertices f [.border t] ∪ s) : Set (Fin n))).edgeSet.ncard =
        (G.induce (↑s : Set (Fin n))).edgeSet.ncard := by
  have apart : Disjoint (vegaVertices f [.border t]) s := by
    apply Finset.disjoint_left.mpr
    intro u hB hS
    have hs' := List.mem_append.mp ((mem_vegaVertices f _ u).mp (hs hS))
    have hd := vega_border_disjoint f t j k u hB
    exact hs'.elim (fun h => hd.1 ((mem_vegaVertices f _ u).mpr h))
      (fun h => hd.2 ((mem_vegaVertices f _ u).mpr h))
  refine ⟨apart, card_edges_induce_union_of_no_new_edges G _ s ?_⟩
  have noEdge (u v : Fin n) (hB : u ∈ vegaVertices f [.border t])
      (hv : v ∈ vegaVertices f [.border t] ∪ s) : ¬G.Adj u v := by
    intro adj
    have hu : vegaPart (f u) = .border t := by simpa using hB
    have hv' : vegaPart (f v) ∈ .border t :: (vegaCycleList j k ++ vegaApexList) := by
      rcases mem_union.mp hv with hv | hv
      · exact List.mem_cons.mpr (Or.inl (by simpa using hv))
      · exact List.mem_cons.mpr (Or.inr ((mem_vegaVertices f _ v).mp (hs hv)))
    exact vega_no_border_edges htj htk hu hv' ((blowup.2.2 _ _).mp adj)
  intro u v hu hv adj
  refine ⟨?_, ?_⟩
  · exact (Finset.mem_union.mp hu).resolve_left (fun h => noEdge u v h hv adj)
  · exact (Finset.mem_union.mp hv).resolve_left (fun h => noEdge v u h hu adj.symm)

private theorem cycle_slack_positive {n i : ℕ} {G : SimpleGraph (Fin n)} {dY dR : Bool}
    {f : Fin n → VegaVertex i} (blowup : VegaBlowup G dY dR f) (hδ : OneThirdMinimumDegree G)
    (c : VegaColor) :
    0 < VegaSlack dY dR f (.cycleX c) ∧ 0 < VegaSlack dY dR f (.cycleY c) := by
  exact ⟨sub_pos.mpr (degree_lower blowup hδ _ trivial), sub_pos.mpr (degree_lower blowup hδ _ trivial)⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro n G i hi dY dR f blowup hδ t j k htj htk hjk conditions
  let border := vegaVertices f [.border t]
  let cycles := vegaVertices f (vegaCycleList j k)
  let apexes := vegaVertices f vegaApexList
  let m := n / 2 - border.card
  let s := VegaColorSlack dY dR f j + VegaColorSlack dY dR f k
  let x := partSize f (.cycleX j)
  let y := partSize f (.cycleY j)
  let x' := partSize f (.cycleX k)
  let y' := partSize f (.cycleY k)
  have jPos := cycle_slack_positive blowup hδ j
  have kPos := cycle_slack_positive blowup hδ k
  have s0 : 0 ≤ s := by
    dsimp [s, VegaColorSlack]
    linarith only [jPos.1, jPos.2, kPos.1, kPos.2]
  have bCard : border.card = VegaBorderSize f t := by
    simp [border, part_border]
  have cCard : cycles.card = x + y + x' + y' := card_vegaCycles f hjk
  have cCardQ : (cycles.card : ℚ) = x + y + x' + y' := by exact_mod_cast cCard
  have aCard : apexes.card = VegaClassSize f .apexX + VegaClassSize f .apexY := by
    simpa only [part_apexX, part_apexY] using card_vegaApexes f
  have cCard' : cycles.card = VegaClassSize f (.cycleX j) + VegaClassSize f (.cycleY j) +
      VegaClassSize f (.cycleX k) + VegaClassSize f (.cycleY k) := by
    simpa only [x, y, x', y', part_cycleX, part_cycleY] using cCard
  obtain ⟨formula, bBound, available⟩ := vega_border_availability hi blowup hδ htj htk hjk
  rw [← cCard', ← bCard] at formula
  have bLe : border.card ≤ n / 2 := by
    have all := vega_borders_le_order f htj htk hjk
    have allQ : ((VegaBorderSize f t + VegaBorderSize f j + VegaBorderSize f k : ℕ) : ℚ) ≤ n := by
      exact_mod_cast all
    have h : 2 * (VegaBorderSize f t : ℚ) ≤ n := by linarith only [allQ, bBound, s0]
    have hN : 2 * VegaBorderSize f t ≤ n := by exact_mod_cast h
    omega
  have mCard : m + border.card = n / 2 := Nat.sub_add_cancel bLe
  have mCardQ : (m : ℚ) + border.card = ((n / 2 : ℕ) : ℚ) := by exact_mod_cast mCard
  have halfQ : 2 * ((n / 2 : ℕ) : ℚ) ≤ n := by exact_mod_cast (by omega : 2 * (n / 2) ≤ n)
  have mHalf : (m : ℚ) ≤ (n : ℚ) / 2 - border.card := by linarith only [mCardQ, halfQ]
  have mAvailable : m ≤ cycles.card + apexes.card := by
    rw [← bCard, ← cCard', ← aCard] at available
    omega
  have m0 : 0 ≤ (m : ℚ) := by positivity
  have n0 : 0 ≤ (n : ℚ) := by positivity
  have cPos : 0 < (cycles.card : ℚ) := by
    obtain ⟨u, hu⟩ := blowup.2.1 (.cycleX j) trivial
    have h : u ∈ cycles := by simp [cycles, hu, vegaCycleList, vegaPart]
    exact_mod_cast Finset.card_pos.mpr ⟨u, h⟩
  have firstPair := paired_cycle_identity dY dR f blowup.1 t j k htj htk hjk
  have secondPair := paired_cycle_identity dY dR f blowup.1 t k j htk htj hjk.symm
  have lower : -s ≤ (x : ℚ) + y' - (x' + y) := by
    simpa only [x, y, x', y', part_cycleX, part_cycleY] using
      (show -s ≤ (VegaClassSize f (.cycleX j) : ℚ) + VegaClassSize f (.cycleY k) -
          (VegaClassSize f (.cycleX k) + VegaClassSize f (.cycleY j)) from by
        dsimp [s, VegaColorSlack]
        linarith only [firstPair, secondPair, jPos.1, kPos.2])
  have upper : (x : ℚ) + y' - (x' + y) ≤ s := by
    simpa only [x, y, x', y', part_cycleX, part_cycleY] using
      (show (VegaClassSize f (.cycleX j) : ℚ) + VegaClassSize f (.cycleY k) -
          (VegaClassSize f (.cycleX k) + VegaClassSize f (.cycleY j)) ≤ s from by
        dsimp [s, VegaColorSlack]
        linarith only [firstPair, secondPair, jPos.2, kPos.1])
  obtain ⟨budget, budget0, pairMode, finalSmall, finalLarge⟩ :
      ∃ b : ℚ, 0 ≤ b ∧ (((x' : ℚ) ≤ x ∧ (y' : ℚ) ≤ y ∧ b = 0) ∨ b = s^2) ∧
        (m : ℚ)^2 + b ≤ (2 * (n : ℚ) / 5)^2 ∧
        ((cycles.card : ℚ) ≤ m → (2 * (m : ℚ) - cycles.card)^2 + b ≤ (2 * (n : ℚ) / 5)^2) := by
    rcases conditions with ⟨slack, bmin, hx, hy⟩ | ⟨slack, bmin⟩
    · have bx : (x' : ℚ) ≤ x := by
        dsimp [x', x]
        rw [part_cycleX, part_cycleX]
        exact_mod_cast hx
      have by' : (y' : ℚ) ≤ y := by
        dsimp [y', y]
        rw [part_cycleY, part_cycleY]
        exact_mod_cast hy
      rw [← bCard] at bmin
      have h := vega_ordered_final_budget n0 m0 bmin slack mHalf formula
      refine ⟨0, le_rfl, Or.inl ⟨bx, by', rfl⟩, ?_, ?_⟩
      · simpa using h.1
      · simpa using h.2
    · rw [← bCard] at bmin
      have h := vega_unordered_final_budget n0 m0 s0 bmin slack mHalf formula
      exact ⟨s^2, sq_nonneg s, Or.inr rfl, h.1, h.2⟩

  have boundWithApexes (A : Finset (Fin n)) (hA : A ⊆ apexes) :
      8 * ((G.induce (↑(cycles ∪ A) : Set (Fin n))).edgeSet.ncard : ℚ) ≤
        ((cycles.card : ℚ) + 2 * A.card)^2 + budget := by
    let ax := (vegaExtra f A .apexX).card
    let ay := (vegaExtra f A .apexY).card
    have axay : (ax : ℚ) + ay = A.card := by exact_mod_cast card_vegaExtra_sum f hA
    have he : (G.induce (↑(cycles ∪ A) : Set (Fin n))).edgeSet.ncard ≤
        (x + ay) * (y' + ax) + (x' + ay) * (y + ax) := vega_edge_upper blowup j k A hA
    have heQ : ((G.induce (↑(cycles ∪ A) : Set (Fin n))).edgeSet.ncard : ℚ) ≤
        (x + (ay : ℚ)) * (y' + (ax : ℚ)) + (x' + (ay : ℚ)) * (y + (ax : ℚ)) := by
      exact_mod_cast he
    have pair := vega_pair_budget (ax := (ax : ℚ)) (ay := (ay : ℚ)) lower upper pairMode
    rw [axay, ← cCardQ] at pair
    linarith only [pair, heQ]

  have complete (A : Finset (Fin n)) (hA : A ⊆ vegaVertices f (vegaCycleList j k ++ vegaApexList))
      (hCard : A.card = m)
      (hEdge : 8 * ((G.induce (↑A : Set (Fin n))).edgeSet.ncard : ℚ) ≤ (2 * (n : ℚ) / 5)^2) :
      ∃ S : Finset (Fin n), S.card = n / 2 ∧
        (∀ u, VegaBorderColor (f u) = some t → u ∈ S) ∧
        50 * (G.induce (↑S : Set (Fin n))).edgeSet.ncard ≤ n^2 := by
    obtain ⟨disj, eqEdges⟩ := vega_add_border blowup htj htk A hA
    refine ⟨border ∪ A, ?_, ?_, ?_⟩
    · show (vegaVertices f [.border t] ∪ A).card = _
      rw [Finset.card_union_of_disjoint disj, hCard]
      change border.card + m = n / 2
      simpa only [Nat.add_comm] using mCard
    · intro u hu
      apply Finset.mem_union_left
      change u ∈ vegaVertices f [.border t]
      cases h : f u <;> simp_all [VegaBorderColor, vegaPart]
    · rw [eqEdges]
      have h : 50 * ((G.induce (↑A : Set (Fin n))).edgeSet.ncard : ℚ) ≤ (n : ℚ)^2 := by
        nlinarith only [hEdge]
      exact_mod_cast h

  by_cases small : m ≤ cycles.card
  · obtain ⟨C, hC, hCard, hScaled⟩ := exists_induced_with_scaled_edge_bound G cycles small
    have hCycles := boundWithApexes ∅ (Finset.empty_subset _)
    have noApex : (G.induce (↑(cycles ∪ (∅ : Finset (Fin n))) : Set (Fin n))).edgeSet.ncard =
        (G.induce (↑cycles : Set (Fin n))).edgeSet.ncard :=
      congrArg (fun C : Finset (Fin n) => (G.induce (↑C : Set (Fin n))).edgeSet.ncard)
        (Finset.union_empty cycles)
    rw [noApex] at hCycles
    simp only [Finset.card_empty, Nat.cast_zero, mul_zero, add_zero] at hCycles
    have smallQ : (m : ℚ) ≤ cycles.card := by exact_mod_cast small
    have hBound := induced_scaled_budget cPos m0 smallQ budget0 hScaled hCycles
    apply complete C _ hCard (hBound.trans finalSmall)
    intro u hu
    exact (mem_vegaVertices f _ u).mpr (List.mem_append.mpr (Or.inl ((mem_vegaVertices f _ u).mp (hC hu))))
  · have hSize : m - cycles.card ≤ apexes.card := by omega
    obtain ⟨A, hA, hCard⟩ := Finset.exists_subset_card_eq hSize
    have disj : Disjoint cycles A := (vega_cycle_apex_disjoint f j k).mono_right hA
    have largeQ : (cycles.card : ℚ) ≤ m := by exact_mod_cast (by omega : cycles.card ≤ m)
    have hSum : cycles.card + A.card = m := by omega
    have hSumQ : (cycles.card : ℚ) + A.card = m := by exact_mod_cast hSum
    have hOrder : (cycles.card : ℚ) + 2 * A.card = 2 * (m : ℚ) - cycles.card := by
      linarith only [hSumQ]
    have hBound := boundWithApexes A hA
    rw [hOrder] at hBound
    apply complete (cycles ∪ A) _ _ (hBound.trans (finalLarge largeQ))
    · intro u hu
      apply (mem_vegaVertices f _ u).mpr
      rcases Finset.mem_union.mp hu with hu | hu
      · exact List.mem_append.mpr (Or.inl ((mem_vegaVertices f _ u).mp hu))
      · exact List.mem_append.mpr (Or.inr ((mem_vegaVertices f _ u).mp (hA hu)))
    · rw [Finset.card_union_of_disjoint disj, hSum]

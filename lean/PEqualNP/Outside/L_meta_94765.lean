import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_94765

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def evalWires (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

private lemma getD_snoc {α : Type _} (L : List α) (v d : α) (j : Nat) :
    (L ++ [v]).getD j d = if j < L.length then L.getD j d else if j = L.length then v else d := by
  by_cases h1 : j < L.length
  · rw [if_pos h1, List.getD_eq_getElem?_getD, List.getElem?_append_left h1, ← List.getD_eq_getElem?_getD]
  · rw [if_neg h1]
    by_cases h2 : j = L.length
    · subst h2; simp
    · rw [if_neg h2, List.getD_eq_default]
      simp; omega

private lemma getD_ofFn_lt {α : Type _} {n : Nat} (fn : Fin n → α) (d : α) {j : Nat} (hj : j < n) :
    (List.ofFn fn).getD j d = fn ⟨j, hj⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hj, Option.getD_some]

private lemma getD_ofFn_ge {α : Type _} {n : Nat} (fn : Fin n → α) (d : α) {j : Nat} (hj : n ≤ j) :
    (List.ofFn fn).getD j d = d := by
  rw [List.getD_eq_default]; simp [hj]

private lemma evalWires_length (gs : List Gate) (W : List Bool) :
    (evalWires gs W).length = W.length + gs.length := by
  induction gs generalizing W with
  | nil => simp [evalWires]
  | cons g gs ih =>
    simp only [evalWires, List.foldl_cons, List.length_cons]
    change (evalWires gs _).length = _
    rw [ih]; simp; omega

private lemma gate_eval_ignore (g : Gate) (W1 W2 : List Bool) (w : Nat)
    (hlen : W1.length = W2.length)
    (hok : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hagree : ∀ k, k ≠ w → W1.getD k false = W2.getD k false)
    (hno : ∀ p, g.inputs[p]? = some w → w < W1.length → ¬ (p = 0 ∨ g.op ≠ GateOp.not)) :
    g.op.eval (g.inputs.map fun i => W1.getD i false) =
      g.op.eval (g.inputs.map fun i => W2.getD i false) := by
  have hget : ∀ (p a : Nat), g.inputs[p]? = some a → (p = 0 ∨ g.op ≠ GateOp.not) → W1.getD a false = W2.getD a false := by
    intro p a hp hcond
    by_cases hlt : a < W1.length
    · apply hagree a
      intro he; subst he; exact hno p hp hlt hcond
    · rw [List.getD_eq_default W1 false (n := a) (by omega), List.getD_eq_default W2 false (n := a) (by omega)]
  rcases hok with ⟨hop, hlenG⟩
  rcases g with ⟨op, ins⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl | rfl <;> rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
  · rfl
  · have ha := hget 0 a rfl (Or.inl rfl)
    simp [GateOp.eval] at ha ⊢; exact ha
  · have ha := hget 0 a rfl (Or.inl rfl)
    have hb := hget 1 b rfl (Or.inr (by simp))
    simp [GateOp.eval] at ha hb ⊢; rw [ha, hb]
  · simp at hlenG
  · rfl
  · have ha := hget 0 a rfl (Or.inl rfl)
    simp [GateOp.eval] at ha ⊢; exact ha
  · have ha := hget 0 a rfl (Or.inl rfl)
    have hb := hget 1 b rfl (Or.inr (by simp))
    simp [GateOp.eval] at ha hb ⊢; rw [ha, hb]
  · simp at hlenG
  · rfl
  · have ha := hget 0 a rfl (Or.inl rfl)
    simp [GateOp.eval] at ha ⊢; exact ha
  · have ha := hget 0 a rfl (Or.inl rfl)
    simp [GateOp.eval] at ha ⊢; exact ha
  · simp at hlenG

private lemma evalWires_ignore_R (gs : List Gate) (w : Nat) :
    ∀ (W1 W2 : List Bool),
      W1.length = W2.length →
      (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
      (∀ k p g, gs[k]? = some g → g.inputs[p]? = some w → w < W1.length + k → ¬ (p = 0 ∨ g.op ≠ GateOp.not)) →
      (∀ k, k ≠ w → W1.getD k false = W2.getD k false) →
      ∀ k, k ≠ w → (evalWires gs W1).getD k false = (evalWires gs W2).getD k false := by
  induction gs with
  | nil => intro W1 W2 _ _ _ h k hk; exact h k hk
  | cons g gs ih =>
    intro W1 W2 hlen hok hno hagree
    have hgeval := gate_eval_ignore g W1 W2 w hlen (hok g (by simp)) hagree
      (fun p hp hlt => hno 0 p g rfl hp (by omega))
    apply ih (W1 ++ [g.op.eval (g.inputs.map fun i => W1.getD i false)])
      (W2 ++ [g.op.eval (g.inputs.map fun i => W2.getD i false)])
    · simp [hlen]
    · exact fun g' hg' => hok g' (by simp [hg'])
    · intro k p g' hg' hp hlt
      have hlt' : w < W1.length + (k + 1) := by simp at hlt; omega
      exact hno (k + 1) p g' (by simpa using hg') hp hlt'
    · intro k hk
      rw [getD_snoc, getD_snoc, hlen]
      by_cases h1 : k < W2.length
      · rw [if_pos h1, if_pos h1]; exact hagree k hk
      · rw [if_neg h1, if_neg h1]
        by_cases h2 : k = W2.length
        · rw [if_pos h2, if_pos h2, hgeval]
        · rw [if_neg h2, if_neg h2]

private lemma main_proof (n : Nat) (f : (Fin n → Bool) → Bool) (C : Circuit) (t : Nat)
    (hess : ∀ i : Fin n, ∃ x : Fin n → Bool, f x ≠ f (Function.update x i (!x i)))
    (hfan : FanInTwo C)
    (hev : ∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x)
    (hnot : ∃ s : Finset Nat, s.card = t ∧ ∀ k ∈ s, ∃ g : Gate, C.gates[k]? = some g ∧ g.op = GateOp.not)
    (hsz : C.size = n - 1 + t)
    (R : Nat → Nat → Nat → Prop)
    (hR : ∀ k p j : Nat, R k p j ↔ ∃ g : Gate, C.gates[k]? = some g ∧ g.inputs[p]? = some j ∧ j < n + k ∧ (p = 0 ∨ g.op ≠ GateOp.not))
    (hlive : ∀ S : Set Nat, C.output ∈ S → (∀ k p j : Nat, n + k ∈ S → R k p j → j ∈ S) → ∀ k : Nat, k < C.size → n + k ∈ S) :
    ∀ j : Nat, j < n + C.size →
      (j = C.output → ∀ k p : Nat, ¬ R k p j) ∧
      (j ≠ C.output → ∃ k p : Nat, R k p j ∧ ∀ k' p' : Nat, R k' p' j → k' = k ∧ p' = p) := by
  classical
  obtain ⟨s, hscard, hs⟩ := hnot
  have hsSub : s ⊆ Finset.range C.size := by
    intro k hk
    obtain ⟨g, hg, _⟩ := hs k hk
    have hlt : k < C.gates.length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hg; cases hg
    exact Finset.mem_range.mpr hlt
  by_cases htot0 : n + C.size = 0
  · intro j hj; omega
  have houtLt : C.output < n + C.size := by
    by_contra hge
    by_cases hn0 : n = 0
    · subst hn0
      have hpos : 0 < C.size := by omega
      have hmem := hlive {C.output} (Set.mem_singleton C.output)
        (fun k p j hk hr => by
          simp only [Set.mem_singleton_iff] at hk
          obtain ⟨g, hg, _, _, _⟩ := (hR k p j).mp hr
          have hlt : k < C.size := by
            unfold Circuit.size; by_contra hkge; rw [List.getElem?_eq_none (by omega)] at hg; cases hg
          omega) 0 hpos
      simp at hmem; omega
    · let i0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn0⟩
      obtain ⟨x, hx⟩ := hess i0
      have h1 := hev x
      have h2 := hev (Function.update x i0 (!x i0))
      change (evalWires C.gates (List.ofFn x)).getD C.output false = f x at h1
      change (evalWires C.gates (List.ofFn (Function.update x i0 (!x i0)))).getD C.output false = f (Function.update x i0 (!x i0)) at h2
      have hl1 : (evalWires C.gates (List.ofFn x)).length = n + C.size := by
        rw [evalWires_length, List.length_ofFn]; rfl
      have hl2 : (evalWires C.gates (List.ofFn (Function.update x i0 (!x i0)))).length = n + C.size := by
        rw [evalWires_length, List.length_ofFn]; rfl
      rw [List.getD_eq_default _ _ (by omega)] at h1
      rw [List.getD_eq_default _ _ (by omega)] at h2
      rw [← h1, ← h2] at hx; exact hx rfl
  let W : Finset Nat := (Finset.range (n + C.size)).erase C.output
  have hWcard : W.card = n + C.size - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr houtLt), Finset.card_range]
  let E : Finset (Nat × Nat) :=
    (Finset.range C.size ×ˢ Finset.range 2).filter (fun kp => ∃ j, R kp.1 kp.2 j)
  have hRbounds : ∀ k p j, R k p j → (k, p) ∈ E := by
    intro k p j hr
    obtain ⟨g, hg, hp, hlt, _⟩ := (hR k p j).mp hr
    have hkLt : k < C.size := by
      unfold Circuit.size; by_contra hge; rw [List.getElem?_eq_none (by omega)] at hg; cases hg
    have hgMem : g ∈ C.gates := List.mem_of_getElem? hg
    have hplen : g.inputs.length ≤ 2 := (hfan g hgMem).2
    have hpLt : p < 2 := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hp; cases hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hkLt, Finset.mem_range.mpr hpLt⟩, ⟨j, hr⟩⟩
  have hRuniqJ : ∀ k p j1 j2, R k p j1 → R k p j2 → j1 = j2 := by
    intro k p j1 j2 h1 h2
    obtain ⟨g1, hg1, hp1, _, _⟩ := (hR k p j1).mp h1
    obtain ⟨g2, hg2, hp2, _, _⟩ := (hR k p j2).mp h2
    rw [hg1] at hg2; cases hg2
    rw [hp1] at hp2; cases hp2; rfl
  let φ : Nat × Nat → Nat := fun kp =>
    if h : ∃ j, R kp.1 kp.2 j then Classical.choose h else 0
  have hφSpec : ∀ kp ∈ E, R kp.1 kp.2 (φ kp) := by
    intro kp hkp
    have hex : ∃ j, R kp.1 kp.2 j := (Finset.mem_filter.mp hkp).2
    simp only [φ, dif_pos hex]
    exact Classical.choose_spec hex
  have hφEq : ∀ k p j, R k p j → φ (k, p) = j := by
    intro k p j hr
    have hkp := hRbounds k p j hr
    exact hRuniqJ k p (φ (k, p)) j (hφSpec (k, p) hkp) hr
  have hWsub : W ⊆ E.image φ := by
    intro j hjW
    have hjNe : j ≠ C.output := (Finset.mem_erase.mp hjW).1
    have hjLt : j < n + C.size := Finset.mem_range.mp (Finset.mem_erase.mp hjW).2
    have hex : ∃ k p, R k p j := by
      by_contra hnone
      push_neg at hnone
      by_cases hjn : j < n
      · let i0 : Fin n := ⟨j, hjn⟩
        obtain ⟨x, hx⟩ := hess i0
        have heq := evalWires_ignore_R C.gates j (List.ofFn x) (List.ofFn (Function.update x i0 (!x i0)))
          (by simp) hfan
          (fun k p g hg hp hlt hcond => by
            have hlt' : j < n + k := by simp at hlt; exact hlt
            exact hnone k p ((hR k p j).mpr ⟨g, hg, hp, hlt', hcond⟩))
          (fun k hk => by
            by_cases hkn : k < n
            · rw [getD_ofFn_lt _ false hkn, getD_ofFn_lt _ false hkn]
              rw [Function.update_of_ne (fun hEq => hk (congrArg Fin.val hEq))]
            · rw [getD_ofFn_ge _ false (j := k) (by omega), getD_ofFn_ge _ false (j := k) (by omega)])
          C.output (Ne.symm hjNe)
        change C.eval (List.ofFn x) = C.eval (List.ofFn (Function.update x i0 (!x i0))) at heq
        rw [hev, hev] at heq; exact hx heq
      · have hk0 : j - n < C.size := by omega
        have hmem := hlive {w : Nat | w ≠ j} (Ne.symm hjNe)
          (fun k p w _ hr => by intro he; subst he; exact hnone k p hr) (j - n) hk0
        have heq : n + (j - n) = j := by omega
        rw [heq] at hmem; exact hmem rfl
    obtain ⟨k, p, hr⟩ := hex
    exact Finset.mem_image.mpr ⟨(k, p), hRbounds k p j hr, hφEq k p j hr⟩
  have hEcard : E.card ≤ W.card := by
    have hEsum : E.card = ∑ k ∈ Finset.range C.size,
        ((Finset.range 2).filter (fun p => ∃ j, R k p j)).card := by
      have hbi : E = (Finset.range C.size).biUnion (fun k =>
          ((Finset.range 2).filter (fun p => ∃ j, R k p j)).image (fun p => (k, p))) := by
        ext ⟨k, p⟩
        simp only [E, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image]
        constructor
        · rintro ⟨⟨hk, hp⟩, hex⟩; exact ⟨k, hk, p, ⟨hp, hex⟩, rfl⟩
        · rintro ⟨k', hk', p', ⟨hp', hex⟩, hEq⟩
          cases hEq; exact ⟨⟨hk', hp'⟩, hex⟩
      rw [hbi, Finset.card_biUnion]
      · apply Finset.sum_congr rfl
        intro k _
        exact Finset.card_image_of_injective _ (fun a b h => by cases h; rfl)
      · intro a _ b _ hab
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hxa hxb
        obtain ⟨pa, _, rfl⟩ := Finset.mem_image.mp hxa
        obtain ⟨pb, _, hEq⟩ := Finset.mem_image.mp hxb
        cases hEq; exact hab rfl
    have hle1 : ∀ k ∈ s, ((Finset.range 2).filter (fun p => ∃ j, R k p j)).card ≤ 1 := by
      intro k hk
      obtain ⟨g, hg, hop⟩ := hs k hk
      have hsub : ((Finset.range 2).filter (fun p => ∃ j, R k p j)) ⊆ {0} := by
        intro p hp
        obtain ⟨_, j, hr⟩ := Finset.mem_filter.mp hp
        obtain ⟨g', hg', _, _, hcond⟩ := (hR k p j).mp hr
        rw [hg] at hg'; cases hg'
        rcases hcond with rfl | hne
        · simp
        · exact absurd hop hne
      exact (Finset.card_le_card hsub).trans (by simp)
    have hle2 : ∀ k ∈ Finset.range C.size, ((Finset.range 2).filter (fun p => ∃ j, R k p j)).card ≤ 2 := by
      intro k _
      exact (Finset.card_filter_le _ _).trans (by simp)
    have hsplitS : (∑ k ∈ Finset.range C.size, ((Finset.range 2).filter (fun p => ∃ j, R k p j)).card) =
        (∑ k ∈ s, ((Finset.range 2).filter (fun p => ∃ j, R k p j)).card) +
        (∑ k ∈ Finset.range C.size \ s, ((Finset.range 2).filter (fun p => ∃ j, R k p j)).card) :=
      (Finset.sum_sdiff hsSub).symm.trans (Nat.add_comm _ _)
    by_cases hn0 : n = 0
    · subst hn0
      have h0zero : ((Finset.range 2).filter (fun p => ∃ j, R 0 p j)).card = 0 := by
        apply Finset.card_eq_zero.mpr
        ext p; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨_, j, hr⟩
        obtain ⟨_, _, _, hlt, _⟩ := (hR 0 p j).mp hr
        omega
      have hszEqT : C.size = t := by omega
      have hsAll : s = Finset.range C.size :=
        Finset.eq_of_subset_of_card_le hsSub (by rw [Finset.card_range, hscard, hszEqT])
      have h0mem : 0 ∈ s := by rw [hsAll]; exact Finset.mem_range.mpr (by omega)
      have hsumS : (∑ k ∈ s, ((Finset.range 2).filter (fun p => ∃ j, R k p j)).card) ≤ s.card - 1 := by
        rw [← Finset.add_sum_erase _ _ h0mem, h0zero, Nat.zero_add]
        calc (∑ k ∈ s.erase 0, ((Finset.range 2).filter (fun p => ∃ j, R k p j)).card)
            ≤ ∑ _ ∈ s.erase 0, 1 := Finset.sum_le_sum fun k hk => hle1 k (Finset.mem_of_mem_erase hk)
          _ = (s.erase 0).card := by simp
          _ = s.card - 1 := Finset.card_erase_of_mem h0mem
      have hdiff0 : Finset.range C.size \ s = ∅ := by rw [hsAll]; simp
      rw [hEsum, hsplitS, hdiff0, Finset.sum_empty, Nat.add_zero]
      omega
    · have hsumS : (∑ k ∈ s, ((Finset.range 2).filter (fun p => ∃ j, R k p j)).card) ≤ s.card := by
        calc (∑ k ∈ s, ((Finset.range 2).filter (fun p => ∃ j, R k p j)).card)
            ≤ ∑ _ ∈ s, 1 := Finset.sum_le_sum hle1
          _ = s.card := by simp
      have hsumRest : (∑ k ∈ Finset.range C.size \ s, ((Finset.range 2).filter (fun p => ∃ j, R k p j)).card) ≤
          2 * (Finset.range C.size \ s).card := by
        calc (∑ k ∈ Finset.range C.size \ s, ((Finset.range 2).filter (fun p => ∃ j, R k p j)).card)
            ≤ ∑ _ ∈ Finset.range C.size \ s, 2 := Finset.sum_le_sum fun k hk => hle2 k (Finset.mem_sdiff.mp hk).1
          _ = 2 * (Finset.range C.size \ s).card := by simp [Nat.mul_comm]
      have hcardDiff : (Finset.range C.size \ s).card = C.size - s.card := by
        rw [Finset.card_sdiff_of_subset hsSub, Finset.card_range]
      rw [hEsum, hsplitS]
      omega
  have himgCardLe : (E.image φ).card ≤ E.card := Finset.card_image_le
  have hWleImg : W.card ≤ (E.image φ).card := Finset.card_le_card hWsub
  have himgEqW : E.image φ = W := (Finset.eq_of_subset_of_card_le hWsub (by omega)).symm
  have hEeqImg : (E.image φ).card = E.card := by omega
  have hφInj : Set.InjOn φ E := Finset.injOn_of_card_image_eq hEeqImg
  intro j hjLt
  constructor
  · intro hjOut k p hr
    have hmem : j ∈ E.image φ := Finset.mem_image.mpr ⟨(k, p), hRbounds k p j hr, hφEq k p j hr⟩
    rw [himgEqW, hjOut] at hmem
    exact (Finset.mem_erase.mp hmem).1 rfl
  · intro hjNe
    have hjW : j ∈ W := Finset.mem_erase.mpr ⟨hjNe, Finset.mem_range.mpr hjLt⟩
    rw [← himgEqW] at hjW
    obtain ⟨⟨k, p⟩, hkpE, hφkp⟩ := Finset.mem_image.mp hjW
    have hrkp : R k p j := hφkp ▸ hφSpec (k, p) hkpE
    refine ⟨k, p, hrkp, fun k' p' hr' => ?_⟩
    have hkp'E := hRbounds k' p' j hr'
    have hφkp' : φ (k', p') = j := hφEq k' p' j hr'
    have hEq := hφInj hkp'E hkpE (by rw [hφkp', hφkp])
    cases hEq; exact ⟨rfl, rfl⟩

end PEqualNP.Outside.L_meta_94765

theorem PEqualNP.Outside.L_meta_94765 :
    ∀ (n : ℕ) (f : (Fin n → Bool) → Bool) (C : PEqualNP.CircuitLowerBounds.Circuit) (t : ℕ), (∀ i : Fin n, ∃ x : Fin n → Bool, f x ≠ f (Function.update x i (!x i))) → PEqualNP.MetaComplexity.FanInTwo C → (∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x) → (∃ s : Finset ℕ, s.card = t ∧ ∀ k ∈ s, ∃ g : PEqualNP.CircuitLowerBounds.Gate, C.gates[k]? = some g ∧ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) → C.size = n - 1 + t → ∀ R : ℕ → ℕ → ℕ → Prop, (∀ k p j : ℕ, R k p j ↔ ∃ g : PEqualNP.CircuitLowerBounds.Gate, C.gates[k]? = some g ∧ g.inputs[p]? = some j ∧ j < n + k ∧ (p = 0 ∨ g.op ≠ PEqualNP.CircuitLowerBounds.GateOp.not)) → (∀ S : Set ℕ, C.output ∈ S → (∀ k p j : ℕ, n + k ∈ S → R k p j → j ∈ S) → ∀ k : ℕ, k < C.size → n + k ∈ S) → ∀ j : ℕ, j < n + C.size → (j = C.output → ∀ k p : ℕ, ¬ R k p j) ∧ (j ≠ C.output → ∃ k p : ℕ, R k p j ∧ ∀ k' p' : ℕ, R k' p' j → k' = k ∧ p' = p) :=
  PEqualNP.Outside.L_meta_94765.main_proof

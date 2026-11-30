import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_96508__k7

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def T : Nat := 22685492237256839688846783898275108191
private def f (x : Fin 7 → Bool) : Bool := T.testBit (tableIndex x)

private def witC : Circuit :=
  ⟨[⟨GateOp.or, [5, 6]⟩,
    ⟨GateOp.and, [1, 7]⟩,
    ⟨GateOp.or, [0, 8]⟩,
    ⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.or, [2, 10]⟩,
    ⟨GateOp.and, [9, 11]⟩,
    ⟨GateOp.not, [12]⟩], 13⟩

private lemma witC_fanIn : FanInTwo witC := by
  intro g hg
  simp only [witC, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

private lemma witC_size : witC.size ≤ 7 := by decide

private lemma vec7 (x : Fin 7 → Bool) : x = ![x 0, x 1, x 2, x 3, x 4, x 5, x 6] := by
  funext i; fin_cases i <;> rfl

private lemma witC_eval_bits :
    ∀ a0 a1 a2 a3 a4 a5 a6 : Bool,
      witC.eval (List.ofFn ![a0, a1, a2, a3, a4, a5, a6]) = f ![a0, a1, a2, a3, a4, a5, a6] := by
  decide

private lemma witC_eval : ∀ x : Fin 7 → Bool, witC.eval (List.ofFn x) = f x := by
  intro x
  rw [vec7 x]
  exact witC_eval_bits (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)

private def evalWires (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

private def gateDep (L : List (Finset (Fin 7))) (g : Gate) : Finset (Fin 7) :=
  match g.op, g.inputs with
  | GateOp.not, a :: _ => L.getD a ∅
  | GateOp.not, [] => ∅
  | GateOp.and, [a, b] => L.getD a ∅ ∪ L.getD b ∅
  | GateOp.and, [a] => L.getD a ∅
  | GateOp.or, [a, b] => L.getD a ∅ ∪ L.getD b ∅
  | GateOp.or, [a] => L.getD a ∅
  | _, _ => ∅

private def depWires (gs : List Gate) (L : List (Finset (Fin 7))) : List (Finset (Fin 7)) :=
  gs.foldl (fun acc g => acc ++ [gateDep acc g]) L

private def initDep : List (Finset (Fin 7)) := List.ofFn fun i : Fin 7 => {i}

private def isBin (g : Gate) : Bool :=
  match g.op, g.inputs with
  | GateOp.and, [_, _] => true
  | GateOp.or, [_, _] => true
  | _, _ => false

private def isNot (g : Gate) : Bool :=
  match g.op with
  | GateOp.not => true
  | _ => false

private def isOk (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

private def countBin : List Gate → Nat
  | [] => 0
  | g :: gs => (if isBin g then 1 else 0) + countBin gs

private def countNot : List Gate → Nat
  | [] => 0
  | g :: gs => (if isNot g then 1 else 0) + countNot gs

private lemma countBin_add_countNot (gs : List Gate) :
    countBin gs + countNot gs ≤ gs.length := by
  induction gs with
  | nil => simp [countBin, countNot]
  | cons g gs ih =>
    simp only [countBin, countNot, List.length_cons]
    have hdisj : ¬ (isBin g = true ∧ isNot g = true) := by
      rcases g with ⟨op, ins⟩
      cases op <;> simp [isBin, isNot]
    cases hb : isBin g <;> cases hn : isNot g <;> simp_all <;> omega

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

private def DepOnly (S : Finset (Fin 7)) (u : (Fin 7 → Bool) → Bool) : Prop :=
  ∀ x y : Fin 7 → Bool, (∀ i ∈ S, x i = y i) → u x = u y

private lemma eval_gateDep_depOnly (gs : List Gate) :
    ∀ (L : List (Finset (Fin 7))) (W : (Fin 7 → Bool) → List Bool),
      (∀ x, (W x).length = L.length) →
      (∀ g ∈ gs, isOk g) →
      (∀ j, DepOnly (L.getD j ∅) (fun x => (W x).getD j false)) →
      ∀ j, DepOnly ((depWires gs L).getD j ∅) (fun x => (evalWires gs (W x)).getD j false) := by
  induction gs with
  | nil => intro L W _ _ hD j; exact hD j
  | cons g gs ih =>
    intro L W hlen hok hD
    have hg := hok g (by simp)
    have hgs : ∀ g' ∈ gs, isOk g' := fun g' hg' => hok g' (by simp [hg'])
    apply ih (L ++ [gateDep L g])
      (fun x => W x ++ [g.op.eval (g.inputs.map fun i => (W x).getD i false)])
    · intro x; simp [hlen x]
    · exact hgs
    · intro j x y hxy
      dsimp only
      rw [getD_snoc, getD_snoc, hlen x, hlen y]
      by_cases hj1 : j < L.length
      · rw [if_pos hj1, if_pos hj1]
        rw [getD_snoc, if_pos hj1] at hxy
        exact hD j x y hxy
      · rw [if_neg hj1, if_neg hj1]
        by_cases hj2 : j = L.length
        · rw [if_pos hj2, if_pos hj2]
          rw [getD_snoc, if_neg hj1, if_pos hj2] at hxy
          rcases hg with ⟨hop, hlenG⟩
          rcases g with ⟨op, ins⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
          rcases hop with rfl | rfl | rfl <;>
            rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
          · rfl
          · simp only [gateDep] at hxy
            have ha := hD a x y hxy
            simp [GateOp.eval] at ha ⊢; exact ha
          · simp only [gateDep] at hxy
            have ha := hD a x y (fun i hi => hxy i (Finset.mem_union_left _ hi))
            have hb := hD b x y (fun i hi => hxy i (Finset.mem_union_right _ hi))
            simp [GateOp.eval] at ha hb ⊢; rw [ha, hb]
          · simp at hlenG
          · rfl
          · simp only [gateDep] at hxy
            have ha := hD a x y hxy
            simp [GateOp.eval] at ha ⊢; exact ha
          · simp only [gateDep] at hxy
            have ha := hD a x y (fun i hi => hxy i (Finset.mem_union_left _ hi))
            have hb := hD b x y (fun i hi => hxy i (Finset.mem_union_right _ hi))
            simp [GateOp.eval] at ha hb ⊢; rw [ha, hb]
          · simp at hlenG
          · rfl
          · simp only [gateDep] at hxy
            have ha := hD a x y hxy
            simp [GateOp.eval] at ha ⊢; exact ha
          · simp only [gateDep] at hxy
            have ha := hD a x y hxy
            simp [GateOp.eval] at ha ⊢; exact ha
          · simp at hlenG
        · rw [if_neg hj2, if_neg hj2]

private lemma noNot_monotone (gs : List Gate) :
    ∀ (W : (Fin 7 → Bool) → List Bool),
      (∀ g ∈ gs, isOk g ∧ isNot g = false) →
      (∀ x y : Fin 7 → Bool, (∀ i, x i = true → y i = true) →
        (W x).length = (W y).length ∧ ∀ j, (W x).getD j false = true → (W y).getD j false = true) →
      ∀ x y : Fin 7 → Bool, (∀ i, x i = true → y i = true) →
        ∀ j, (evalWires gs (W x)).getD j false = true → (evalWires gs (W y)).getD j false = true := by
  induction gs with
  | nil => intro W _ hM x y hxy j h; exact (hM x y hxy).2 j h
  | cons g gs ih =>
    intro W hok hM
    have hg := hok g (by simp)
    apply ih (fun x => W x ++ [g.op.eval (g.inputs.map fun i => (W x).getD i false)])
    · exact fun g' hg' => hok g' (by simp [hg'])
    · intro x y hxy
      obtain ⟨hl, hm⟩ := hM x y hxy
      refine ⟨by simp [hl], ?_⟩
      intro j hj
      rw [getD_snoc] at hj ⊢
      rw [hl] at hj
      by_cases h1 : j < (W y).length
      · rw [if_pos h1] at hj ⊢; exact hm j hj
      · rw [if_neg h1] at hj ⊢
        by_cases h2 : j = (W y).length
        · rw [if_pos h2] at hj ⊢
          rcases hg with ⟨⟨hop, _⟩, hnn⟩
          rcases g with ⟨op, ins⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
          rcases hop with rfl | rfl | rfl
          · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq, forall_exists_index,
              and_imp, forall_apply_eq_imp_iff₂] at hj ⊢
            intro a ha; exact hm a (hj a ha)
          · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq] at hj ⊢
            obtain ⟨_, ⟨a, ha, rfl⟩, hval⟩ := hj
            exact ⟨_, ⟨a, ha, rfl⟩, hm a hval⟩
          · simp [isNot] at hnn
        · rw [if_neg h2] at hj; cases hj

private def GoodCol (L : List (Finset (Fin 7))) (col : Fin 7 → Fin 7) : Prop :=
  ∀ j, ∀ u ∈ L.getD j ∅, ∀ v ∈ L.getD j ∅, col u = col v

private lemma recolor_card (col : Fin 7 → Fin 7) (ca cb : Fin 7) :
    (Finset.univ.image col).card ≤
      (Finset.univ.image (fun i => if col i = cb then ca else col i)).card + 1 := by
  let col' : Fin 7 → Fin 7 := fun i => if col i = cb then ca else col i
  have hsub : Finset.univ.image col ⊆ insert cb (Finset.univ.image col') := by
    intro c hc
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
    by_cases h : col i = cb
    · exact Finset.mem_insert.mpr (Or.inl h)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by simp [col', h]⟩))
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

private lemma goodCol_snoc {L : List (Finset (Fin 7))} {S : Finset (Fin 7)} {col : Fin 7 → Fin 7}
    (hL : GoodCol L col) (hS : ∀ u ∈ S, ∀ v ∈ S, col u = col v) :
    GoodCol (L ++ [S]) col := by
  intro j u hu v hv
  rw [getD_snoc] at hu hv
  by_cases h1 : j < L.length
  · rw [if_pos h1] at hu hv; exact hL j u hu v hv
  · rw [if_neg h1] at hu hv
    by_cases h2 : j = L.length
    · rw [if_pos h2] at hu hv; exact hS u hu v hv
    · rw [if_neg h2] at hu; simp at hu

private lemma goodCol_step_same {L : List (Finset (Fin 7))} {col : Fin 7 → Fin 7} {g : Gate}
    (hL : GoodCol L col) (hb : isBin g = false) : GoodCol (L ++ [gateDep L g]) col := by
  apply goodCol_snoc hL
  rcases g with ⟨op, ins⟩
  cases op <;> rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> simp [isBin, gateDep] at hb ⊢
  · exact hL a
  · exact hL a
  · exact hL a
  · exact hL a
  · exact hL a

private lemma coloring_bound (gs : List Gate) :
    ∀ (L : List (Finset (Fin 7))) (col : Fin 7 → Fin 7),
      GoodCol L col →
      ∃ col' : Fin 7 → Fin 7,
        GoodCol (depWires gs L) col' ∧
        (Finset.univ.image col).card ≤ (Finset.univ.image col').card + countBin gs := by
  induction gs with
  | nil =>
    intro L col hL
    exact ⟨col, hL, by simp [countBin]⟩
  | cons g gs ih =>
    intro L col hL
    cases hbin : isBin g
    · have hgood1 := goodCol_step_same hL hbin
      obtain ⟨col', hgc', hbd'⟩ := ih _ col hgood1
      refine ⟨col', hgc', ?_⟩
      simp only [countBin, hbin, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact hbd'
    · rcases g with ⟨op, ins⟩
      have hcases : (op = GateOp.and ∨ op = GateOp.or) ∧ ∃ a b, ins = [a, b] := by
        cases op <;> rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> simp [isBin] at hbin ⊢
      obtain ⟨hop, a, b, rfl⟩ := hcases
      have hdep_eq : gateDep L ⟨op, [a, b]⟩ = L.getD a ∅ ∪ L.getD b ∅ := by
        rcases hop with rfl | rfl <;> rfl
      by_cases hneA : (L.getD a ∅).Nonempty
      · by_cases hneB : (L.getD b ∅).Nonempty
        · obtain ⟨ua, hua⟩ := hneA
          obtain ⟨ub, hub⟩ := hneB
          let col1 : Fin 7 → Fin 7 := fun i => if col i = col ub then col ua else col i
          have hL1 : GoodCol L col1 := by
            intro j u hu v hv; simp [col1, hL j u hu v hv]
          have hU1 : ∀ u ∈ L.getD a ∅ ∪ L.getD b ∅, ∀ v ∈ L.getD a ∅ ∪ L.getD b ∅, col1 u = col1 v := by
            have hval : ∀ u ∈ L.getD a ∅ ∪ L.getD b ∅, col1 u = col ua := by
              intro u hu
              rcases Finset.mem_union.mp hu with ha | hb
              · have := hL a u ha ua hua; simp [col1, this]
              · have := hL b u hb ub hub; simp [col1, this]
            intro u hu v hv; rw [hval u hu, hval v hv]
          have hgood1 : GoodCol (L ++ [gateDep L ⟨op, [a, b]⟩]) col1 := by
            rw [hdep_eq]; exact goodCol_snoc hL1 hU1
          obtain ⟨col', hgc', hbd'⟩ := ih _ col1 hgood1
          have hrc : (Finset.univ.image col).card ≤ (Finset.univ.image col1).card + 1 :=
            recolor_card col (col ua) (col ub)
          refine ⟨col', hgc', ?_⟩
          simp only [countBin, hbin, ↓reduceIte]; omega
        · have hBe : L.getD b ∅ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hneB
          have hgood1 : GoodCol (L ++ [gateDep L ⟨op, [a, b]⟩]) col := by
            rw [hdep_eq, hBe, Finset.union_empty]; exact goodCol_snoc hL (hL a)
          obtain ⟨col', hgc', hbd'⟩ := ih _ col hgood1
          refine ⟨col', hgc', ?_⟩
          simp only [countBin, hbin, ↓reduceIte]; omega
      · have hAe : L.getD a ∅ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hneA
        have hgood1 : GoodCol (L ++ [gateDep L ⟨op, [a, b]⟩]) col := by
          rw [hdep_eq, hAe, Finset.empty_union]; exact goodCol_snoc hL (hL b)
        obtain ⟨col', hgc', hbd'⟩ := ih _ col hgood1
        refine ⟨col', hgc', ?_⟩
        simp only [countBin, hbin, ↓reduceIte]; omega

private def bits7 (m : Nat) : Fin 7 → Bool := fun i => Nat.testBit m i.val

private def negFlipRow : Fin 7 → Nat := ![4, 36, 1, 1, 1, 6, 6]

private lemma f_negFlip :
    ∀ i : Fin 7,
      bits7 (negFlipRow i) i = false ∧
      f (bits7 (negFlipRow i)) = true ∧
      f (Function.update (bits7 (negFlipRow i)) i true) = false := by
  decide

private lemma lower7 (t : Nat) (h : HasCircuitSize 7 f t) : 7 ≤ t := by
  obtain ⟨C, hfan, hsz, hev⟩ := h
  have hok : ∀ g ∈ C.gates, isOk g := hfan
  have hinitLen : ∀ x : Fin 7 → Bool, (List.ofFn x).length = initDep.length := by
    intro x; simp [initDep]
  have hdepOut : DepOnly ((depWires C.gates initDep).getD C.output ∅) f := by
    have h1 := eval_gateDep_depOnly C.gates initDep (fun x => List.ofFn x) hinitLen hok
      (fun j x y hxy => by
        dsimp only
        by_cases hj : j < 7
        · rw [getD_ofFn_lt x false hj, getD_ofFn_lt y false hj]
          unfold initDep at hxy
          rw [getD_ofFn_lt (fun i : Fin 7 => ({i} : Finset (Fin 7))) ∅ hj] at hxy
          exact hxy ⟨j, hj⟩ (by simp)
        · rw [getD_ofFn_ge x false (j := j) (by omega), getD_ofFn_ge y false (j := j) (by omega)])
      C.output
    have h2 : (fun x : Fin 7 → Bool => (evalWires C.gates (List.ofFn x)).getD C.output false) = f := by
      funext x; exact hev x
    rwa [h2] at h1
  have houtUniv : (depWires C.gates initDep).getD C.output ∅ = Finset.univ := by
    ext i; simp only [Finset.mem_univ, iff_true]
    by_contra hni
    obtain ⟨_, hf0, hf1⟩ := f_negFlip i
    have heq := hdepOut (bits7 (negFlipRow i)) (Function.update (bits7 (negFlipRow i)) i true)
      (fun k hk => by rw [Function.update_of_ne (fun (he : k = i) => by subst he; exact hni hk)])
    rw [hf0, hf1] at heq; cases heq
  have hnotPos : 1 ≤ countNot C.gates := by
    by_contra h0
    have hallNN : ∀ g ∈ C.gates, isOk g ∧ isNot g = false := by
      have hcz : countNot C.gates = 0 := by omega
      have haux : ∀ gs : List Gate, countNot gs = 0 → ∀ g ∈ gs, isNot g = false := by
        intro gs hgs; induction gs with
        | nil => intro g hg; simp at hg
        | cons g0 gs ih =>
          simp only [countNot] at hgs
          intro g' hg'
          rcases List.mem_cons.mp hg' with rfl | hg'
          · cases h : isNot g' <;> simp_all
          · exact ih (by cases isNot g0 <;> simp_all) g' hg'
      exact fun g hg => ⟨hok g hg, haux C.gates hcz g hg⟩
    obtain ⟨_, hfx, hfy⟩ := f_negFlip 0
    have hxy : ∀ i : Fin 7, bits7 (negFlipRow 0) i = true → Function.update (bits7 (negFlipRow 0)) 0 true i = true := by
      intro i hi
      by_cases h0i : i = 0
      · subst h0i; simp
      · rwa [Function.update_of_ne h0i]
    have hm := noNot_monotone C.gates (fun x => List.ofFn x) hallNN (fun a b hab => by
      refine ⟨by simp, fun j hj => ?_⟩
      by_cases hj7 : j < 7
      · rw [getD_ofFn_lt a false hj7] at hj
        rw [getD_ofFn_lt b false hj7]
        exact hab ⟨j, hj7⟩ hj
      · rw [getD_ofFn_ge a false (by omega)] at hj; cases hj) _ _ hxy C.output
    have hfx' : (evalWires C.gates (List.ofFn (bits7 (negFlipRow 0)))).getD C.output false = true := by
      change C.eval (List.ofFn (bits7 (negFlipRow 0))) = true; rw [hev]; exact hfx
    have hfy' : (evalWires C.gates (List.ofFn (Function.update (bits7 (negFlipRow 0)) 0 true))).getD C.output false = true :=
      hm hfx'
    change C.eval (List.ofFn (Function.update (bits7 (negFlipRow 0)) 0 true)) = true at hfy'
    rw [hev] at hfy'; rw [hfy'] at hfy; cases hfy
  have hinitCol : GoodCol initDep id := by
    intro j u hu v hv
    unfold initDep at hu hv
    by_cases hj : j < 7
    · rw [getD_ofFn_lt (fun i : Fin 7 => ({i} : Finset (Fin 7))) ∅ hj] at hu hv
      simp only [Finset.mem_singleton] at hu hv
      rw [hu, hv]
    · rw [getD_ofFn_ge (fun i : Fin 7 => ({i} : Finset (Fin 7))) ∅ (j := j) (by omega)] at hu
      simp at hu
  obtain ⟨col', hgc', hbd'⟩ := coloring_bound C.gates initDep id hinitCol
  have hcolCard1 : (Finset.univ.image col').card = 1 := by
    have hconst : ∀ i : Fin 7, col' i = col' 0 := fun i =>
      hgc' C.output i (by rw [houtUniv]; exact Finset.mem_univ _) 0 (by rw [houtUniv]; exact Finset.mem_univ _)
    have himg : Finset.univ.image col' = {col' 0} := by
      ext c; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩; exact hconst i
      · rintro rfl; exact ⟨0, rfl⟩
    rw [himg]; simp
  have hinitCard : (Finset.univ.image (id : Fin 7 → Fin 7)).card = 7 := by decide
  have hsum := countBin_add_countNot C.gates
  unfold Circuit.size at hsz
  omega

end PEqualNP.Outside.V_meta_96508__k7

theorem PEqualNP.Outside.V_meta_96508__k7 :
    PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22685492237256839688846783898275108191 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
    ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22685492237256839688846783898275108191 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t :=
  ⟨⟨PEqualNP.Outside.V_meta_96508__k7.witC,
    PEqualNP.Outside.V_meta_96508__k7.witC_fanIn,
    PEqualNP.Outside.V_meta_96508__k7.witC_size,
    PEqualNP.Outside.V_meta_96508__k7.witC_eval⟩,
   PEqualNP.Outside.V_meta_96508__k7.lower7⟩

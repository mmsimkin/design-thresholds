module

public import DesignThresholds.SignedProjection

@[expose] public section

/-! Elimination on old vertex subsets for ordinary integer fillings in §4. -/
namespace DesignThresholds.Template.Signed
variable {V : Type*} [DecidableEq V] {O W C K T : Finset V}

private theorem split_old (dis : Disjoint O W) (hc : C ⊆ O) (hk : K ⊆ W) : (C ∪ K) ∩ O = C := by
  ext x
  constructor
  · rintro h
    obtain ⟨xCK,xO⟩ := Finset.mem_inter.mp h
    exact (Finset.mem_union.mp xCK).resolve_right (fun xK => Finset.disjoint_left.mp dis xO (hk xK))
  · intro xC
    exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ xC,hc xC⟩

private theorem split_fresh (dis : Disjoint O W) (hc : C ⊆ O) (hk : K ⊆ W) : (C ∪ K) \ O = K := by
  ext x
  constructor
  · intro h
    obtain ⟨xCK,xO⟩ := Finset.mem_sdiff.mp h
    exact (Finset.mem_union.mp xCK).resolve_left (fun xC => xO (hc xC))
  · intro xK
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ xK,fun xO => Finset.disjoint_left.mp dis xO (hk xK)⟩

private theorem fresh_subset (ht : T ⊆ O ∪ W) : T \ O ⊆ W := by
  intro x hx
  obtain ⟨xT,nO⟩ := Finset.mem_sdiff.mp hx
  exact (Finset.mem_union.mp (ht xT)).resolve_left nO

private theorem reassemble (eq : T ∩ O = C) : C ∪ (T \ O) = T := by
  rw [← eq,Finset.union_comm,Finset.sdiff_union_inter]

private theorem split_size (dis : Disjoint O W) (hc : C ⊆ O) (hk : K ⊆ W) :
    (C ∪ K).card = C.card+K.card :=
  Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right hk (Finset.disjoint_of_subset_left hc dis))

/-- A projection through C and J is a projection in the fresh vertex set
after all nonzero rows with strictly larger old part have been eliminated. -/
theorem project_fiber (O W C J : Finset V) (b : ℕ) (x : Weights V) (dis : Disjoint O W)
    (hc : C ⊆ O) (hj : J ⊆ W) (cb : C.card ≤ b)
    (vanish : ∀ T ∈ (O ∪ W).powersetCard b, C ⊂ T ∩ O → x T = 0) :
    project (O ∪ W) b x (C ∪ J) = project W (b-C.card) (fun K => x (C ∪ K)) J := by
  classical
  have split {T : Finset V} (ht : T ∈ star ((O ∪ W).powersetCard b) (C ∪ J)) (nz : x T ≠ 0) : T ∩ O = C := by
    obtain ⟨rank,inc⟩ := Finset.mem_filter.mp ht
    have sub : C ⊆ T ∩ O := Finset.subset_inter ((Finset.subset_union_left).trans inc) hc
    exact (not_imp_comm.mp (fun ne => vanish T rank (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩)) nz).symm
  unfold project
  apply Finset.sum_bij_ne_zero (fun T _ _ => T \ O)
  · intro T ht nz
    have eq := split ht nz
    obtain ⟨hT,sub⟩ := Finset.mem_filter.mp ht
    obtain ⟨inside,size⟩ := Finset.mem_powersetCard.mp hT
    have card := Finset.card_sdiff_add_card_inter T O
    rw [eq,size] at card
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨fresh_subset inside,by omega⟩,?_⟩
    intro v hv
    exact Finset.mem_sdiff.mpr ⟨sub (Finset.mem_union_right _ hv),fun ho => Finset.disjoint_left.mp dis ho (hj hv)⟩
  · intro T ht nt T' ht' nt' eq
    rw [← reassemble (split ht nt),← reassemble (split ht' nt'),eq]
  · intro K hK nz
    obtain ⟨hK,sub⟩ := Finset.mem_filter.mp hK
    obtain ⟨inside,size⟩ := Finset.mem_powersetCard.mp hK
    refine ⟨C ∪ K,Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.union_subset_union hc inside,?_⟩,
      Finset.union_subset_union (Finset.Subset.refl C) sub⟩,nz,split_fresh dis hc inside⟩
    rw [split_size dis hc inside,size]
    omega
  · intro T ht nz
    rw [reassemble (split ht nz)]

/-- The exact ordinary inclusion-lattice input on a fresh vertex universe.
Only positive right rank uses the external Wilson theorem. -/
def WilsonAt (W : Finset V) (a b : ℕ) : Prop :=
  ∀ y : Weights V, Divisible W a b y → ∃ z : Weights V,
    ∀ K ∈ W.powersetCard b, project W a z K = y K

theorem wilson_zero (W : Finset V) (a : ℕ) (enough : a ≤ W.card) : WilsonAt W a 0 := by
  classical
  obtain ⟨B,sub,sz⟩ := Finset.exists_subset_card_eq enough
  intro y _
  let z (T : Finset V) := if T = B then y ∅ else 0
  refine ⟨z,?_⟩
  intro K hK
  have eq := Finset.card_eq_zero.mp (Finset.mem_powersetCard.mp hK).2
  rw [eq,project_eq_sum]
  simp [z,Finset.sum_ite_eq',Finset.mem_powersetCard,sub,sz]

private theorem fiber_divisible (O W C : Finset V) (a b : ℕ) (x : Weights V) (dis : Disjoint O W)
    (hc : C ⊆ O) (cb : C.card ≤ b) (hx : Divisible (O ∪ W) a b x)
    (vanish : ∀ T ∈ (O ∪ W).powersetCard b, C ⊂ T ∩ O → x T = 0) :
    Divisible W (a-C.card) (b-C.card) (fun K => x (C ∪ K)) := by
  intro J sub size
  have sz := split_size dis hc sub
  have h := hx (C ∪ J) (Finset.union_subset_union hc sub) (by omega)
  rw [project_fiber O W C J b x dis hc sub cb vanish,sz] at h
  simpa only [Nat.sub_sub] using h

private def lift (O C : Finset V) (z : Weights V) : Weights V :=
  fun T => if T ∩ O = C then z (T \ O) else 0

private theorem lift_off (O W C : Finset V) (a : ℕ) (z : Weights V)
    {T : Finset V} (off : ¬ T ∩ O ⊆ C) : project (O ∪ W) a (lift O C z) T = 0 := by
  apply Finset.sum_eq_zero
  intro B hB
  have inkl : T ∩ O ⊆ B ∩ O := Finset.inter_subset_inter_right (Finset.mem_filter.mp hB).2
  exact ite_eq_right (fun eq : B ∩ O = C => off (eq ▸ inkl))

private theorem lift_fiber (O W C J : Finset V) (a : ℕ) (z : Weights V) (dis : Disjoint O W)
    (hc : C ⊆ O) (hj : J ⊆ W) (ca : C.card ≤ a) :
    project (O ∪ W) a (lift O C z) (C ∪ J) = project W (a-C.card) z J := by
  rw [project_fiber O W C J a (lift O C z) dis hc hj ca (fun T _ big => ite_eq_right (Finset.ssubset_iff_subset_ne.mp big).2.symm)]
  apply Finset.sum_congr rfl
  intro K hK
  have hk := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hK).1).1
  simp [lift,split_old dis hc hk,split_fresh dis hc hk]

/-- Elimination invariant: every old part of a nonzero residual row belongs to
the downward-closed set todo. Removing one maximal member preserves this
invariant, and no block created by the elimination leaves the initial downset. -/
private theorem eliminate (O W : Finset V) {a b : ℕ} (dis : Disjoint O W) (ab : b ≤ a)
    (todo : Finset (Finset V)) (wilson : ∀ C ∈ todo, WilsonAt W (a-C.card) (b-C.card))
    (down : ∀ C ∈ todo, ∀ D ⊆ C, D ∈ todo) (size : ∀ C ∈ todo, C ⊆ O ∧ C.card ≤ b)
    (x : Weights V) (hx : Divisible (O ∪ W) a b x)
    (supported : ∀ T ∈ (O ∪ W).powersetCard b, x T ≠ 0 → T ∩ O ∈ todo) :
    ∃ blocks : Weights V, (∀ T ∈ (O ∪ W).powersetCard b, project (O ∪ W) a blocks T = x T) ∧
      ∀ B ∈ (O ∪ W).powersetCard a, blocks B ≠ 0 → B ∩ O ∈ todo := by
  classical
  induction todo using Finset.strongInductionOn generalizing x
  rename_i todo ih
  by_cases nonempty : todo.Nonempty
  · obtain ⟨C,hC,maximal⟩ := todo.exists_max_image Finset.card nonempty
    obtain ⟨hc,cb⟩ := size C hC
    have vanish (T : Finset V) (hT : T ∈ (O ∪ W).powersetCard b) (big : C ⊂ T ∩ O) : x T = 0 := by
      by_contra nz
      exact (not_lt_of_ge (maximal _ (supported T hT nz))) (Finset.card_lt_card big)
    obtain ⟨z,fill⟩ := wilson C hC (fun K => x (C ∪ K)) (fiber_divisible O W C a b x dis hc cb hx vanish)
    let v := lift O C z
    let y (T : Finset V) := x T - project (O ∪ W) a v T
    have removed (T : Finset V) (ht : T ∈ (O ∪ W).powersetCard b) (eq : T ∩ O = C) : y T = 0 := by
      have ⟨sub,sz⟩ := Finset.mem_powersetCard.mp ht
      have hk := fresh_subset sub
      have card := Finset.card_sdiff_add_card_inter T O
      rw [eq,sz] at card
      have hk' : T \ O ∈ W.powersetCard (b-C.card) := Finset.mem_powersetCard.mpr ⟨hk,by omega⟩
      have val := (lift_fiber O W C (T \ O) a z dis hc hk (cb.trans ab)).trans (fill _ hk')
      rw [reassemble eq] at val
      exact sub_eq_zero.mpr val.symm
    have retain (T : Finset V) (ht : T ∈ (O ∪ W).powersetCard b) (nz : y T ≠ 0) : T ∩ O ∈ todo.erase C := by
      refine Finset.mem_erase.mpr ⟨fun eq => nz (removed T ht eq),?_⟩
      by_cases sub : T ∩ O ⊆ C
      · exact down C hC _ sub
      · exact supported T ht (by simpa [y,v,lift_off O W C a z sub] using nz)
    have down' (D : Finset V) (hd : D ∈ todo.erase C) (J : Finset V) (hj : J ⊆ D) : J ∈ todo.erase C := by
      obtain ⟨ne,hD⟩ := Finset.mem_erase.mp hd
      refine Finset.mem_erase.mpr ⟨?_,down D hD J hj⟩
      rintro rfl
      exact ne (Finset.eq_of_subset_of_card_le hj (maximal D hD)).symm
    obtain ⟨rest,boundary,supp⟩ := ih (todo.erase C) (Finset.erase_ssubset hC)
      (fun D hD => wilson D (Finset.mem_erase.mp hD).2) down'
      (fun D hD => size D (Finset.mem_erase.mp hD).2) y (hx.sub_boundary v) retain
    refine ⟨fun T => rest T + v T,?_,?_⟩
    · intro T hT
      rw [project_add,boundary T hT,show y T = x T-project (O ∪ W) a v T from rfl,sub_add_cancel]
    · intro B hB nz
      by_cases eq : B ∩ O = C
      · exact eq ▸ hC
      · have nr : rest B ≠ 0 := by simpa [v,lift,eq] using nz
        exact (Finset.mem_erase.mp (supp B hB nr)).2
  · refine ⟨fun _ => 0,?_,fun _ _ nz => (nz rfl).elim⟩
    intro T hT
    have zero : x T = 0 := by
      by_contra nz
      exact nonempty ⟨_,supported T hT nz⟩
    simp [project,zero]

/-- The external ordinary lattice theorem, uniform in the finite set of
vertices at fixed ranks. The rank-zero case is proved above. -/
def WilsonInput (V : Type*) [DecidableEq V] : Prop :=
  ∀ a b : ℕ, 0 < b → b < a → ∃ N : ℕ, ∀ W : Finset V, N ≤ W.card → WilsonAt W a b

theorem wilson_threshold (wilson : WilsonInput V) {a b : ℕ} (ab : b < a) :
    ∃ N : ℕ, ∀ W : Finset V, N ≤ W.card → ∀ c ≤ b, WilsonAt W (a-c) (b-c) := by
  classical
  have thresholds (c : Fin (b+1)) : ∃ N : ℕ, ∀ W : Finset V, N ≤ W.card → WilsonAt W (a-c) (b-c) := by
    by_cases cb : c.val = b
    · refine ⟨a,?_⟩
      intro W big
      rw [cb,Nat.sub_self]
      exact wilson_zero W _ ((Nat.sub_le _ _).trans big)
    · have cap := c.isLt
      exact wilson _ _ (by omega) (by omega)
  choose N works using thresholds
  refine ⟨Finset.univ.sup N,?_⟩
  intro W big c cb
  let i : Fin (b+1) := ⟨c,by omega⟩
  exact works i W ((Finset.le_sup (s := Finset.univ) (f := N) (Finset.mem_univ i)).trans big)

/-- Extend data on an old universe by zero outside that universe. -/
def extend (O : Finset V) (x : Weights V) : Weights V := fun T => if T ⊆ O then x T else 0

theorem project_extend (O U : Finset V) (inc : O ⊆ U) (k : ℕ) (x : Weights V) (I : Finset V) :
    project U k (extend O x) I = project O k x I := by
  classical
  have sub : star (O.powersetCard k) I ⊆ star (U.powersetCard k) I := by
    intro T hT
    obtain ⟨r,sub⟩ := Finset.mem_filter.mp hT
    obtain ⟨inside,sz⟩ := Finset.mem_powersetCard.mp r
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨inside.trans inc,sz⟩,sub⟩
  have zero (T : Finset V) (ht : T ∈ star (U.powersetCard k) I) (notOld : T ∉ star (O.powersetCard k) I) :
      extend O x T = 0 := by
    obtain ⟨r,sub⟩ := Finset.mem_filter.mp ht
    exact ite_eq_right fun ho => notOld (Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨ho,(Finset.mem_powersetCard.mp r).2⟩,sub⟩)
  exact (Finset.sum_subset sub zero).symm.trans (Finset.sum_congr rfl fun T ht =>
    ite_eq_left (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).1)

theorem divisible_extend {O U : Finset V} (inc : O ⊆ U) {a b : ℕ} {x : Weights V} (div : Divisible O a b x) :
    Divisible U a b (extend O x) := by
  intro I _ sz
  rw [project_extend O U inc]
  by_cases small : I ⊆ O
  · exact div I small sz
  · have empty : star (O.powersetCard b) I = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun T ht => small ((Finset.mem_filter.mp ht).2.trans
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).1)
    simp [project,empty]

/-- Exact boundary representation, with every used block meeting the old
vertices only within a nonzero row of the original input. -/
def OldFilling (O W : Finset V) (a b : ℕ) (x blocks : Weights V) : Prop :=
  (∀ T ∈ (O ∪ W).powersetCard b, project (O ∪ W) a blocks T = extend O x T) ∧
  ∀ B ∈ (O ∪ W).powersetCard a, blocks B ≠ 0 → ∃ S ∈ O.powersetCard b, x S ≠ 0 ∧ B ∩ O ⊆ S

theorem old_filling_at (O W : Finset V) (dis : Disjoint O W) {a b : ℕ} (ab : b ≤ a)
    (wilson : ∀ c ≤ b, WilsonAt W (a-c) (b-c)) (x : Weights V) (div : Divisible O a b x) :
    ∃ blocks, OldFilling O W a b x blocks := by
  classical
  let support := (O.powersetCard b).filter (x · ≠ 0)
  let todo := support.biUnion Finset.powerset
  have mem (C : Finset V) : C ∈ todo ↔ ∃ S ∈ O.powersetCard b, x S ≠ 0 ∧ C ⊆ S := by
    simp [todo,support,and_assoc]
  have down (C : Finset V) (hC : C ∈ todo) (D : Finset V) (s : D ⊆ C) : D ∈ todo := by
    obtain ⟨S,hS,nz,sub⟩ := (mem C).mp hC
    exact (mem D).mpr ⟨S,hS,nz,s.trans sub⟩
  have size (C : Finset V) (hC : C ∈ todo) : C ⊆ O ∧ C.card ≤ b := by
    obtain ⟨S,hS,_,sub⟩ := (mem C).mp hC
    obtain ⟨inside,sz⟩ := Finset.mem_powersetCard.mp hS
    exact ⟨sub.trans inside,(Finset.card_le_card sub).trans_eq sz⟩
  have supp (T : Finset V) (hT : T ∈ (O ∪ W).powersetCard b) (nz : extend O x T ≠ 0) : T ∩ O ∈ todo := by
    by_cases ho : T ⊆ O
    · refine (mem _).mpr ⟨T,Finset.mem_powersetCard.mpr ⟨ho,(Finset.mem_powersetCard.mp hT).2⟩,
        ?_,Finset.inter_subset_left⟩
      simpa only [extend,ite_eq_left ho] using nz
    · simp [extend,ho] at nz
  obtain ⟨blocks,eq,restr⟩ := eliminate O W dis ab todo (fun C hC => wilson C.card (size C hC).2) down size (extend O x)
    (divisible_extend Finset.subset_union_left div) supp
  exact ⟨blocks,eq,fun B hB nz => (mem _).mp (restr B hB nz)⟩

/-- Conditional only on Wilson's ordinary complete-universe lattice theorem.
The number of fresh vertices required is chosen before O and x. -/
theorem old_filling (wilson : WilsonInput V) {a b : ℕ} (ab : b < a) :
    ∃ N : ℕ, ∀ O W : Finset V, Disjoint O W → N ≤ W.card → ∀ x : Weights V,
      Divisible O a b x → ∃ blocks, OldFilling O W a b x blocks := by
  obtain ⟨N,big⟩ := wilson_threshold wilson ab
  exact ⟨N,fun O W dis enough x div => old_filling_at O W dis ab.le (big W enough) x div⟩

/-- Delete one vertex to reduce the complete integer filling problem. The
slice through it has ranks (a−1,b−1). After subtracting its lifted boundary,
all remaining rows lie on W and are solved there at the original ranks. -/
theorem wilson_insert (W : Finset V) (v : V) (fresh : v ∉ W) {a b : ℕ} (hb : 0 < b) (ab : b ≤ a)
    (without : WilsonAt W a b) (link : WilsonAt W (a-1) (b-1)) : WilsonAt (insert v W) a b := by
  classical
  let O : Finset V := {v}
  have split : O ∪ W = insert v W := Finset.singleton_union ..
  rw [← split]
  have dis : Disjoint O W := Finset.disjoint_singleton_left.mpr fresh
  have size (C : Finset V) (hc : C ∈ O.powerset) : C.card ≤ 1 := by
    simpa [O] using Finset.card_le_card (Finset.mem_powerset.mp hc)
  have lattice (C : Finset V) (hc : C ∈ O.powerset) : WilsonAt W (a-C.card) (b-C.card) := by
    have upper := size C hc
    rcases Nat.eq_zero_or_pos C.card with h|h
    · simpa only [h,Nat.sub_zero] using without
    · simpa only [show C.card = 1 by omega] using link
  intro x div
  obtain ⟨z,filled,_⟩ := eliminate O W dis ab O.powerset lattice
    (fun C hC D hD => Finset.mem_powerset.mpr (hD.trans (Finset.mem_powerset.mp hC)))
    (fun C hC => ⟨Finset.mem_powerset.mp hC,(size C hC).trans hb⟩) x div
    (fun _ _ _ => Finset.mem_powerset.mpr Finset.inter_subset_right)
  exact ⟨z,filled⟩

/-- Complete signed inclusion-lattice sufficiency reduces to the square case
on exactly a+b vertices. The induction applies uniformly at every rank. -/
theorem wilson_of_square
    (square : ∀ a b : ℕ, 0 < b → b < a → ∀ U : Finset V, U.card = a+b → WilsonAt U a b)
    (U : Finset V) {a b : ℕ} (ab : b < a) (large : a+b ≤ U.card) : WilsonAt U a b := by
  classical
  induction U using Finset.strongInductionOn generalizing a b
  rename_i U ih
  by_cases hb : b = 0
  · subst b
    exact wilson_zero U a (by omega)
  by_cases eq : U.card = a+b
  · exact square a b (Nat.pos_of_ne_zero hb) ab U eq
  have hpos : 0 < U.card := by omega
  obtain ⟨v,hv⟩ := Finset.card_pos.mp hpos
  have sz := Finset.card_erase_of_mem hv
  rw [← Finset.insert_erase hv]
  apply wilson_insert (U.erase v) v (by simp) (Nat.pos_of_ne_zero hb) ab.le
  · exact ih (U.erase v) (Finset.erase_ssubset hv) ab (by omega)
  · exact ih (U.erase v) (Finset.erase_ssubset hv) (by omega) (by omega)

end DesignThresholds.Template.Signed

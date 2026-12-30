module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

open Filter

namespace SimpleGraph

/--
The two-color Ramsey number `graphRamsey G H` is the minimum number of vertices `n`
such that every 2-coloring of the edges of the complete graph on `n` vertices contains
a copy of `G` in the first color or a copy of `H` in the second color.

A 2-coloring of the complete graph on `Fin n` is represented by a graph `C` (the edges of the
first color) and its complement `Cᶜ` (the edges of the second color).
-/
noncomputable def graphRamsey {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) : ℕ :=
  sInf { n : ℕ | ∀ (C : SimpleGraph (Fin n)), G.IsContained C ∨ H.IsContained Cᶜ }

/-- The classical two-color Ramsey number `R(k, l) = R(K_k, K_l)`. -/
noncomputable def classicalRamsey (k l : ℕ) : ℕ :=
  graphRamsey (completeGraph (Fin k)) (completeGraph (Fin l))

end SimpleGraph

namespace Erdos1015

local notation "R(" k ", " l ")" => SimpleGraph.classicalRamsey k l

/--
`CanLeave t n b` means that in any two-colouring of the edges of $K_n$ there are vertex disjoint
monochromatic copies of $K_t$ (not necessarily of the same colour) that cover all but at most $b$
vertices.

A two-colouring is given by a graph `G` on `Fin n`: the edges of `G` are red and the edges of
`Gᶜ` are blue.
-/
def CanLeave (t n b : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), ∃ P : Finset (Finset (Fin n)),
    (P : Set (Finset (Fin n))).PairwiseDisjoint id ∧
    (∀ K ∈ P, G.IsNClique t K ∨ Gᶜ.IsNClique t K) ∧
    n - (P.biUnion id).card ≤ b

/--
$f(t, n)$ is the minimal $b$ such that, in any two-colouring of the edges of $K_n$, the vertices
can be covered by vertex disjoint monochromatic copies of $K_t$ with at most $b$ vertices
remaining.
-/
noncomputable def f (t n : ℕ) : ℕ :=
  sInf {b | CanLeave t n b}

/--
The value of $f(t, n)$ for large $n$: $R(t,t-1)-1+x$, where $0\leq x<t$ and
$n\equiv R(t,t-1)-1+x\pmod{t}$.
-/
noncomputable def erdos_1015.answer (t n : ℕ) : ℕ :=
  R(t, t - 1) - 1 + (n - (R(t, t - 1) - 1)) % t

/-! ### Internal helpers -/

section Helpers

open Classical in
/-- Select `G` for `c = true` and `Gᶜ` for `c = false`. -/
private def colorGraph {V : Type*} (G : SimpleGraph V) (c : Bool) : SimpleGraph V :=
  if c then G else Gᶜ

private lemma colorGraph_true {V : Type*} (G : SimpleGraph V) :
    colorGraph G true = G := rfl

private lemma colorGraph_false {V : Type*} (G : SimpleGraph V) :
    colorGraph G false = Gᶜ := rfl

private lemma colorGraph_not {V : Type*} (G : SimpleGraph V) (c : Bool) :
    colorGraph G (!c) = (colorGraph G c)ᶜ := by
  cases c <;> simp [colorGraph]

private lemma colorGraph_adj_iff_decide {V : Type*} (G : SimpleGraph V) (c : Bool)
    {x y : V} (hne : x ≠ y) :
    (colorGraph G c).Adj x y ↔ @decide (G.Adj x y) (Classical.propDecidable _) = c := by
  cases c with
  | true =>
    simp [colorGraph]
  | false =>
    simp [colorGraph, SimpleGraph.compl_adj, hne]

private lemma isMonoNClique_iff {V : Type*} (G : SimpleGraph V) (t : ℕ) (K : Finset V) :
    (G.IsNClique t K ∨ Gᶜ.IsNClique t K) ↔ ∃ c : Bool, (colorGraph G c).IsNClique t K := by
  constructor
  · rintro (h | h)
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  · rintro ⟨c, h⟩
    cases c
    · exact Or.inr h
    · exact Or.inl h

private lemma isNClique_of_colorGraph {V : Type*} {G : SimpleGraph V} {t : ℕ} {K : Finset V}
    {c : Bool} (h : (colorGraph G c).IsNClique t K) :
    G.IsNClique t K ∨ Gᶜ.IsNClique t K :=
  (isMonoNClique_iff G t K).mpr ⟨c, h⟩

/-! #### Complete-graph containment and Ramsey's theorem -/

private lemma isContained_completeGraph_iff_exists_isNClique {V : Type*} [DecidableEq V]
    (k : ℕ) (G : SimpleGraph V) :
    (SimpleGraph.completeGraph (Fin k)).IsContained G ↔ ∃ S : Finset V, G.IsNClique k S := by
  constructor
  · rintro ⟨f⟩
    refine ⟨Finset.univ.image f, ?_, ?_⟩
    · intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_image] at hx hy
      rcases hx with ⟨a, -, rfl⟩
      rcases hy with ⟨b, -, rfl⟩
      have hab : a ≠ b := fun h => hxy (congrArg f h)
      exact f.toHom.map_rel hab
    · have hinj : Function.Injective (⇑f) := f.injective
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  · rintro ⟨S, hclique, hcard⟩
    let e : Fin k ≃ S := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
    refine ⟨⟨⟨fun i => (e i).val, ?_⟩, ?_⟩⟩
    · intro i j hij
      exact hclique (e i).property (e j).property (fun h => hij (e.injective (Subtype.ext h)))
    · intro i j hij
      exact e.injective (Subtype.ext hij)

private def HasRamsey (k l N : ℕ) : Prop :=
  ∀ C : SimpleGraph (Fin N),
    (SimpleGraph.completeGraph (Fin k)).IsContained C ∨
    (SimpleGraph.completeGraph (Fin l)).IsContained Cᶜ

private lemma hasRamsey_iff_clique (k l N : ℕ) :
    HasRamsey k l N ↔
      ∀ C : SimpleGraph (Fin N),
        (∃ S : Finset (Fin N), C.IsNClique k S) ∨ (∃ S : Finset (Fin N), Cᶜ.IsNClique l S) := by
  simp only [HasRamsey, isContained_completeGraph_iff_exists_isNClique]

private lemma hasRamsey_of_embedding {k l N : ℕ} {V : Type*} [DecidableEq V]
    (hR : HasRamsey k l N) (e : Fin N ↪ V) (G : SimpleGraph V) :
    (∃ S : Finset V, S ⊆ Finset.univ.map e ∧ G.IsNClique k S) ∨
    (∃ S : Finset V, S ⊆ Finset.univ.map e ∧ Gᶜ.IsNClique l S) := by
  let C : SimpleGraph (Fin N) := G.comap e
  rcases (hasRamsey_iff_clique k l N).mp hR C with ⟨S, hcl, hcard⟩ | ⟨S, hcl, hcard⟩
  · left
    refine ⟨S.map e, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_map.mp hx with ⟨a, -, rfl⟩
      exact Finset.mem_map_of_mem e (Finset.mem_univ a)
    · intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_map] at hx hy
      rcases hx with ⟨a, ha, rfl⟩
      rcases hy with ⟨b, hb, rfl⟩
      have hab : a ≠ b := fun h => hxy (congrArg e h)
      exact hcl ha hb hab
    · simp [hcard]
  · right
    refine ⟨S.map e, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_map.mp hx with ⟨a, -, rfl⟩
      exact Finset.mem_map_of_mem e (Finset.mem_univ a)
    · intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_map] at hx hy
      rcases hx with ⟨a, ha, rfl⟩
      rcases hy with ⟨b, hb, rfl⟩
      have hab : a ≠ b := fun h => hxy (congrArg e h)
      have hna := (hcl ha hb hab).2
      exact ⟨hxy, hna⟩
    · simp [hcard]

private lemma ramsey_in_finset_of_hasRamsey {k l N : ℕ} {V : Type*} [DecidableEq V]
    (hR : HasRamsey k l N) {U : Finset V} (hU : N ≤ U.card) (G : SimpleGraph V) :
    (∃ S : Finset V, S ⊆ U ∧ G.IsNClique k S) ∨
    (∃ S : Finset V, S ⊆ U ∧ Gᶜ.IsNClique l S) := by
  obtain ⟨W, hWU, hWcard⟩ := Finset.exists_subset_card_eq hU
  let eqv : Fin N ≃ W := (Fintype.equivFinOfCardEq (by simp [hWcard])).symm
  let e : Fin N ↪ V := eqv.toEmbedding.trans (Function.Embedding.subtype _)
  have hsub : Finset.univ.map e ⊆ U := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨a, -, rfl⟩
    exact hWU (eqv a).property
  rcases hasRamsey_of_embedding hR e G with ⟨S, hS, hcl⟩ | ⟨S, hS, hcl⟩
  · exact Or.inl ⟨S, hS.trans hsub, hcl⟩
  · exact Or.inr ⟨S, hS.trans hsub, hcl⟩

private lemma exists_hasRamsey : ∀ k l, ∃ N, HasRamsey k l N := by
  intro k l
  suffices ∀ s k l, k + l = s → ∃ N, HasRamsey k l N from this (k + l) k l rfl
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro k l hs
    cases k with
    | zero =>
      refine ⟨0, (hasRamsey_iff_clique 0 l 0).mpr ?_⟩
      intro C
      exact Or.inl ⟨∅, by simp⟩
    | succ k' =>
      cases l with
      | zero =>
        refine ⟨0, (hasRamsey_iff_clique (k' + 1) 0 0).mpr ?_⟩
        intro C
        exact Or.inr ⟨∅, by simp⟩
      | succ l' =>
        obtain ⟨M₁, hM₁⟩ := ih (k' + (l' + 1)) (by omega) k' (l' + 1) rfl
        obtain ⟨M₂, hM₂⟩ := ih ((k' + 1) + l') (by omega) (k' + 1) l' rfl
        refine ⟨M₁ + M₂ + 1, (hasRamsey_iff_clique (k' + 1) (l' + 1) (M₁ + M₂ + 1)).mpr ?_⟩
        intro C
        classical
        let v0 : Fin (M₁ + M₂ + 1) := ⟨0, by omega⟩
        let rest := Finset.univ.erase v0
        let A := rest.filter (fun u => C.Adj v0 u)
        let B := rest.filter (fun u => ¬ C.Adj v0 u)
        have hpart : A.card + B.card = M₁ + M₂ := by
          have h := Finset.card_filter_add_card_filter_not (s := rest)
            (p := fun u => C.Adj v0 u)
          simpa [A, B, rest] using h
        have hcases : M₁ ≤ A.card ∨ M₂ ≤ B.card := by omega
        rcases hcases with hA | hB
        · rcases ramsey_in_finset_of_hasRamsey hM₁ hA C with ⟨S, hSA, hcl, hcard⟩ | ⟨S, -, hcl⟩
          · left
            have hv0_not : v0 ∉ S := fun h =>
              (Finset.mem_erase.mp (Finset.mem_filter.mp (hSA h)).1).1 rfl
            refine ⟨insert v0 S, ?_, ?_⟩
            · intro x hx y hy hxy
              rw [Finset.mem_coe, Finset.mem_insert] at hx hy
              rcases hx with rfl | hx <;> rcases hy with rfl | hy
              · exact absurd rfl hxy
              · exact (Finset.mem_filter.mp (hSA hy)).2
              · exact (C.adj_comm _ _).mp (Finset.mem_filter.mp (hSA hx)).2
              · exact hcl hx hy hxy
            · rw [Finset.card_insert_of_notMem hv0_not, hcard]
          · exact Or.inr ⟨S, hcl⟩
        · rcases ramsey_in_finset_of_hasRamsey hM₂ hB C with ⟨S, -, hcl⟩ | ⟨S, hSB, hcl, hcard⟩
          · exact Or.inl ⟨S, hcl⟩
          · right
            have hv0_not : v0 ∉ S := fun h =>
              (Finset.mem_erase.mp (Finset.mem_filter.mp (hSB h)).1).1 rfl
            refine ⟨insert v0 S, ?_, ?_⟩
            · intro x hx y hy hxy
              rw [Finset.mem_coe, Finset.mem_insert] at hx hy
              rcases hx with rfl | hx <;> rcases hy with rfl | hy
              · exact absurd rfl hxy
              · exact ⟨hxy, (Finset.mem_filter.mp (hSB hy)).2⟩
              · exact ⟨hxy, fun h => (Finset.mem_filter.mp (hSB hx)).2 ((C.adj_comm _ _).mp h)⟩
              · exact hcl hx hy hxy
            · rw [Finset.card_insert_of_notMem hv0_not, hcard]

private lemma classicalRamsey_spec (k l : ℕ) : HasRamsey k l R(k, l) := by
  exact Nat.sInf_mem (s := {n : ℕ | HasRamsey k l n}) (exists_hasRamsey k l)

private lemma classicalRamsey_symm (k l : ℕ) : R(k, l) = R(l, k) := by
  unfold SimpleGraph.classicalRamsey SimpleGraph.graphRamsey
  congr 1
  ext n
  constructor
  · intro h C
    have h' := h Cᶜ
    rw [compl_compl] at h'
    exact h'.symm
  · intro h C
    have h' := h Cᶜ
    rw [compl_compl] at h'
    exact h'.symm

private lemma classicalRamsey_pos {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) : 1 ≤ R(k, l) := by
  by_contra h
  have h0 : R(k, l) = 0 := by omega
  have hR := classicalRamsey_spec k l
  rw [h0] at hR
  rcases (hasRamsey_iff_clique k l 0).mp hR ⊥ with ⟨S, -, hcard⟩ | ⟨S, -, hcard⟩
  · have : S.card = 0 := by simp [Finset.eq_empty_of_isEmpty S]
    omega
  · have : S.card = 0 := by simp [Finset.eq_empty_of_isEmpty S]
    omega

private lemma classicalRamsey_ge_left {k l : ℕ} (hl : 2 ≤ l) : k ≤ R(k, l) := by
  by_contra h
  have hlt : R(k, l) < k := by omega
  have hR := classicalRamsey_spec k l
  rcases (hasRamsey_iff_clique k l R(k, l)).mp hR ⊤ with ⟨S, -, hcard⟩ | ⟨S, hcl, hcard⟩
  · have : S.card ≤ R(k, l) := by simpa using S.card_le_univ
    omega
  · obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    have hadj := hcl hx hy hxy
    simp at hadj

private lemma exists_ramsey_avoiding {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    ∃ H₀ : SimpleGraph (Fin (R(k, l) - 1)),
      (∀ S : Finset (Fin (R(k, l) - 1)), ¬ H₀.IsNClique k S) ∧
      (∀ S : Finset (Fin (R(k, l) - 1)), ¬ H₀ᶜ.IsNClique l S) := by
  have hpos := classicalRamsey_pos hk hl
  have hnot : R(k, l) - 1 ∉ {n : ℕ | HasRamsey k l n} := by
    intro hmem
    have hle : R(k, l) ≤ R(k, l) - 1 := Nat.sInf_le hmem
    omega
  change ¬ ∀ C : SimpleGraph (Fin (R(k, l) - 1)),
    (SimpleGraph.completeGraph (Fin k)).IsContained C ∨
    (SimpleGraph.completeGraph (Fin l)).IsContained Cᶜ at hnot
  push Not at hnot
  rcases hnot with ⟨H₀, h1, h2⟩
  refine ⟨H₀, ?_, ?_⟩
  · intro S hS
    exact not_nonempty_iff.mpr h1 ((isContained_completeGraph_iff_exists_isNClique k H₀).mpr ⟨S, hS⟩)
  · intro S hS
    exact not_nonempty_iff.mpr h2 ((isContained_completeGraph_iff_exists_isNClique l H₀ᶜ).mpr ⟨S, hS⟩)

private lemma ramsey_in_finset {k l : ℕ} {V : Type*} [DecidableEq V]
    {U : Finset V} (hU : R(k, l) ≤ U.card) (G : SimpleGraph V) :
    (∃ S : Finset V, S ⊆ U ∧ G.IsNClique k S) ∨
    (∃ S : Finset V, S ⊆ U ∧ Gᶜ.IsNClique l S) :=
  ramsey_in_finset_of_hasRamsey (classicalRamsey_spec k l) hU G

private lemma ramsey_mono_of_no_clique {t : ℕ} {V : Type*} [DecidableEq V]
    {U : Finset V} (hU : R(t, t - 1) ≤ U.card) (G : SimpleGraph V) (c : Bool)
    (hno : ∀ K : Finset V, K ⊆ U → ¬ (colorGraph G (!c)).IsNClique t K) :
    ∃ A : Finset V, A ⊆ U ∧ (colorGraph G c).IsNClique (t - 1) A := by
  cases c with
  | false =>
    rcases ramsey_in_finset hU G with ⟨S, hS, hcl⟩ | ⟨S, hS, hcl⟩
    · exact absurd hcl (hno S hS)
    · exact ⟨S, hS, hcl⟩
  | true =>
    have hU' : R(t - 1, t) ≤ U.card := by rwa [classicalRamsey_symm]
    rcases ramsey_in_finset hU' G with ⟨S, hS, hcl⟩ | ⟨S, hS, hcl⟩
    · exact ⟨S, hS, hcl⟩
    · exact absurd hcl (hno S hS)

/-! #### Lower bound -/

private lemma answer_le_f {t n : ℕ} (ht : 3 ≤ t) (hn : R(t, t - 1) - 1 ≤ n) :
    erdos_1015.answer t n ≤ f t n := by
  set r := R(t, t - 1) with hr_def
  set m := r - 1 with hm_def
  have hr_ge : t ≤ r := classicalRamsey_ge_left (by omega : 2 ≤ t - 1)
  obtain ⟨H₀, hH₀_red, hH₀_blue⟩ := exists_ramsey_avoiding (by omega : 1 ≤ t) (by omega : 1 ≤ t - 1)
  let G : SimpleGraph (Fin n) :=
    { Adj := fun x y =>
        if h : x.val < m ∧ y.val < m then H₀.Adj ⟨x.val, h.1⟩ ⟨y.val, h.2⟩
        else x ≠ y ∧ m ≤ x.val ∧ m ≤ y.val
      symm := ⟨by
        intro x y hxy
        by_cases h : x.val < m ∧ y.val < m
        · simp only [h] at hxy ⊢
          exact (H₀.adj_comm _ _).mp hxy
        · have h' : ¬ (y.val < m ∧ x.val < m) := fun ⟨hy, hx⟩ => h ⟨hx, hy⟩
          simp only [h, h', dite_false] at hxy ⊢
          exact ⟨hxy.1.symm, hxy.2.2, hxy.2.1⟩⟩
      loopless := ⟨by
        intro x hxx
        by_cases h : x.val < m
        · simp [h] at hxx
        · simp [h] at hxx⟩ }
  have hred_sub : ∀ K : Finset (Fin n), G.IsNClique t K → ∀ x ∈ K, m ≤ x.val := by
    intro K ⟨hcl, hcard⟩ x hx
    by_contra hlt
    have hxlt : x.val < m := by omega
    have hall : ∀ y ∈ K, y.val < m := by
      intro y hy
      by_cases hxy : y = x
      · rwa [hxy]
      · have hadj : G.Adj x y := hcl hx hy (Ne.symm hxy)
        by_cases hy' : y.val < m
        · exact hy'
        · have : ¬ (x.val < m ∧ y.val < m) := fun h => hy' h.2
          simp only [G, this, dite_false] at hadj
          omega
    let e : {z : Fin n // z.val < m} ↪ Fin m :=
      ⟨fun z => ⟨z.val.val, z.property⟩, fun a b h => by
        apply Subtype.ext; apply Fin.ext; simpa using congrArg Fin.val h⟩
    let K_sub : Finset {z : Fin n // z.val < m} := K.attach.map
      ⟨fun z => ⟨z.val, hall z.val z.property⟩, fun a b h => by
        apply Subtype.ext; simpa using congrArg Subtype.val h⟩
    have hK_card : (K_sub.map e).card = t := by simp [K_sub, hcard]
    have hK_cl : H₀.IsClique (K_sub.map e : Set (Fin m)) := by
      intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_map] at ha hb
      rcases ha with ⟨a', ha', rfl⟩
      rcases hb with ⟨b', hb', rfl⟩
      rw [Finset.mem_map] at ha' hb'
      rcases ha' with ⟨a'', -, rfl⟩
      rcases hb' with ⟨b'', -, rfl⟩
      have hne : a''.val ≠ b''.val := fun h => hab (by apply Fin.ext; change a''.val.val = b''.val.val; exact congrArg Fin.val h)
      have hadj : G.Adj a''.val b''.val := hcl a''.property b''.property hne
      have hlt2 : a''.val.val < m ∧ b''.val.val < m :=
        ⟨hall a''.val a''.property, hall b''.val b''.property⟩
      change H₀.Adj ⟨a''.val.val, hlt2.1⟩ ⟨b''.val.val, hlt2.2⟩
      simpa [G, hlt2] using hadj
    exact hH₀_red (K_sub.map e) ⟨hK_cl, hK_card⟩
  have hno_blue : ∀ K : Finset (Fin n), ¬ Gᶜ.IsNClique t K := by
    intro K ⟨hcl, hcard⟩
    let KA := K.filter (fun x => x.val < m)
    let KB := K.filter (fun x => ¬ x.val < m)
    have hKB : KB.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      by_contra hxy
      have hx' : m ≤ x.val := by
        have := (Finset.mem_filter.mp hx).2; omega
      have hy' : m ≤ y.val := by
        have := (Finset.mem_filter.mp hy).2; omega
      have hadj : G.Adj x y := by
        have hnot : ¬ (x.val < m ∧ y.val < m) := by omega
        simp only [G, hnot, dite_false]
        exact ⟨hxy, hx', hy'⟩
      have hna := (hcl (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxy).2
      exact hna hadj
    have hpart : KA.card + KB.card = t := by
      simpa [KA, KB, hcard] using
        Finset.card_filter_add_card_filter_not (s := K) (p := fun x => x.val < m)
    have hKA : t - 1 ≤ KA.card := by omega
    obtain ⟨K', hK'sub, hK'card⟩ := Finset.exists_subset_card_eq hKA
    let emb : Finset (Fin m) := K'.attach.map
      ⟨fun z => ⟨z.val.val, (Finset.mem_filter.mp (hK'sub z.property)).2⟩,
        fun a b h => by
          apply Subtype.ext; apply Fin.ext; simpa using congrArg Fin.val h⟩
    have hemb_card : emb.card = t - 1 := by simp [emb, hK'card]
    have hemb_cl : H₀ᶜ.IsClique (emb : Set (Fin m)) := by
      intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_map] at ha hb
      rcases ha with ⟨a', -, rfl⟩
      rcases hb with ⟨b', -, rfl⟩
      have hne : a'.val ≠ b'.val := fun h => hab (by apply Fin.ext; change a'.val.val = b'.val.val; exact congrArg Fin.val h)
      have hlt_ab : a'.val.val < m ∧ b'.val.val < m :=
        ⟨(Finset.mem_filter.mp (hK'sub a'.property)).2,
         (Finset.mem_filter.mp (hK'sub b'.property)).2⟩
      have hna := (hcl (Finset.mem_filter.mp (hK'sub a'.property)).1
             (Finset.mem_filter.mp (hK'sub b'.property)).1 hne).2
      refine ⟨hab, ?_⟩
      intro hH
      apply hna
      have hH' : H₀.Adj ⟨a'.val.val, hlt_ab.1⟩ ⟨b'.val.val, hlt_ab.2⟩ := hH
      simpa [G, hlt_ab] using hH'
    exact hH₀_blue emb ⟨hemb_cl, hemb_card⟩
  have hnonempty : {b | CanLeave t n b}.Nonempty := by
    refine ⟨n, fun G' => ⟨∅, by simp, by simp, by simp⟩⟩
  refine le_csInf hnonempty ?_
  intro b hb
  obtain ⟨P, hdisj, hcl, hle⟩ := hb G
  let B : Finset (Fin n) := Finset.univ.filter (fun x => m ≤ x.val)
  have hB_card : B.card = n - m := by
    let e : Fin (n - m) ↪ Fin n :=
      ⟨fun i => ⟨m + i.val, by omega⟩, fun i j h => by
        apply Fin.ext; have : m + i.val = m + j.val := congrArg Fin.val h; omega⟩
    have hBeq : B = Finset.univ.map e := by
      ext x
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e]
      constructor
      · intro hx
        refine ⟨⟨x.val - m, by omega⟩, Fin.ext ?_⟩
        change m + (x.val - m) = x.val
        omega
      · rintro ⟨i, rfl⟩
        change m ≤ m + i.val
        omega
    rw [hBeq, Finset.card_map, Finset.card_fin]
  have hsub : P.biUnion id ⊆ B := by
    intro x hx
    rw [Finset.mem_biUnion] at hx
    rcases hx with ⟨K, hKP, hxK⟩
    rcases hcl K hKP with hR | hB
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hred_sub K hR x hxK⟩
    · exact absurd hB (hno_blue K)
  have hcard_union : (P.biUnion id).card = P.card * t := by
    rw [Finset.card_biUnion hdisj]
    have hsum : ∑ K ∈ P, (id K).card = ∑ _K ∈ P, t := by
      apply Finset.sum_congr rfl
      intro K hKP
      rcases hcl K hKP with hR | hB
      · exact hR.card_eq
      · exact hB.card_eq
    simpa using hsum
  have hcov_le : P.card * t ≤ n - m := by
    rw [← hcard_union, ← hB_card]
    exact Finset.card_le_card hsub
  have hrem_ge : m + (n - m) % t ≤ n - (P.biUnion id).card := by
    rw [hcard_union]
    have hmod : (n - m) % t ≤ n - m - P.card * t := by
      have h1 : (n - m) % t = (n - m - P.card * t) % t := by
        have hadd : n - m = (n - m - P.card * t) + t * P.card := by
          rw [mul_comm t P.card]; omega
        conv_lhs => rw [hadd, Nat.add_mul_mod_self_left]
      rw [h1]
      exact Nat.mod_le _ _
    omega
  change m + (n - m) % t ≤ b
  omega

/-! #### Monochromatic packing helpers -/

private lemma mono_pack_of_card_mul {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {t : ℕ} (ht : 1 ≤ t) : ∀ {k : ℕ} {S : Finset V},
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → H.Adj x y) →
      S.card = t * k →
      ∃ Q : Finset (Finset V),
        Q.card = k ∧
        (Q : Set (Finset V)).PairwiseDisjoint id ∧
        (∀ K ∈ Q, H.IsNClique t K) ∧
        Q.biUnion id ⊆ S := by
  intro k
  induction k with
  | zero =>
    intro S _ _
    exact ⟨∅, rfl, by simp, by simp, by simp⟩
  | succ k ih =>
    intro S hmono hcard
    have htle : t ≤ S.card := by rw [hcard, Nat.mul_succ]; omega
    obtain ⟨A, hAS, hAcard⟩ := Finset.exists_subset_card_eq htle
    have hrest_card : (S \ A).card = t * k := by
      rw [Finset.card_sdiff_of_subset hAS, hcard, hAcard, Nat.mul_succ]; omega
    obtain ⟨Q, hQcard, hQdisj, hQcl, hQsub⟩ :=
      ih (fun x hx y hy hxy => hmono x (Finset.sdiff_subset hx) y (Finset.sdiff_subset hy) hxy)
        hrest_card
    have hA_disj : ∀ K ∈ Q, Disjoint A K := by
      intro K hK
      exact Finset.disjoint_left.mpr fun x hxA hxK =>
        (Finset.mem_sdiff.mp (hQsub (Finset.mem_biUnion.mpr ⟨K, hK, hxK⟩))).2 hxA
    have hA_not : A ∉ Q := by
      intro hAQ
      obtain ⟨x, hxA⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      exact Finset.disjoint_left.mp (hA_disj A hAQ) hxA hxA
    refine ⟨insert A Q, ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hA_not, hQcard]
    · rw [Finset.coe_insert]
      exact Set.pairwiseDisjoint_insert.mpr ⟨hQdisj, fun K hK _ => hA_disj K hK⟩
    · intro K hK
      rcases Finset.mem_insert.mp hK with rfl | hKQ
      · exact ⟨fun x hx y hy hxy => hmono x (hAS hx) y (hAS hy) hxy, hAcard⟩
      · exact hQcl K hKQ
    · intro x hx
      rw [Finset.mem_biUnion] at hx
      rcases hx with ⟨K, hK, hxK⟩
      rcases Finset.mem_insert.mp hK with rfl | hKQ
      · exact hAS hxK
      · exact Finset.sdiff_subset (hQsub (Finset.mem_biUnion.mpr ⟨K, hKQ, hxK⟩))

private lemma mono_pack_extend {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {t : ℕ} (ht : 1 ≤ t) : ∀ {k : ℕ} {S W : Finset V},
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → H.Adj x y) →
      (∀ x ∈ S, ∀ w ∈ W, H.Adj x w) →
      Disjoint S W →
      S.card = (t - 1) * k →
      W.card = k →
      ∃ Q : Finset (Finset V),
        Q.card = k ∧
        (Q : Set (Finset V)).PairwiseDisjoint id ∧
        (∀ K ∈ Q, H.IsNClique t K) ∧
        Q.biUnion id ⊆ S ∪ W := by
  intro k
  induction k with
  | zero =>
    intro S W _ _ _ _ _
    exact ⟨∅, rfl, by simp, by simp, by simp⟩
  | succ k ih =>
    intro S W hS hSW hdisj hcardS hcardW
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
    have ht1 : t - 1 ≤ S.card := by rw [hcardS, Nat.mul_succ]; omega
    obtain ⟨A, hAS, hAcard⟩ := Finset.exists_subset_card_eq ht1
    have hrestS : (S \ A).card = (t - 1) * k := by
      rw [Finset.card_sdiff_of_subset hAS, hcardS, hAcard, Nat.mul_succ]; omega
    have hrestW : (W.erase w).card = k := by
      rw [Finset.card_erase_of_mem hw, hcardW]; omega
    obtain ⟨Q, hQcard, hQdisj, hQcl, hQsub⟩ :=
      ih (fun x hx y hy hxy => hS x (Finset.sdiff_subset hx) y (Finset.sdiff_subset hy) hxy)
        (fun x hx u hu => hSW x (Finset.sdiff_subset hx) u (Finset.mem_of_mem_erase hu))
        (hdisj.mono Finset.sdiff_subset (Finset.erase_subset w W))
        hrestS hrestW
    have hw_not_A : w ∉ A := fun hwA => Finset.disjoint_left.mp hdisj (hAS hwA) hw
    let C := insert w A
    have hC_card : C.card = t := by
      rw [Finset.card_insert_of_notMem hw_not_A, hAcard]; omega
    have hC_cl : H.IsNClique t C := by
      refine ⟨?_, hC_card⟩
      intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_insert] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact absurd rfl hxy
      · exact (H.adj_comm _ _).mp (hSW y (hAS hy) x hw)
      · exact hSW x (hAS hx) y hw
      · exact hS x (hAS hx) y (hAS hy) hxy
    have hC_disj : ∀ K ∈ Q, Disjoint C K := by
      intro K hK
      refine Finset.disjoint_left.mpr fun x hxC hxK => ?_
      have hx_in := hQsub (Finset.mem_biUnion.mpr ⟨K, hK, hxK⟩)
      rcases Finset.mem_insert.mp hxC with rfl | hxA
      · rcases Finset.mem_union.mp hx_in with hxS | hxW
        · exact Finset.disjoint_left.mp hdisj (Finset.sdiff_subset hxS) hw
        · exact (Finset.mem_erase.mp hxW).1 rfl
      · rcases Finset.mem_union.mp hx_in with hxS | hxW
        · exact (Finset.mem_sdiff.mp hxS).2 hxA
        · exact Finset.disjoint_left.mp hdisj (hAS hxA) (Finset.mem_of_mem_erase hxW)
    have hC_not : C ∉ Q := by
      intro hCQ
      exact Finset.disjoint_left.mp (hC_disj C hCQ) (Finset.mem_insert_self w A)
        (Finset.mem_insert_self w A)
    refine ⟨insert C Q, ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hC_not, hQcard]
    · rw [Finset.coe_insert]
      exact Set.pairwiseDisjoint_insert.mpr ⟨hQdisj, fun K hK _ => hC_disj K hK⟩
    · intro K hK
      rcases Finset.mem_insert.mp hK with rfl | hKQ
      · exact hC_cl
      · exact hQcl K hKQ
    · intro x hx
      rw [Finset.mem_biUnion] at hx
      rcases hx with ⟨K, hK, hxK⟩
      rcases Finset.mem_insert.mp hK with rfl | hKQ
      · rcases Finset.mem_insert.mp hxK with rfl | hxA
        · exact Finset.mem_union_right S hw
        · exact Finset.mem_union_left W (hAS hxA)
      · rcases Finset.mem_union.mp (hQsub (Finset.mem_biUnion.mpr ⟨K, hKQ, hxK⟩)) with hxS | hxW
        · exact Finset.mem_union_left W (Finset.sdiff_subset hxS)
        · exact Finset.mem_union_right S (Finset.mem_of_mem_erase hxW)

/-! #### Iterated 2-color Ramsey on columns -/

private noncomputable def ramseyIter : ℕ → ℕ → ℕ
  | 0, M => M
  | k + 1, M => ramseyIter k R(M, M)

private lemma ramsey_cols {α : Type*} [DecidableEq α] {t n : ℕ}
    (G : SimpleGraph (Fin n)) (v : α → Fin t → Fin n) :
    ∀ (k : ℕ) (_hk : k ≤ t) (M : ℕ) (Q : Finset α),
      (∀ i : Fin t, ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → v a i ≠ v b i) →
      ramseyIter k M ≤ Q.card →
      ∃ (Q' : Finset α) (c : Fin t → Bool),
        Q' ⊆ Q ∧
        Q'.card = M ∧
        ∀ i : Fin t, i.val < k →
          ∀ a ∈ Q', ∀ b ∈ Q', a ≠ b → (colorGraph G (c i)).Adj (v a i) (v b i) := by
  intro k
  induction k with
  | zero =>
    intro _ M Q _ hcard
    obtain ⟨Q', hQ'sub, hQ'card⟩ := Finset.exists_subset_card_eq hcard
    exact ⟨Q', fun _ => true, hQ'sub, hQ'card, fun _ hi => by omega⟩
  | succ k ih =>
    intro hk M Q hvinj hcard
    obtain ⟨Q₁, c₁, hQ₁sub, hQ₁card, hQ₁mono⟩ :=
      ih (by omega) R(M, M) Q hvinj hcard
    let idx : Fin t := ⟨k, hk⟩
    let eqv : Fin R(M, M) ≃ Q₁ := (Fintype.equivFinOfCardEq (by simp [hQ₁card])).symm
    let e : Fin R(M, M) ↪ Fin n :=
      ⟨fun r => v (eqv r).val idx, fun r₁ r₂ h => by
        by_contra hne
        have hqne : (eqv r₁).val ≠ (eqv r₂).val := fun hq => hne (eqv.injective (Subtype.ext hq))
        exact hvinj idx (eqv r₁).val (hQ₁sub (eqv r₁).property)
          (eqv r₂).val (hQ₁sub (eqv r₂).property) hqne h⟩
    let C : SimpleGraph (Fin R(M, M)) := G.comap e
    have hR := (hasRamsey_iff_clique M M R(M, M)).mp (classicalRamsey_spec M M) C
    rcases hR with ⟨S, hScl, hScard⟩ | ⟨S, hScl, hScard⟩
    · let Q' := S.image (fun r => (eqv r).val)
      have hQ'sub : Q' ⊆ Q₁ := by
        intro a ha
        rcases Finset.mem_image.mp ha with ⟨r, -, rfl⟩
        exact (eqv r).property
      have hQ'card : Q'.card = M := by
        rw [Finset.card_image_of_injective _ (fun r₁ r₂ h => eqv.injective (Subtype.ext h)), hScard]
      refine ⟨Q', Function.update c₁ idx true, hQ'sub.trans hQ₁sub, hQ'card, ?_⟩
      intro i hi a ha b hb hab
      by_cases hieq : i = idx
      · subst hieq
        simp only [Function.update_self, colorGraph_true]
        rcases Finset.mem_image.mp ha with ⟨r₁, hr₁, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨r₂, hr₂, rfl⟩
        have hrne : r₁ ≠ r₂ := fun h => hab (by rw [h])
        exact hScl hr₁ hr₂ hrne
      · have hilt : i.val < k := by
          have : i.val ≠ k := fun h => hieq (Fin.ext h)
          omega
        simp only [Function.update_of_ne hieq]
        exact hQ₁mono i hilt a (hQ'sub ha) b (hQ'sub hb) hab
    · let Q' := S.image (fun r => (eqv r).val)
      have hQ'sub : Q' ⊆ Q₁ := by
        intro a ha
        rcases Finset.mem_image.mp ha with ⟨r, -, rfl⟩
        exact (eqv r).property
      have hQ'card : Q'.card = M := by
        rw [Finset.card_image_of_injective _ (fun r₁ r₂ h => eqv.injective (Subtype.ext h)), hScard]
      refine ⟨Q', Function.update c₁ idx false, hQ'sub.trans hQ₁sub, hQ'card, ?_⟩
      intro i hi a ha b hb hab
      by_cases hieq : i = idx
      · subst hieq
        simp only [Function.update_self, colorGraph_false]
        rcases Finset.mem_image.mp ha with ⟨r₁, hr₁, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨r₂, hr₂, rfl⟩
        have hrne : r₁ ≠ r₂ := fun h => hab (by rw [h])
        have hna := (hScl hr₁ hr₂ hrne).2
        exact ⟨hvinj idx (eqv r₁).val (hQ₁sub (eqv r₁).property)
                (eqv r₂).val (hQ₁sub (eqv r₂).property) hab, hna⟩
      · have hilt : i.val < k := by
          have : i.val ≠ k := fun h => hieq (Fin.ext h)
          omega
        simp only [Function.update_of_ne hieq]
        exact hQ₁mono i hilt a (hQ'sub ha) b (hQ'sub hb) hab

/-! #### Upper bound (Burr–Erdős–Spencer 1975) -/

private lemma union_pack_disjoint {V : Type*} [DecidableEq V] {G : SimpleGraph V} {t : ℕ}
    {P₁ P₂ : Finset (Finset V)}
    (hd₁ : (P₁ : Set (Finset V)).PairwiseDisjoint id)
    (hd₂ : (P₂ : Set (Finset V)).PairwiseDisjoint id)
    (hcl₁ : ∀ K ∈ P₁, G.IsNClique t K ∨ Gᶜ.IsNClique t K)
    (hcl₂ : ∀ K ∈ P₂, G.IsNClique t K ∨ Gᶜ.IsNClique t K)
    (hcross : Disjoint (P₁.biUnion id) (P₂.biUnion id))
    (ht : 1 ≤ t) :
    ((P₁ ∪ P₂ : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id ∧
    (∀ K ∈ P₁ ∪ P₂, G.IsNClique t K ∨ Gᶜ.IsNClique t K) ∧
    (P₁ ∪ P₂).card = P₁.card + P₂.card := by
  have hmem_disj : ∀ K₁ ∈ P₁, ∀ K₂ ∈ P₂, Disjoint K₁ K₂ := by
    intro K₁ hK₁ K₂ hK₂
    exact hcross.mono
      (Finset.subset_biUnion_of_mem id hK₁)
      (Finset.subset_biUnion_of_mem id hK₂)
  have hdisjP : Disjoint P₁ P₂ := by
    refine Finset.disjoint_left.mpr fun K hK₁ hK₂ => ?_
    have hcard : K.card = t := by
      rcases hcl₁ K hK₁ with h | h <;> exact h.card_eq
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < K.card)
    exact Finset.disjoint_left.mp (hmem_disj K hK₁ K hK₂) hx hx
  refine ⟨?_, ?_, Finset.card_union_of_disjoint hdisjP⟩
  · intro K₁ hK₁ K₂ hK₂ hne
    rw [Finset.mem_coe, Finset.mem_union] at hK₁ hK₂
    rcases hK₁ with h1 | h1 <;> rcases hK₂ with h2 | h2
    · exact hd₁ h1 h2 hne
    · exact hmem_disj K₁ h1 K₂ h2
    · exact (hmem_disj K₂ h2 K₁ h1).symm
    · exact hd₂ h1 h2 hne
  · intro K hK
    rcases Finset.mem_union.mp hK with h1 | h2
    · exact hcl₁ K h1
    · exact hcl₂ K h2

private lemma pack_cols_except {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {t : ℕ} (ht : 1 ≤ t) (c : Fin t → Bool) (Vcol : Fin t → Finset V)
    (hVdisj : Pairwise fun i j => Disjoint (Vcol i) (Vcol j))
    (hVmono : ∀ i x, x ∈ Vcol i → ∀ y ∈ Vcol i, x ≠ y → (colorGraph G (c i)).Adj x y)
    (hVcard : ∀ i, (Vcol i).card = t * (t - 1)) :
    ∀ (s : Finset (Fin t)),
      ∃ Q : Finset (Finset V),
        Q.card = s.card * (t - 1) ∧
        (Q : Set (Finset V)).PairwiseDisjoint id ∧
        (∀ K ∈ Q, G.IsNClique t K ∨ Gᶜ.IsNClique t K) ∧
        Q.biUnion id ⊆ s.biUnion Vcol := by
  intro s
  induction s using Finset.induction with
  | empty =>
    exact ⟨∅, by simp, by simp, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨Qs, hQscard, hQsdisj, hQscl, hQssub⟩ := ih
    obtain ⟨Qi, hQicard, hQidisj, hQicl, hQisub⟩ :=
      mono_pack_of_card_mul ht (hVmono i) (hVcard i)
    have hcross : Disjoint (Qi.biUnion id) (Qs.biUnion id) := by
      refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
      rcases Finset.mem_biUnion.mp (hQssub hx2) with ⟨j, hj, hxj⟩
      have hij : i ≠ j := fun h => hi (h ▸ hj)
      exact Finset.disjoint_left.mp (hVdisj hij) (hQisub hx1) hxj
    obtain ⟨hdisj, hcl, hcard⟩ :=
      union_pack_disjoint hQidisj hQsdisj
        (fun K hK => isNClique_of_colorGraph (hQicl K hK))
        hQscl hcross ht
    refine ⟨Qi ∪ Qs, ?_, hdisj, hcl, ?_⟩
    · rw [hcard, hQicard, hQscard, Finset.card_insert_of_notMem hi, Nat.add_mul, one_mul]
      omega
    · intro x hx
      rw [Finset.union_biUnion, Finset.mem_union] at hx
      rcases hx with hx | hx
      · exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_insert_self i s, hQisub hx⟩
      · rcases Finset.mem_biUnion.mp (hQssub hx) with ⟨j, hj, hxj⟩
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_insert_of_mem hj, hxj⟩

private lemma canLeave_answer_of_large {t n : ℕ} (ht : 3 ≤ t)
    (hn : t * (2 ^ (t * R(t, t)) * ramseyIter t (t * (t - 1)) + 1) + R(t, t) ≤ n) :
    CanLeave t n (erdos_1015.answer t n) := by
  intro G
  classical
  set r := R(t, t - 1) with hr_def
  set M := t * (t - 1) with hM_def
  set B_ram := ramseyIter t M with hB_def
  set types := 2 ^ (t * R(t, t)) with htypes_def
  have hr_ge : t ≤ r := classicalRamsey_ge_left (by omega : 2 ≤ t - 1)
  have ht1 : 1 ≤ t := by omega
  -- Consider all valid packings as a finite nonempty set
  let IsPack (P : Finset (Finset (Fin n))) : Prop :=
    (P : Set (Finset (Fin n))).PairwiseDisjoint id ∧
    (∀ K ∈ P, G.IsNClique t K ∨ Gᶜ.IsNClique t K)
  let allPacks : Finset (Finset (Finset (Fin n))) :=
    (Finset.univ : Finset (Fin n)).powerset.powerset.filter IsPack
  have hall_ne : allPacks.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨?_, by simp [IsPack]⟩⟩
    simp
  obtain ⟨P, hPmem, hPmax⟩ := Finset.exists_max_image allPacks Finset.card hall_ne
  obtain ⟨hPdisj, hPcl⟩ := (Finset.mem_filter.mp hPmem).2
  have hmax : ∀ P' : Finset (Finset (Fin n)), IsPack P' → P'.card ≤ P.card := by
    intro P' hP'
    apply hPmax
    refine Finset.mem_filter.mpr ⟨?_, hP'⟩
    simp
  have hP_union_card : (P.biUnion id).card = P.card * t := by
    rw [Finset.card_biUnion hPdisj]
    have hsum : ∑ K ∈ P, (id K).card = ∑ _K ∈ P, t := by
      apply Finset.sum_congr rfl
      intro K hKP
      rcases hPcl K hKP with h | h <;> exact h.card_eq
    simpa using hsum
  let U : Finset (Fin n) := Finset.univ \ P.biUnion id
  have hU_card : U.card = n - P.card * t := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin, hP_union_card]
  have hU_no_clique : ∀ K : Finset (Fin n), K ⊆ U → ¬ (G.IsNClique t K ∨ Gᶜ.IsNClique t K) := by
    intro K hKU hKcl
    have hK_disj : ∀ K' ∈ P, Disjoint K K' := by
      intro K' hK'
      refine Finset.disjoint_left.mpr fun x hxK hxK' => ?_
      exact (Finset.mem_sdiff.mp (hKU hxK)).2 (Finset.mem_biUnion.mpr ⟨K', hK', hxK'⟩)
    have hK_not : K ∉ P := by
      intro hKP
      have hcard : K.card = t := by rcases hKcl with h | h <;> exact h.card_eq
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < K.card)
      exact Finset.disjoint_left.mp (hK_disj K hKP) hx hx
    have hpack : IsPack (insert K P) := by
      refine ⟨?_, ?_⟩
      · rw [Finset.coe_insert]
        exact Set.pairwiseDisjoint_insert.mpr ⟨hPdisj, fun K' hK' _ => hK_disj K' hK'⟩
      · intro K' hK'
        rcases Finset.mem_insert.mp hK' with rfl | hK'P
        · exact hKcl
        · exact hPcl K' hK'P
    have hle := hmax (insert K P) hpack
    rw [Finset.card_insert_of_notMem hK_not] at hle
    omega
  have hU_lt_R : U.card < R(t, t) := by
    by_contra hge
    have hR : R(t, t) ≤ U.card := by omega
    rcases ramsey_in_finset hR G with ⟨K, hKU, hcl⟩ | ⟨K, hKU, hcl⟩
    · exact hU_no_clique K hKU (Or.inl hcl)
    · exact hU_no_clique K hKU (Or.inr hcl)
  have hcov_le_n : P.card * t ≤ n := by
    rw [← hP_union_card]
    simpa using (P.biUnion id).card_le_univ
  -- It suffices to show U.card < r - 1 + t
  refine ⟨P, hPdisj, hPcl, ?_⟩
  rw [hP_union_card, ← hU_card]
  suffices hU_small : U.card < r - 1 + t by
    change U.card ≤ r - 1 + (n - (r - 1)) % t
    by_cases hlt : U.card < r - 1
    · omega
    · have hmod : (n - (r - 1)) % t = U.card - (r - 1) := by
        have h1 : n - (r - 1) = (U.card - (r - 1)) + t * P.card := by
          rw [mul_comm t P.card]; omega
        rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      omega
  by_contra hU_big
  have hU_ge : r + t - 1 ≤ U.card := by omega
  have hP_large : types * B_ram < P.card := by
    have : t * (types * B_ram + 1) ≤ P.card * t := by omega
    rw [mul_comm P.card t] at this
    have : types * B_ram + 1 ≤ P.card := Nat.le_of_mul_le_mul_left this (by omega)
    omega
  -- Index each K ∈ P by a bijection v K : Fin t → Fin n
  have hKcard : ∀ K ∈ P, K.card = t := by
    intro K hKP
    rcases hPcl K hKP with h | h <;> exact h.card_eq
  let v : (K : Finset (Fin n)) → Fin t → Fin n := fun K i =>
    if h : K ∈ P then
      ((Fintype.equivFinOfCardEq (α := K) (by simp [hKcard K h])).symm i).val
    else
      ⟨0, by omega⟩
  have hv_mem : ∀ K ∈ P, ∀ i : Fin t, v K i ∈ K := by
    intro K hKP i
    simp only [v, hKP, dite_true]
    exact ((Fintype.equivFinOfCardEq (α := K) (by simp [hKcard K hKP])).symm i).property
  have hv_inj_col : ∀ K ∈ P, ∀ i j : Fin t, v K i = v K j → i = j := by
    intro K hKP i j h
    simp only [v, hKP, dite_true] at h
    exact (Fintype.equivFinOfCardEq (α := K) (by simp [hKcard K hKP])).symm.injective (Subtype.ext h)
  have hv_disj : ∀ i : Fin t, ∀ K₁ ∈ P, ∀ K₂ ∈ P, K₁ ≠ K₂ → v K₁ i ≠ v K₂ i := by
    intro i K₁ hK₁ K₂ hK₂ hne heq
    have h1 := hv_mem K₁ hK₁ i
    have h2 : v K₁ i ∈ K₂ := heq ▸ hv_mem K₂ hK₂ i
    exact Finset.disjoint_left.mp (hPdisj hK₁ hK₂ hne) h1 h2
  -- Pigeonhole on adjacency signature to U
  let sig (K : Finset (Fin n)) : Fin t → U → Bool :=
    fun i u => @decide (G.Adj (v K i) u.val) (Classical.propDecidable _)
  have hsig_card : Fintype.card (Fin t → U → Bool) ≤ types := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_coe, types]
    have : 2 ^ U.card ≤ 2 ^ R(t, t) := Nat.pow_le_pow_right (by omega) (by omega)
    calc (2 ^ U.card) ^ t = 2 ^ (U.card * t) := (pow_mul 2 U.card t).symm
      _ ≤ 2 ^ (t * R(t, t)) := Nat.pow_le_pow_right (by omega) (by rw [mul_comm t]; exact Nat.mul_le_mul_right t (by omega))
  have hex_fiber : ∃ f : Fin t → U → Bool, B_ram ≤ (P.filter (fun K => sig K = f)).card := by
    by_contra h
    push Not at h
    have hsum : ∑ f : Fin t → U → Bool, (P.filter (fun K => sig K = f)).card = P.card := by
      rw [Finset.sum_card_fiberwise_eq_card_filter]
      simp
    have hlt : ∑ f : Fin t → U → Bool, (P.filter (fun K => sig K = f)).card ≤
        Fintype.card (Fin t → U → Bool) * B_ram := by
      calc ∑ f : Fin t → U → Bool, (P.filter (fun K => sig K = f)).card
          ≤ ∑ _f : Fin t → U → Bool, B_ram := Finset.sum_le_sum fun f _ => le_of_lt (h f)
        _ = Fintype.card (Fin t → U → Bool) * B_ram := by simp
    have hle : P.card ≤ types * B_ram := by
      calc P.card = ∑ f : Fin t → U → Bool, (P.filter (fun K => sig K = f)).card := hsum.symm
        _ ≤ Fintype.card (Fin t → U → Bool) * B_ram := hlt
        _ ≤ types * B_ram := Nat.mul_le_mul_right B_ram hsig_card
    omega
  obtain ⟨f, hQ₀_card⟩ := hex_fiber
  let Q₀ := P.filter (fun K => sig K = f)
  have hQ₀_sub : Q₀ ⊆ P := Finset.filter_subset _ _
  -- Iterated Ramsey on columns
  obtain ⟨Q, c, hQsub, hQcard, hQmono⟩ :=
    ramsey_cols G v t le_rfl M Q₀ (fun i a ha b hb hne =>
      hv_disj i a (hQ₀_sub ha) b (hQ₀_sub hb) hne) hQ₀_card
  have hQP : Q ⊆ P := hQsub.trans hQ₀_sub
  -- Columns Vcol i
  let Vcol (i : Fin t) : Finset (Fin n) := Q.image (fun K => v K i)
  have hVcol_card : ∀ i : Fin t, (Vcol i).card = M := by
    intro i
    have hinj : Set.InjOn (fun K => v K i) Q := by
      intro K₁ hK₁ K₂ hK₂ heq
      by_contra hne
      exact hv_disj i K₁ (hQP hK₁) K₂ (hQP hK₂) hne heq
    rw [Finset.card_image_of_injOn hinj, hQcard]
  have hVcol_disj : Pairwise fun i j => Disjoint (Vcol i) (Vcol j) := by
    intro i j hij
    refine Finset.disjoint_left.mpr fun x hxi hxj => ?_
    rcases Finset.mem_image.mp hxi with ⟨K₁, hK₁, rfl⟩
    rcases Finset.mem_image.mp hxj with ⟨K₂, hK₂, heq⟩
    by_cases hKeq : K₁ = K₂
    · subst hKeq
      exact hij (hv_inj_col K₁ (hQP hK₁) i j heq.symm)
    · exact Finset.disjoint_left.mp (hPdisj (hQP hK₁) (hQP hK₂) hKeq)
        (hv_mem K₁ (hQP hK₁) i) (heq ▸ hv_mem K₂ (hQP hK₂) j)
  have hVcol_mono : ∀ i : Fin t, ∀ x ∈ Vcol i, ∀ y ∈ Vcol i, x ≠ y → (colorGraph G (c i)).Adj x y := by
    intro i x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨K₁, hK₁, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨K₂, hK₂, rfl⟩
    have hKneq : K₁ ≠ K₂ := fun h => hxy (by rw [h])
    exact hQmono i i.isLt K₁ hK₁ K₂ hK₂ hKneq
  have hVcol_union : Finset.univ.biUnion Vcol = Q.biUnion id := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Vcol, Finset.mem_image, id_eq]
    constructor
    · rintro ⟨i, K, hKQ, rfl⟩
      exact ⟨K, hKQ, hv_mem K (hQP hKQ) i⟩
    · rintro ⟨K, hKQ, hxK⟩
      have hKP := hQP hKQ
      have hcard_eq : Fintype.card K = t := by simp [hKcard K hKP]
      let e : Fin t ≃ K := (Fintype.equivFinOfCardEq hcard_eq).symm
      refine ⟨e.symm ⟨x, hxK⟩, K, hKQ, ?_⟩
      simp only [v, hKP, dite_true]
      change (e (e.symm ⟨x, hxK⟩)).val = x
      rw [Equiv.apply_symm_apply]
  have hVcol_disj_U : ∀ i : Fin t, Disjoint (Vcol i) U := by
    intro i
    refine Finset.disjoint_left.mpr fun x hxi hxU => ?_
    rcases Finset.mem_image.mp hxi with ⟨K, hKQ, rfl⟩
    exact (Finset.mem_sdiff.mp hxU).2 (Finset.mem_biUnion.mpr ⟨K, hQP hKQ, hv_mem K (hQP hKQ) i⟩)
  have hVcol_disj_rem : ∀ i : Fin t, Disjoint (Vcol i) ((P \ Q).biUnion id) := by
    intro i
    refine Finset.disjoint_left.mpr fun x hxi hxrem => ?_
    rcases Finset.mem_image.mp hxi with ⟨K₁, hK₁, rfl⟩
    rcases Finset.mem_biUnion.mp hxrem with ⟨K₂, hK₂, hxK₂⟩
    have hK₂P : K₂ ∈ P := (Finset.mem_sdiff.mp hK₂).1
    have hK₂nQ : K₂ ∉ Q := (Finset.mem_sdiff.mp hK₂).2
    have hne : K₁ ≠ K₂ := fun h => hK₂nQ (h ▸ hK₁)
    exact Finset.disjoint_left.mp (hPdisj (hQP hK₁) hK₂P hne) (hv_mem K₁ (hQP hK₁) i) hxK₂
  -- Signature sets Upos i and Uneg i
  let Upos (i : Fin t) : Finset (Fin n) := U.filter (fun u => if h : u ∈ U then f i ⟨u, h⟩ = c i else False)
  let Uneg (i : Fin t) : Finset (Fin n) := U \ Upos i
  have hUpos_adj : ∀ i : Fin t, ∀ x ∈ Vcol i, ∀ u ∈ Upos i, (colorGraph G (c i)).Adj x u := by
    intro i x hx u hu
    rcases Finset.mem_image.mp hx with ⟨K, hKQ, rfl⟩
    have huU : u ∈ U := (Finset.mem_filter.mp hu).1
    have hfval : f i ⟨u, huU⟩ = c i := by
      have := (Finset.mem_filter.mp hu).2
      simpa [huU] using this
    have hsig : sig K = f := (Finset.mem_filter.mp (hQsub hKQ)).2
    have hdec : @decide (G.Adj (v K i) u) (Classical.propDecidable _) = c i := by
      have h1 : sig K i ⟨u, huU⟩ = f i ⟨u, huU⟩ := by rw [hsig]
      simpa [sig, hfval] using h1
    have hne : v K i ≠ u := fun h => Finset.disjoint_left.mp (hVcol_disj_U i) hx (h ▸ huU)
    exact (colorGraph_adj_iff_decide G (c i) hne).mpr hdec
  have hUneg_adj : ∀ i : Fin t, ∀ x ∈ Vcol i, ∀ u ∈ Uneg i, (colorGraph G (!c i)).Adj x u := by
    intro i x hx u hu
    rcases Finset.mem_image.mp hx with ⟨K, hKQ, rfl⟩
    have huU : u ∈ U := (Finset.mem_sdiff.mp hu).1
    have hunp : u ∉ Upos i := (Finset.mem_sdiff.mp hu).2
    have hfne : f i ⟨u, huU⟩ ≠ c i := by
      intro hfeq
      apply hunp
      exact Finset.mem_filter.mpr ⟨huU, by simpa [huU] using hfeq⟩
    have hsig : sig K = f := (Finset.mem_filter.mp (hQsub hKQ)).2
    have hdec : @decide (G.Adj (v K i) u) (Classical.propDecidable _) = !c i := by
      have h1 : sig K i ⟨u, huU⟩ = f i ⟨u, huU⟩ := by rw [hsig]
      have hne_c : @decide (G.Adj (v K i) u) (Classical.propDecidable _) ≠ c i := by
        simpa [sig, h1] using hfne
      cases hc : c i <;> cases hd : @decide (G.Adj (v K i) u) (Classical.propDecidable _) <;>
        simp_all
    have hne : v K i ≠ u := fun h => Finset.disjoint_left.mp (hVcol_disj_U i) hx (h ▸ huU)
    exact (colorGraph_adj_iff_decide G (!c i) hne).mpr hdec
  -- Helper: replace Q by a packing of size M + 1 inside Q.biUnion id ∪ U
  have hreplace_impossible : ∀ (Qnew : Finset (Finset (Fin n))),
      Qnew.card = M + 1 →
      (Qnew : Set (Finset (Fin n))).PairwiseDisjoint id →
      (∀ K ∈ Qnew, G.IsNClique t K ∨ Gᶜ.IsNClique t K) →
      Qnew.biUnion id ⊆ Q.biUnion id ∪ U →
      False := by
    intro Qnew hQnew_card hQnew_disj hQnew_cl hQnew_sub
    have hrem_disj : ((P \ Q : Finset (Finset (Fin n))) : Set (Finset (Fin n))).PairwiseDisjoint id :=
      hPdisj.subset (by exact_mod_cast Finset.sdiff_subset)
    have hrem_cl : ∀ K ∈ P \ Q, G.IsNClique t K ∨ Gᶜ.IsNClique t K :=
      fun K hK => hPcl K (Finset.sdiff_subset hK)
    have hcross : Disjoint (Qnew.biUnion id) ((P \ Q).biUnion id) := by
      refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
      rcases Finset.mem_biUnion.mp hx2 with ⟨K₂, hK₂, hxK₂⟩
      have hK₂P : K₂ ∈ P := (Finset.mem_sdiff.mp hK₂).1
      have hK₂nQ : K₂ ∉ Q := (Finset.mem_sdiff.mp hK₂).2
      rcases Finset.mem_union.mp (hQnew_sub hx1) with hxQ | hxU
      · rcases Finset.mem_biUnion.mp hxQ with ⟨K₁, hK₁, hxK₁⟩
        have hne : K₁ ≠ K₂ := fun h => hK₂nQ (h ▸ hK₁)
        exact Finset.disjoint_left.mp (hPdisj (hQP hK₁) hK₂P hne) hxK₁ hxK₂
      · exact (Finset.mem_sdiff.mp hxU).2 (Finset.mem_biUnion.mpr ⟨K₂, hK₂P, hxK₂⟩)
    obtain ⟨hd, hcl, hcard⟩ :=
      union_pack_disjoint hQnew_disj hrem_disj hQnew_cl hrem_cl hcross ht1
    have hle := hmax (Qnew ∪ (P \ Q)) ⟨hd, hcl⟩
    have hrem_card : (P \ Q).card = P.card - M := by
      rw [Finset.card_sdiff_of_subset hQP, hQcard]
    have hM_le : M ≤ P.card := by
      rw [← hQcard]
      exact Finset.card_le_card hQP
    omega
  -- Helper: pack all columns except i
  have hpack_other : ∀ (i : Fin t),
      ∃ Qoth : Finset (Finset (Fin n)),
        Qoth.card = (t - 1) * (t - 1) ∧
        (Qoth : Set (Finset (Fin n))).PairwiseDisjoint id ∧
        (∀ K ∈ Qoth, G.IsNClique t K ∨ Gᶜ.IsNClique t K) ∧
        Qoth.biUnion id ⊆ (Finset.univ.erase i).biUnion Vcol := by
    intro i
    obtain ⟨Qoth, hcard, hdisj, hcl, hsub⟩ :=
      pack_cols_except ht1 c Vcol hVcol_disj hVcol_mono hVcol_card (Finset.univ.erase i)
    have hcard_e : (Finset.univ.erase i).card = t - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
    exact ⟨Qoth, by rwa [hcard_e] at hcard, hdisj, hcl, hsub⟩
  have hM_eq : (t - 1) * (t - 1) + t = M + 1 := by
    rw [hM_def]
    obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have hmul : k * k + (k + 1) = (k + 1) * k + 1 := by
      rw [Nat.add_mul, one_mul]; omega
    exact hmul
  -- Claim 1: (Upos i).card ≤ t - 1 for all i
  have hUpos_le : ∀ i : Fin t, (Upos i).card ≤ t - 1 := by
    intro i
    by_contra hbig
    have htle : t ≤ (Upos i).card := by omega
    obtain ⟨W, hWsub, hWcard⟩ := Finset.exists_subset_card_eq htle
    have hVcard_i : (Vcol i).card = (t - 1) * t := by rw [hVcol_card i, hM_def, mul_comm]
    obtain ⟨Qi, hQicard, hQidisj, hQicl, hQisub⟩ :=
      mono_pack_extend ht1 (hVcol_mono i) (fun x hx w hw => hUpos_adj i x hx w (hWsub hw))
        ((hVcol_disj_U i).mono_right (hWsub.trans (Finset.filter_subset _ _)))
        hVcard_i hWcard
    obtain ⟨Qoth, hQothcard, hQothdisj, hQothcl, hQothsub⟩ := hpack_other i
    have hcross : Disjoint (Qi.biUnion id) (Qoth.biUnion id) := by
      refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
      rcases Finset.mem_biUnion.mp (hQothsub hx2) with ⟨j, hj, hxj⟩
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      rcases Finset.mem_union.mp (hQisub hx1) with hxi | hxW
      · exact Finset.disjoint_left.mp (hVcol_disj hji.symm) hxi hxj
      · exact Finset.disjoint_left.mp (hVcol_disj_U j) hxj (Finset.filter_subset _ _ (hWsub hxW))
    obtain ⟨hd, hcl, hcard⟩ :=
      union_pack_disjoint hQidisj hQothdisj
        (fun K hK => isNClique_of_colorGraph (hQicl K hK)) hQothcl hcross ht1
    refine hreplace_impossible (Qi ∪ Qoth) ?_ hd hcl ?_
    · rw [hcard, hQicard, hQothcard]; omega
    · intro x hx
      rw [Finset.union_biUnion, Finset.mem_union] at hx
      rw [← hVcol_union]
      rcases hx with hx1 | hx2
      · rcases Finset.mem_union.mp (hQisub hx1) with hxi | hxW
        · exact Finset.mem_union_left U (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hxi⟩)
        · exact Finset.mem_union_right _ (Finset.filter_subset _ _ (hWsub hxW))
      · rcases Finset.mem_biUnion.mp (hQothsub hx2) with ⟨j, -, hxj⟩
        exact Finset.mem_union_left U (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hxj⟩)
  -- Claim 2: Upos i = ∅ for all i
  have hUpos_empty : ∀ i : Fin t, Upos i = ∅ := by
    intro i
    by_contra hne
    obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hUneg_card : r ≤ (Uneg i).card := by
      have hsub : Upos i ⊆ U := Finset.filter_subset _ _
      have hc := Finset.card_sdiff_of_subset hsub
      have hle := hUpos_le i
      have hdef : Uneg i = U \ Upos i := rfl
      rw [hdef, hc]
      omega
    obtain ⟨A, hAsub, hAcl, hAcard⟩ := ramsey_mono_of_no_clique hUneg_card G (!c i)
      (fun K hK hcl => hU_no_clique K (hK.trans Finset.sdiff_subset) (isNClique_of_colorGraph hcl))
    have htle : t ≤ (Vcol i).card := by rw [hVcol_card i, hM_def]; exact Nat.le_mul_of_pos_right t (by omega)
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq htle
    obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
    let T' := T.erase w₀
    have hT'_card : T'.card = t - 1 := by rw [Finset.card_erase_of_mem hw₀, hTcard]
    let K₁ := insert w₀ A
    let K₂ := insert u T'
    have hK₁_cl : (colorGraph G (!c i)).IsNClique t K₁ := by
      have hw₀_not : w₀ ∉ A := fun h =>
        Finset.disjoint_left.mp (hVcol_disj_U i) (hTsub hw₀) (Finset.sdiff_subset (hAsub h))
      refine ⟨?_, by rw [Finset.card_insert_of_notMem hw₀_not, hAcard]; omega⟩
      intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_insert] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact absurd rfl hxy
      · exact hUneg_adj i x (hTsub hw₀) y (hAsub hy)
      · exact ((colorGraph G (!c i)).adj_comm _ _).mp (hUneg_adj i y (hTsub hw₀) x (hAsub hx))
      · exact hAcl hx hy hxy
    have hK₂_cl : (colorGraph G (c i)).IsNClique t K₂ := by
      have hu_not : u ∉ T' := fun h =>
        Finset.disjoint_left.mp (hVcol_disj_U i) (hTsub (Finset.mem_of_mem_erase h))
          (Finset.filter_subset _ _ hu)
      refine ⟨?_, by rw [Finset.card_insert_of_notMem hu_not, hT'_card]; omega⟩
      intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_insert] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact absurd rfl hxy
      · exact ((colorGraph G (c i)).adj_comm _ _).mp (hUpos_adj i y (hTsub (Finset.mem_of_mem_erase hy)) x hu)
      · exact hUpos_adj i x (hTsub (Finset.mem_of_mem_erase hx)) y hu
      · exact hVcol_mono i x (hTsub (Finset.mem_of_mem_erase hx))
          y (hTsub (Finset.mem_of_mem_erase hy)) hxy
    have hK₁K₂_disj : Disjoint K₁ K₂ := by
      refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
      rcases Finset.mem_insert.mp hx1 with rfl | hxA
      · rcases Finset.mem_insert.mp hx2 with hwu | hxT'
        · exact Finset.disjoint_left.mp (hVcol_disj_U i) (hTsub hw₀) (hwu ▸ Finset.filter_subset _ _ hu)
        · exact (Finset.mem_erase.mp hxT').1 rfl
      · rcases Finset.mem_insert.mp hx2 with hxu | hxT'
        · exact (Finset.mem_sdiff.mp (hAsub hxA)).2 (hxu ▸ hu)
        · exact Finset.disjoint_left.mp (hVcol_disj_U i) (hTsub (Finset.mem_of_mem_erase hxT'))
            (Finset.sdiff_subset (hAsub hxA))
    have hrest_card : (Vcol i \ T).card = t * (t - 2) := by
      rw [Finset.card_sdiff_of_subset hTsub, hVcol_card i, hM_def, hTcard]
      have : t - 1 = (t - 2) + 1 := by omega
      rw [this, mul_add, mul_one]; omega
    obtain ⟨Qrest, hQrestcard, hQrestdisj, hQrestcl, hQrestsub⟩ :=
      mono_pack_of_card_mul ht1
        (fun x hx y hy hxy => hVcol_mono i x (Finset.sdiff_subset hx) y (Finset.sdiff_subset hy) hxy)
        hrest_card
    let Qpair : Finset (Finset (Fin n)) := {K₁, K₂}
    have hK₁K₂_ne : K₁ ≠ K₂ := by
      intro h
      exact Finset.disjoint_left.mp hK₁K₂_disj (Finset.mem_insert_self w₀ A)
        (h ▸ Finset.mem_insert_self w₀ A)
    have hQpair_card : Qpair.card = 2 := Finset.card_pair hK₁K₂_ne
    have hQpair_disj : (Qpair : Set (Finset (Fin n))).PairwiseDisjoint id := by
      intro X hX Y hY hXY
      simp only [Qpair, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hX hY
      rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
      · exact absurd rfl hXY
      · exact hK₁K₂_disj
      · exact hK₁K₂_disj.symm
      · exact absurd rfl hXY
    have hQpair_cl : ∀ K ∈ Qpair, G.IsNClique t K ∨ Gᶜ.IsNClique t K := by
      intro K hK
      simp only [Qpair, Finset.mem_insert, Finset.mem_singleton] at hK
      rcases hK with rfl | rfl
      · exact isNClique_of_colorGraph hK₁_cl
      · exact isNClique_of_colorGraph hK₂_cl
    have hcross1 : Disjoint (Qpair.biUnion id) (Qrest.biUnion id) := by
      refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
      have hx_rest := hQrestsub hx2
      have hxi : x ∈ Vcol i := Finset.sdiff_subset hx_rest
      have hx_nT : x ∉ T := (Finset.mem_sdiff.mp hx_rest).2
      rcases Finset.mem_biUnion.mp hx1 with ⟨K, hK, hxK⟩
      simp only [Qpair, Finset.mem_insert, Finset.mem_singleton] at hK
      rcases hK with rfl | rfl
      · rcases Finset.mem_insert.mp hxK with rfl | hxA
        · exact hx_nT hw₀
        · exact Finset.disjoint_left.mp (hVcol_disj_U i) hxi (Finset.sdiff_subset (hAsub hxA))
      · rcases Finset.mem_insert.mp hxK with rfl | hxT'
        · exact Finset.disjoint_left.mp (hVcol_disj_U i) hxi (Finset.filter_subset _ _ hu)
        · exact hx_nT (Finset.mem_of_mem_erase hxT')
    obtain ⟨hd1, hcl1, hcard1⟩ :=
      union_pack_disjoint hQpair_disj hQrestdisj hQpair_cl
        (fun K hK => isNClique_of_colorGraph (hQrestcl K hK)) hcross1 ht1
    obtain ⟨Qoth, hQothcard, hQothdisj, hQothcl, hQothsub⟩ := hpack_other i
    have hcross2 : Disjoint ((Qpair ∪ Qrest).biUnion id) (Qoth.biUnion id) := by
      refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
      rcases Finset.mem_biUnion.mp (hQothsub hx2) with ⟨j, hj, hxj⟩
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      rw [Finset.union_biUnion, Finset.mem_union] at hx1
      rcases hx1 with hx1 | hx1
      · rcases Finset.mem_biUnion.mp hx1 with ⟨K, hK, hxK⟩
        simp only [Qpair, Finset.mem_insert, Finset.mem_singleton] at hK
        rcases hK with rfl | rfl
        · rcases Finset.mem_insert.mp hxK with rfl | hxA
          · exact Finset.disjoint_left.mp (hVcol_disj hji.symm) (hTsub hw₀) hxj
          · exact Finset.disjoint_left.mp (hVcol_disj_U j) hxj (Finset.sdiff_subset (hAsub hxA))
        · rcases Finset.mem_insert.mp hxK with rfl | hxT'
          · exact Finset.disjoint_left.mp (hVcol_disj_U j) hxj (Finset.filter_subset _ _ hu)
          · exact Finset.disjoint_left.mp (hVcol_disj hji.symm) (hTsub (Finset.mem_of_mem_erase hxT')) hxj
      · exact Finset.disjoint_left.mp (hVcol_disj hji.symm) (Finset.sdiff_subset (hQrestsub hx1)) hxj
    obtain ⟨hd2, hcl2, hcard2⟩ := union_pack_disjoint hd1 hQothdisj hcl1 hQothcl hcross2 ht1
    refine hreplace_impossible ((Qpair ∪ Qrest) ∪ Qoth) ?_ hd2 hcl2 ?_
    · rw [hcard2, hcard1, hQpair_card, hQrestcard, hQothcard]; omega
    · intro x hx
      rw [Finset.union_biUnion, Finset.union_biUnion, Finset.mem_union, Finset.mem_union] at hx
      rw [← hVcol_union]
      rcases hx with (hx1 | hx2) | hx3
      · rcases Finset.mem_biUnion.mp hx1 with ⟨K, hK, hxK⟩
        simp only [Qpair, Finset.mem_insert, Finset.mem_singleton] at hK
        rcases hK with rfl | rfl
        · rcases Finset.mem_insert.mp hxK with rfl | hxA
          · exact Finset.mem_union_left U (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hTsub hw₀⟩)
          · exact Finset.mem_union_right _ (Finset.sdiff_subset (hAsub hxA))
        · rcases Finset.mem_insert.mp hxK with rfl | hxT'
          · exact Finset.mem_union_right _ (Finset.filter_subset _ _ hu)
          · exact Finset.mem_union_left U
              (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hTsub (Finset.mem_of_mem_erase hxT')⟩)
      · exact Finset.mem_union_left U
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.sdiff_subset (hQrestsub hx2)⟩)
      · rcases Finset.mem_biUnion.mp (hQothsub hx3) with ⟨j, -, hxj⟩
        exact Finset.mem_union_left U (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hxj⟩)
  -- Claim 3: pigeonhole on c : Fin t → Bool gives i ≠ j with c i = c j
  have hex_same : ∃ i j : Fin t, i ≠ j ∧ c i = c j := by
    by_contra h
    push Not at h
    have hinj : Function.Injective c := fun i j hij => by
      by_contra hne
      exact h i j hne hij
    have hcard := Fintype.card_le_of_injective c hinj
    simp at hcard
    omega
  obtain ⟨i, j, hij, hcij⟩ := hex_same
  have hUneg_all : ∀ k : Fin t, Uneg k = U := fun k => by
    simp [Uneg, hUpos_empty k]
  obtain ⟨S₁, hS₁sub, hS₁cl, hS₁card⟩ :=
    ramsey_mono_of_no_clique (by omega : r ≤ U.card) G (!c i)
      (fun K hK hcl => hU_no_clique K hK (isNClique_of_colorGraph hcl))
  have hU_minus_card : r ≤ (U \ S₁).card := by
    rw [Finset.card_sdiff_of_subset hS₁sub, hS₁card]; omega
  obtain ⟨S₂, hS₂sub, hS₂cl, hS₂card⟩ :=
    ramsey_mono_of_no_clique hU_minus_card G (!c i)
      (fun K hK hcl => hU_no_clique K (hK.trans Finset.sdiff_subset) (isNClique_of_colorGraph hcl))
  obtain ⟨K₀, hK₀Q⟩ := Finset.card_pos.mp (by rw [hQcard, hM_def]; exact Nat.mul_pos (by omega) (by omega) : 0 < Q.card)
  let x₁ := v K₀ i
  let x₂ := v K₀ j
  have hx₁_mem : x₁ ∈ Vcol i := Finset.mem_image_of_mem _ hK₀Q
  have hx₂_mem : x₂ ∈ Vcol j := Finset.mem_image_of_mem _ hK₀Q
  have hx₁_ne_x₂ : x₁ ≠ x₂ := fun h => hij (hv_inj_col K₀ (hQP hK₀Q) i j h)
  let A₁ := insert x₁ S₁
  let A₂ := insert x₂ S₂
  have hA₁_cl : (colorGraph G (!c i)).IsNClique t A₁ := by
    have hnot : x₁ ∉ S₁ := fun h => Finset.disjoint_left.mp (hVcol_disj_U i) hx₁_mem (hS₁sub h)
    refine ⟨?_, by rw [Finset.card_insert_of_notMem hnot, hS₁card]; omega⟩
    intro x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_insert] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact absurd rfl hxy
    · exact hUneg_adj i x₁ hx₁_mem y (by rw [hUneg_all i]; exact hS₁sub hy)
    · exact ((colorGraph G (!c i)).adj_comm _ _).mp
        (hUneg_adj i x₁ hx₁_mem x (by rw [hUneg_all i]; exact hS₁sub hx))
    · exact hS₁cl hx hy hxy
  have hA₂_cl : (colorGraph G (!c i)).IsNClique t A₂ := by
    have hnot : x₂ ∉ S₂ := fun h =>
      Finset.disjoint_left.mp (hVcol_disj_U j) hx₂_mem (Finset.sdiff_subset (hS₂sub h))
    refine ⟨?_, by rw [Finset.card_insert_of_notMem hnot, hS₂card]; omega⟩
    intro x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_insert] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact absurd rfl hxy
    · rw [hcij]; exact hUneg_adj j x₂ hx₂_mem y (by rw [hUneg_all j]; exact Finset.sdiff_subset (hS₂sub hy))
    · rw [hcij]; exact ((colorGraph G (!c j)).adj_comm _ _).mp
        (hUneg_adj j x₂ hx₂_mem x (by rw [hUneg_all j]; exact Finset.sdiff_subset (hS₂sub hx)))
    · exact hS₂cl hx hy hxy
  have hA₁A₂_disj : Disjoint A₁ A₂ := by
    refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
    rcases Finset.mem_insert.mp hx1 with rfl | hxS₁
    · rcases Finset.mem_insert.mp hx2 with heq | hxS₂
      · exact hx₁_ne_x₂ heq
      · exact Finset.disjoint_left.mp (hVcol_disj_U i) hx₁_mem (Finset.sdiff_subset (hS₂sub hxS₂))
    · rcases Finset.mem_insert.mp hx2 with heq | hxS₂
      · exact Finset.disjoint_left.mp (hVcol_disj_U j) hx₂_mem (heq ▸ hS₁sub hxS₁)
      · exact (Finset.mem_sdiff.mp (hS₂sub hxS₂)).2 hxS₁
  let Qnew : Finset (Finset (Fin n)) := {A₁, A₂}
  have hA₁_ne_A₂ : A₁ ≠ A₂ := fun h =>
    Finset.disjoint_left.mp hA₁A₂_disj (Finset.mem_insert_self x₁ S₁)
      (h ▸ Finset.mem_insert_self x₁ S₁)
  have hQnew_disj : (Qnew : Set (Finset (Fin n))).PairwiseDisjoint id := by
    intro X hX Y hY hXY
    simp only [Qnew, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hX hY
    rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
    · exact absurd rfl hXY
    · exact hA₁A₂_disj
    · exact hA₁A₂_disj.symm
    · exact absurd rfl hXY
  have hQnew_cl : ∀ K ∈ Qnew, G.IsNClique t K ∨ Gᶜ.IsNClique t K := by
    intro K hK
    simp only [Qnew, Finset.mem_insert, Finset.mem_singleton] at hK
    rcases hK with rfl | rfl
    · exact isNClique_of_colorGraph hA₁_cl
    · exact isNClique_of_colorGraph hA₂_cl
  have hK₀P : K₀ ∈ P := hQP hK₀Q
  have hcross : Disjoint (Qnew.biUnion id) ((P.erase K₀).biUnion id) := by
    refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
    rcases Finset.mem_biUnion.mp hx2 with ⟨K', hK', hxK'⟩
    have hK'P : K' ∈ P := Finset.mem_of_mem_erase hK'
    have hK'ne : K' ≠ K₀ := (Finset.mem_erase.mp hK').1
    rcases Finset.mem_biUnion.mp hx1 with ⟨K, hK, hxK⟩
    simp only [Qnew, Finset.mem_insert, Finset.mem_singleton] at hK
    rcases hK with rfl | rfl
    · rcases Finset.mem_insert.mp hxK with rfl | hxS₁
      · exact Finset.disjoint_left.mp (hPdisj hK₀P hK'P hK'ne.symm)
          (hv_mem K₀ hK₀P i) hxK'
      · exact (Finset.mem_sdiff.mp (hS₁sub hxS₁)).2 (Finset.mem_biUnion.mpr ⟨K', hK'P, hxK'⟩)
    · rcases Finset.mem_insert.mp hxK with rfl | hxS₂
      · exact Finset.disjoint_left.mp (hPdisj hK₀P hK'P hK'ne.symm)
          (hv_mem K₀ hK₀P j) hxK'
      · exact (Finset.mem_sdiff.mp (Finset.sdiff_subset (hS₂sub hxS₂))).2
          (Finset.mem_biUnion.mpr ⟨K', hK'P, hxK'⟩)
  have hP'_disj : ((P.erase K₀ : Finset (Finset (Fin n))) : Set (Finset (Fin n))).PairwiseDisjoint id :=
    hPdisj.subset (by exact_mod_cast Finset.erase_subset K₀ P)
  have hP'_cl : ∀ K ∈ P.erase K₀, G.IsNClique t K ∨ Gᶜ.IsNClique t K :=
    fun K hK => hPcl K (Finset.mem_of_mem_erase hK)
  obtain ⟨hd, hcl, hcard⟩ :=
    union_pack_disjoint hQnew_disj hP'_disj hQnew_cl hP'_cl hcross ht1
  have hle := hmax (Qnew ∪ P.erase K₀) ⟨hd, hcl⟩
  have hcard_er : (P.erase K₀).card = P.card - 1 := Finset.card_erase_of_mem hK₀P
  have hP_pos : 1 ≤ P.card := Finset.card_pos.mpr ⟨K₀, hK₀P⟩
  rw [hcard, Finset.card_pair hA₁_ne_A₂, hcard_er] at hle
  omega

end Helpers

/--
Let $f(t)$ be minimal such that, in any two-colouring of the edges of $K_n$, the vertices can be
partitioned into vertex disjoint monochromatic copies of $K_t$ (not necessarily the same colour)
with at most $f(t)$ vertices remaining. Estimate $f(t)$.

A question of Moon [Mo66b]. The answer depends on $n$, and Erdős presumably intended $n$ to be
sufficiently large depending on $t$. Burr, Erdős, and Spencer [BES75] proved that, for $t\geq 3$
and $n$ sufficiently large depending on $t$, the answer is $R(t,t-1)-1+x$, where $0\leq x<t$ is
such that $n\equiv R(t,t-1)-1+x\pmod{t}$.

The number of remaining vertices is always congruent to $n$ modulo $t$. For $t=3$ the value is
at most $4$, which is the result of Moon [Mo66b].
-/
theorem erdos_1015 :
    ∀ t ≥ 3, ∀ᶠ n in atTop, f t n = erdos_1015.answer t n := by
  intro t ht
  refine Filter.eventually_atTop.mpr
    ⟨max (R(t, t - 1) - 1) (t * (2 ^ (t * R(t, t)) * ramseyIter t (t * (t - 1)) + 1) + R(t, t)), ?_⟩
  intro n hn
  have h1 : R(t, t - 1) - 1 ≤ n := (le_max_left _ _).trans hn
  have h2 : t * (2 ^ (t * R(t, t)) * ramseyIter t (t * (t - 1)) + 1) + R(t, t) ≤ n :=
    (le_max_right _ _).trans hn
  exact le_antisymm (Nat.sInf_le (canLeave_answer_of_large ht h2)) (answer_le_f ht h1)

end Erdos1015

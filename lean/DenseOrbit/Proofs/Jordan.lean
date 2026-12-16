-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DenseOrbit.Defs
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.Group.Conj
public import Mathlib.Data.Set.Card
import Mathlib.SetTheory.Cardinal.NatCard

/-! A constant-field argument using the action of the geometric group on the cosets
of a decomposition subgroup. -/

open MulAction

namespace DenseOrbit

/-- In a transitive action of a finite group, if every group element fixes a
point, the action space is a singleton. Use Burnside's bijection to count the
pairs consisting of a group element and a point it fixes. -/
public theorem subsingleton_of_fixed_points {G X : Type*} [Group G] [Finite G]
    [MulAction G X] [IsPretransitive G X] (hfix : ∀ g : G, ∃ x : X, g • x = x) :
    Subsingleton X := by
  have : Nonempty X := ⟨(hfix 1).choose⟩
  obtain ⟨huniq⟩ := (pretransitive_iff_unique_quotient_of_nonempty G X).mp inferInstance
  let pairs : (Σ g : G, fixedBy X g) ≃ G :=
    (sigmaFixedByEquivOrbitsProdGroup G X).trans (Equiv.uniqueProd _ _)
  let forget : G → G := fun g => (pairs.symm g).1
  have surj : Function.Surjective forget := by
    intro g
    obtain ⟨x, hx⟩ := hfix g
    exact ⟨pairs ⟨g, x, hx⟩, by simp [forget]⟩
  have inj := (Finite.injective_iff_surjective (f := forget)).mpr surj
  constructor
  intro x y
  let atOne : X → Σ g : G, fixedBy X g := fun z => ⟨1, z, one_smul G z⟩
  have heq : atOne x = atOne y :=
    pairs.injective (inj (by simp [forget, atOne]))
  exact congrArg (fun z : Σ g : G, fixedBy X g => z.2.val) heq

/-- Constant-field step of Lemma 6.1. If the geometric subgroup is transitive
on the cosets of the decomposition subgroup, meeting each ambient conjugacy
class of the geometric subgroup forces full decomposition. -/
public theorem jordan {G : Type*} [Group G] [Finite G] (D N : Subgroup G)
    (hprod : ∀ g : G, ∃ n ∈ N, ∃ d ∈ D, g = n * d)
    (hmeet : ∀ n ∈ N, ∃ g : G, g * n * g⁻¹ ∈ D) : D = ⊤ := by
  have reach (x : G ⧸ D) : ∃ n : N, n • (↑(1 : G) : G ⧸ D) = x := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨n, hn, d, hd, rfl⟩ := hprod g
    refine ⟨⟨n, hn⟩, ?_⟩
    change (↑(n * 1) : G ⧸ D) = ↑(n * d)
    rw [mul_one, QuotientGroup.mk_mul_of_mem n hd]
  have : IsPretransitive N (G ⧸ D) := by
    constructor
    intro x y
    obtain ⟨a, rfl⟩ := reach x
    obtain ⟨b, rfl⟩ := reach y
    exact ⟨b * a⁻¹, by rw [mul_smul, inv_smul_smul]⟩
  have : Subsingleton (G ⧸ D) := subsingleton_of_fixed_points (G := N) (by
    intro n
    obtain ⟨g, hg⟩ := hmeet n n.property
    refine ⟨↑(g⁻¹), Eq.symm ?_⟩
    change (↑(g⁻¹) : G ⧸ D) = ↑(↑n * g⁻¹)
    apply QuotientGroup.eq.mpr
    rwa [inv_inv, ← mul_assoc])
  apply top_unique
  intro g _
  have hg : (↑(1 : G) : G ⧸ D) = ↑g := Subsingleton.elim _ _
  simpa using QuotientGroup.eq.mp hg

/-- Sheet version of the constant-field argument. The two actions are
the geometric deck action and the arithmetic action. Each constant fiber
is a single geometric deck orbit. The local conditions can be witnessed
on different sheets, one for each geometric deck transformation. -/
public theorem sheet_transitive {N H X C : Type*} [Group N] [Finite N] [Group H]
    [MulAction N X] [MulAction H X] [MulAction H C] [IsPretransitive H C]
    (comm : ∀ (n : N) (h : H) (x : X), n • (h • x) = h • (n • x))
    (base : X → C) (equiv : ∀ (h : H) (x : X), base (h • x) = h • base x)
    (fiber : ∀ x y, base x = base y → ∃ n : N, n • x = y)
    (localHit : ∀ n : N, ∃ (x : X) (h : H), h • x = n • x) :
    IsPretransitive H X := by
  let act (n : N) : orbitRel.Quotient H X → orbitRel.Quotient H X :=
    Quotient.map (fun x => n • x) (by
      intro x y hxy
      obtain ⟨h, he⟩ := hxy
      exact ⟨h, (comm n h y).symm.trans (congrArg (n • ·) he)⟩)
  let inst : MulAction N (orbitRel.Quotient H X) := {
    smul := act
    one_smul := by
      intro q
      induction q using Quotient.inductionOn with
      | _ x => exact congrArg (Quotient.mk (orbitRel H X)) (one_smul N x)
    mul_smul := by
      intro n m q
      induction q using Quotient.inductionOn with
      | _ x => exact congrArg (Quotient.mk (orbitRel H X)) (mul_smul n m x) }
  have : IsPretransitive N (orbitRel.Quotient H X) := by
    constructor
    intro a b
    induction a using Quotient.inductionOn with
    | _ x =>
      induction b using Quotient.inductionOn with
      | _ y =>
        obtain ⟨h, hh⟩ := exists_smul_eq H (base y) (base x)
        obtain ⟨n, hn⟩ := fiber x (h • y) (by rw [equiv, hh])
        exact ⟨n, Quotient.sound ⟨h, hn.symm⟩⟩
  apply (pretransitive_iff_subsingleton_quotient H X).mpr
  apply subsingleton_of_fixed_points (G := N)
  intro n
  obtain ⟨x, h, he⟩ := localHit n
  exact ⟨Quotient.mk (orbitRel H X) x, Quotient.sound ⟨h, he⟩⟩

public theorem lem6_1_constant_field_proof {G : Type*} [Group G] [Finite G] (G₀ D : Subgroup G)
    (hprod : ∀ g : G, ∃ d ∈ D, ∃ n ∈ G₀, g = d * n)
    (hconj : ∀ c : ConjClasses G₀, ∃ σ : G₀, ConjClasses.mk σ = c ∧ ∃ h : G, h * (σ : G) * h⁻¹ ∈ D) :
    D ⊓ G₀ = G₀ ∧ D = ⊤ := by
  have hd : D = ⊤ := by
    apply jordan D G₀
    · intro g
      obtain ⟨d, hd, n, hn, he⟩ := hprod g⁻¹
      refine ⟨n⁻¹, G₀.inv_mem hn, d⁻¹, D.inv_mem hd, ?_⟩
      simpa using congrArg Inv.inv he
    · intro n hn
      obtain ⟨σ, he, h, hh⟩ := hconj (ConjClasses.mk (⟨n, hn⟩ : G₀))
      obtain ⟨u, hu⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp he.symm)
      have hu' : (u : G) * n * (u : G)⁻¹ = (σ : G) := congrArg Subtype.val hu
      refine ⟨h * u, ?_⟩
      rw [← hu'] at hh
      simpa only [mul_inv_rev, mul_assoc] using hh
  exact ⟨by rw [hd, top_inf_eq], hd⟩

/-- Count the identity once. For every other element use one coset and
one nonidentity member of the subgroup. -/
public theorem lem6_1_jordan_count_proof {H : Type*} [Group H] [Finite H] (J : Subgroup H) :
    (⋃ k : H, (fun x : H => k * x * k⁻¹) '' (J : Set H)).ncard ≤ 1 + J.index * (Nat.card J - 1) := by
  classical
  let code := Option ((H ⧸ J) × {j : J // j ≠ 1})
  let val : code → H
    | none => 1
    | some (k, j) => k.out * (j.val : H) * k.out⁻¹
  have cover : (⋃ k : H, (fun x : H => k * x * k⁻¹) '' (J : Set H)) ⊆
      val '' Set.univ := by
    intro y hy
    obtain ⟨k, x, hx, rfl⟩ := Set.mem_iUnion.mp hy
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul (s := J) k
    let z : J := u⁻¹ * (⟨x, hx⟩ : J) * u
    have he : (↑k : H ⧸ J).out * (z : H) * (↑k : H ⧸ J).out⁻¹ = k * x * k⁻¹ := by
      rw [hu]
      simp [z, mul_assoc]
    by_cases hz : z = 1
    · refine ⟨none, Set.mem_univ _, ?_⟩
      simpa only [hz, Subgroup.coe_one, mul_one, mul_inv_cancel] using he
    · exact ⟨some (↑k, ⟨z, hz⟩), Set.mem_univ _, he⟩
  have hlt : Nat.card {j : J // j ≠ 1} < Nat.card J :=
    Finite.card_subtype_lt (x := (1 : J)) (by simp)
  refine (Set.ncard_le_ncard cover).trans ((Set.ncard_image_le (Set.finite_univ : (Set.univ : Set code).Finite)).trans ?_)
  unfold code
  rw [Set.ncard_univ, Finite.card_option, Nat.card_prod, J.index_eq_card, Nat.add_comm 1]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt hlt)) 1

end DenseOrbit

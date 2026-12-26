import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1
import Mathlib
namespace Wedge
def adjacent (p x: Nat): Bool:= [1,2,4,8,16,32].contains (p ^^^ x)
def odd6 (x: Nat): Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)

abbrev Word (n : Nat) := Fin n → Bool
def FlipAt {n : Nat} (x y : Word n) (i : Fin n) : Prop :=
  x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
def wordAdj {n : Nat} (x y : Word n) : Prop := ∃ i, FlipAt x y i
def singleFlip (n x y : Nat) := (List.range n).any (fun i => x ^^^ (1 <<< i) == y)

def pack {n : Nat} (w : Word n) : Nat := (BitVec.ofBoolListLE (List.ofFn w)).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt {n : Nat} (w : Word n) : pack w < 2^n := by
  simpa only [pack,List.length_ofFn] using (BitVec.ofBoolListLE (List.ofFn w)).isLt

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_bit {n : Nat} (w : Word n) (i : Fin n) : (pack w).testBit i.val = w i := by
  change (BitVec.ofBoolListLE (List.ofFn w)).getLsbD i.val = w i
  rw [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getD_getElem?]
  rw [dif_pos (by simp [i.isLt]),List.getElem_ofFn]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective {n : Nat} : Function.Injective (@pack n) := by
  intro a b he
  funext i
  rw [←pack_bit a i,←pack_bit b i,he]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem flip_pack {n : Nat} {a b : Word n} {i : Fin n} :
    FlipAt a b i ↔ pack a ^^^ 2^i.val = pack b := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_xor,Nat.testBit_two_pow]
    by_cases hk : k < n
    · let j : Fin n := ⟨k,hk⟩
      change ((pack a).testBit j.val ^^ decide (i.val=j.val)) = (pack b).testBit j.val
      rw [pack_bit a j,pack_bit b j]
      by_cases eq : i.val=j.val
      · have eql : i=j := Fin.ext eq
        subst j
        have ne := h.1
        cases ha : a i <;> cases hb : b i <;> simp_all
      · have ne : j≠i := fun e => eq (congrArg Fin.val e).symm
        simp [eq,h.2 j ne]
    · have le : 2^n ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
      have ha := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (pack_lt a) le)
      have hb := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (pack_lt b) le)
      have ne : i.val ≠ k := by have h := i.isLt; omega
      simp [ha,hb,ne]
  · intro he
    constructor
    · have e := congrArg (fun v : Nat => v.testBit i.val) he
      simp only [Nat.testBit_xor,Nat.testBit_two_pow,decide_true,pack_bit] at e
      intro same
      rw [same] at e
      cases b i <;> simp_all
    · intro j neq
      have ne : i.val≠j.val := fun h => neq (Fin.ext h.symm)
      have e := congrArg (fun v : Nat => v.testBit j.val) he
      simpa only [Nat.testBit_xor,Nat.testBit_two_pow,decide_eq_false ne,Bool.xor_false,pack_bit] using e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem packAdj {n : Nat} (a b : Word n) :
    singleFlip n (pack a) (pack b) = true ↔ wordAdj a b := by
  rw [singleFlip,List.any_eq_true]
  constructor
  · rintro ⟨j,mem,e⟩
    have h := List.mem_range.mp mem
    refine ⟨⟨j,h⟩,flip_pack.mpr ?_⟩
    simpa [Nat.shiftLeft_eq] using beq_iff_eq.mp e
  · rintro ⟨i,h⟩
    refine ⟨i.val,List.mem_range.mpr i.isLt,beq_iff_eq.mpr ?_⟩
    simpa [Nat.shiftLeft_eq] using flip_pack.mp h



abbrev Path := Fin 52 → Bool × Word 6
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧
  ∀ i j, (((p i).1 = (p j).1 ∧ wordAdj (p i).2 (p j).2) ∨
    ((p i).1 ≠ (p j).1 ∧ (p i).2 = (p j).2)) ↔ i.val+1=j.val ∨ j.val+1=i.val

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Word 6) : adjacent (pack x) (pack y) ↔ wordAdj x y := by
  rw [← packAdj, adjacent, List.contains_iff_mem, singleFlip, List.any_eq_true]
  have h : [1,2,4,8,16,32] = (List.range 6).map (fun i => 1 <<< i : Nat → Nat) := by decide
  rw [h,List.mem_map]
  apply exists_congr
  intro i
  rw [beq_iff_eq]
  constructor
  · rintro ⟨m,e⟩
    exact ⟨m, by rw [e, ← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩
  · rintro ⟨m,e⟩
    exact ⟨m, by rw [← e, ← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩


def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1


def changes : Bool → List Bool → Nat
  | _, [] => 0
  | s, t :: xs => (if s = t then 0 else 1) + changes t xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

def bit (x : Nat) := if odd6 x then 1 else 0
def tailSides (p : Path) (i : Fin 52) (n : Nat) (h : i.val+n=51) :=
  List.ofFn fun j : Fin n => (p ⟨i.val+j.val+1,by omega⟩).1
def Starts (p : Path) (x : Nat) (u : Nat) :=
  ∃ i j : Fin 52, u ≤ i.val ∧ i.val+1=j.val ∧ col p i=x ∧ col p j=x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem close {p : Path} (g : Good p) {i j : Fin 52} (eq : col p i = col p j) :
    i = j ∨ i.val+1=j.val ∨ j.val+1=i.val := by
  by_cases h : (p i).1 = (p j).1
  · exact .inl (g.1 (Prod.ext h (pack_injective eq)))
  exact .inr ((g.2 i j).mp (.inr ⟨h,pack_injective eq⟩))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem projectAux (p : Path) (g : Good p) (n : Nat) (i : Fin 52) (h : i.val+n=51) :
    ∃ w d : List Nat, w.Nodup ∧ d.Nodup ∧
      (∀ x, x ∈ w ↔ ∃ j : Fin 52, i.val ≤ j.val ∧ col p j = x) ∧
      (∀ x, x ∈ d ↔ Starts p x i.val) ∧
      d.length = changes (p i).1 (tailSides p i n h) ∧
      w.length + d.length = n+1 ∧
      2*w.countP odd6 + 1 = w.length + bit (col p i) + bit (col p 51) := by
  induction n generalizing i with
  | zero =>
    have e : i=51 := Fin.ext (by omega)
    subst i
    refine ⟨[col p 51],[],by simp,by simp,?_,?_,by simp [tailSides,changes],rfl,?_⟩
    · intro x
      simp only [List.mem_singleton]
      exact ⟨fun eq => ⟨51,Nat.le_refl _,eq.symm⟩,fun ⟨j,hj,c⟩ => c.symm.trans (congrArg (col p) (Fin.ext (by omega)))⟩
    · intro x
      simp only [List.not_mem_nil,false_iff]
      rintro ⟨a,b,ha,hb,_⟩
      omega
    · simp [bit]; split <;> omega
  | succ n ih =>
    let j : Fin 52 := ⟨i.val+1,by omega⟩
    have ij : i.val+1=j.val := rfl
    have hj : j.val+n=51 := by omega
    obtain ⟨w,d,nw,nd,mw,md,sz,len,bal⟩ := ih j hj
    have ts : tailSides p i (n+1) h = (p j).1 :: tailSides p j n hj := by
      unfold tailSides
      rw [List.ofFn_succ]
      congr 1
      apply congrArg List.ofFn
      funext a
      exact congrArg (fun l => (p l).1) (Fin.ext (by simp; omega))
    rw [ts, changes]
    have sm (x) : Starts p x i.val ↔
        (col p i=x ∧ col p j=x ∧ (p i).1 ≠ (p j).1) ∨ Starts p x j.val := by
      constructor
      · rintro ⟨a,b,ha,hb,r⟩
        by_cases e : i=a
        · have f : j=b := Fin.ext (by omega)
          exact .inl (e.symm ▸ f.symm ▸ r)
        exact .inr ⟨a,b,by omega,hb,r⟩
      · rintro (r|⟨a,b,ha,hb,r⟩)
        · exact ⟨i,j,Nat.le_refl _,ij,r⟩
        exact ⟨a,b,by omega,hb,r⟩
    have wm (x) : (∃ a : Fin 52, i.val ≤ a.val ∧ col p a=x) ↔ x=col p i ∨ x ∈ w := by
      rw [mw]
      constructor
      · rintro ⟨a,ha,rfl⟩
        by_cases e : a=i
        · exact .inl (congrArg _ e)
        exact .inr ⟨a,by omega,rfl⟩
      · rintro (rfl|⟨a,ha,rfl⟩)
        · exact ⟨i,Nat.le_refl _,rfl⟩
        exact ⟨a,by omega,rfl⟩
    rcases (g.2 i j).mpr (.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have f := flip (col p i) (col p j) (pack_lt (p i).2) ((adj_pack _ _).mpr a)
      have ne : col p i ≠ col p j := by intro e; rw [e] at f; simp at f
      refine ⟨col p i :: w,d,List.nodup_cons.mpr ⟨?_,nw⟩,nd,fun x => List.mem_cons.trans (wm x).symm,?_,by simp [s,sz],by simp; omega,?_⟩
      · rw [mw]
        rintro ⟨b,hb,e⟩
        have := close g e
        exact ne (e.symm.trans (congrArg _ (Fin.ext (by omega))))
      · intro x
        simp [sm,s,md]
      · simp only [List.countP_cons,List.length_cons,bit] at bal ⊢
        cases u : odd6 (col p i) <;> cases v : odd6 (col p j) <;> simp [u,v] at f bal ⊢ <;> omega
    · have eq : col p i = col p j := congrArg pack a
      refine ⟨w,col p i :: d,nw,List.nodup_cons.mpr ⟨?_,nd⟩,?_,?_,by simp [s,sz,Nat.add_comm],by simp; omega,by rwa [eq]⟩
      · rw [md]
        rintro ⟨a,b,ha,hb,_,e,_⟩
        have := close g e
        omega
      · intro x
        rw [wm]
        exact ⟨Or.inr,fun z => z.elim (fun ex => (mw x).mpr ⟨j,Nat.le_refl _,eq.symm.trans ex.symm⟩) id⟩
      · intro x
        simp [sm,eq,s,md,eq_comm]

structure Sheet (p : Path) (k : Nat) (w d : List Nat) : Prop where
  good : Good p
  nd : w.Nodup
  distinct : d.Nodup
  seen : ∀ x, x ∈ w ↔ ∃ j, col p j = x
  ports : ∀ x, x ∈ d ↔ Double p x
  size : d.length = k
  area : w.length + k = 52
  balance : 2*w.countP odd6 + 1 = w.length + bit (col p 0) + bit (col p 51)


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem projection (p : Path) (ord : Good p) :
    ∃ w d, Sheet p (changes (p 0).1 (tailSides p 0 51 rfl)) w d := by
  obtain ⟨w,d,nw,nd,mw,md,sz,len,bal⟩ := projectAux p ord 51 0 rfl
  refine ⟨w,d,ord,nw,nd,?_,?_,sz,by omega,bal⟩
  · simp [mw]
  · simp [md,Starts,Double]

variable {p : Path} {k : Nat} {w d : List Nat}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.bound (h : Sheet p k w d) : ∀ x ∈ w, x < 64 := by
  intro x hx
  obtain ⟨i,rfl⟩ := (h.seen x).mp hx
  exact pack_lt _
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.degree (h : Sheet p k w d) (x : Nat) (hx : x ∈ d) :
    w.countP (adjacent x) ≤ 2 := by
  have dbl := (h.ports x).mp hx
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : w.filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.seen y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.good.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]


def cube := List.range 64
def emptyCols (w : List Nat) := cube.filter fun x => !w.contains x
def shade (b : Bool) (x : Nat) := odd6 x == b
variable {p : Path} {k : Nat} {w d : List Nat}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.split (h : Sheet p k w d) (f : Nat → Bool) :
    w.countP f + (emptyCols w).countP f = cube.countP f := by
  have a := partition cube w f
  have eq : (cube.filter w.contains).countP f = w.countP f := by
    apply Nat.le_antisymm (subsetCount cube w f List.nodup_range)
    simp only [List.countP_eq_length_filter]
    apply List.Nodup.length_le_of_subset (h.nd.sublist List.filter_sublist)
    intro x hx
    simp only [cube,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
    exact ⟨⟨h.bound x hx.1,hx.1⟩,hx.2⟩
  rwa [eq] at a

def cap (k : Nat) := (13+k)/2
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.capacity (h : Sheet p k w d) :
    (emptyCols w).length = 12+k ∧
    ∀ b, (12+k)/2 ≤ (emptyCols w).countP (shade b) ∧
         (emptyCols w).countP (shade b) ≤ cap k := by
  have ar := h.area
  have a := h.split (fun _ => true)
  have t (l : List Nat) : l.countP (fun _ => true) = l.length := by
    induction l <;> simp_all only [List.countP_cons, List.length_cons, ↓reduceIte, List.countP_nil,List.length_nil]
  rw [t,t,t,show cube.length = 64 by rfl] at a
  have b := h.split odd6
  rw [show cube.countP odd6 = 32 by decide] at b
  have c := h.balance
  have e (x) : bit x ≤ 1 := by unfold bit; split <;> decide
  have e0 := e (col p 0)
  have e1 := e (col p 51)
  have comp (l : List Nat) : l.countP (shade false) + l.countP odd6 = l.length := by
    induction l with
    | nil => rfl
    | cons x l ih => cases hx : odd6 x <;> simp [shade,hx] at * <;> omega
  refine ⟨by omega,?_⟩
  intro z
  have := comp (emptyCols w)
  unfold cap
  cases z
  · omega
  · rw [show shade true = odd6 by funext x; simp [shade]]
    omega

def near (s : List Nat) (x : Nat) := s.any fun y => adjacent y x

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.union (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) :
    w.countP (near s) ≤ 2*s.length := by
  induction s with
  | nil => simp [near]
  | cons y s ih =>
    have add (l : List Nat) : l.countP (near (y::s)) ≤ l.countP (adjacent y) + l.countP (near s) := by
      induction l with
      | nil => simp
      | cons x l il =>
        simp only [List.countP_cons,show near (y::s) x = (adjacent y x || near s x) by simp [near]]
        cases adjacent y x <;> cases near s x <;> simp <;> omega
    have := add w
    have u := ih (fun x hx => sub (by simp [hx]))
    have v := h.degree y (sub (by simp))
    rw [List.length_cons]
    omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.cut (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d)
    (b : Bool) (mono : ∀ y ∈ s, odd6 y = b) :
    cube.countP (near s) ≤ 2*s.length + cap k := by
  have a := h.split (near s)
  have c := (h.capacity.2 (!b)).2
  have u := h.union s sub
  have m : (emptyCols w).countP (near s) ≤ (emptyCols w).countP (shade (!b)) := by
    simp only [List.countP_eq_length_filter]
    apply List.Nodup.length_le_of_subset
      ((List.nodup_range.sublist (show List.Sublist (emptyCols w) cube from List.filter_sublist)).sublist List.filter_sublist)
    intro x hx
    obtain ⟨hx,ex⟩ := List.mem_filter.mp hx
    obtain ⟨y,hy,ad⟩ := List.any_eq_true.mp ex
    obtain ⟨i,j,_,e,_⟩ := (h.ports y).mp (sub hy)
    have lt : y<64 := e ▸ (show col p i < 64 from pack_lt _)
    have f := flip y x lt ad
    rw [mono y hy] at f
    exact List.mem_filter.mpr ⟨hx,by cases b <;> cases z : odd6 x <;> simp [shade,z] at *⟩
  omega

end Wedge

namespace Wedge

set_option maxHeartbeats 1000000 in
theorem six (a : Nat) (ha : a < 64) : cube.countP (adjacent a) = 6 := by
  have uniform : ∀ x : Fin 64, cube.countP (adjacent x.val) = 6 := by decide
  exact uniform ⟨a,ha⟩

-- Translate by a. Only the nonzero displacement of the two centers matters.
theorem two (a b : Nat) (ha : a < 64) (hb : b < 64) (ab : a ≠ b) :
    cube.countP (fun x => adjacent a x && adjacent b x) ≤ 2 := by
  let axes : List Nat := [1,2,4,8,16,32]
  have small : ∀ d : Fin 64, d.val ≠ 0 → (axes.filter (adjacent d.val)).length ≤ 2 := by
    decide
  have nz : b ^^^ a ≠ 0 := by
    intro h
    apply ab
    have t := congrArg (fun z => b ^^^ z) h
    simpa only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.xor_zero] using t
  have lt : b ^^^ a < 64 := Nat.xor_lt_two_pow (n := 6) hb ha
  rw [List.countP_eq_length_filter]
  let candidates := (axes.filter (adjacent (b ^^^ a))).map (fun i => a ^^^ i)
  have bound : candidates.length ≤ 2 := by
    unfold candidates
    rw [List.length_map]
    exact small ⟨_,lt⟩ nz
  refine Nat.le_trans ((List.nodup_range.sublist List.filter_sublist).length_le_of_subset ?_) bound
  intro x h
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp h).2
  refine List.mem_map.mpr ⟨a ^^^ x,List.mem_filter.mpr ⟨List.contains_iff_mem.mp h₁,?_⟩,?_⟩
  · rw [adjacent,Nat.xor_assoc,← Nat.xor_assoc a,Nat.xor_self,Nat.zero_xor]
    exact h₂
  · rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]

theorem triple (d : List Nat) (nd : d.Nodup) (sz : 5 ≤ d.length) (c : Nat → Bool) :
    ∃ a b z, a ∈ d ∧ b ∈ d ∧ z ∈ d ∧ a ≠ b ∧ a ≠ z ∧ b ≠ z ∧ c a = c b ∧ c a = c z := by
  have split (xs : List Nat) :
      (xs.filter c).length + (xs.filter (fun x => !c x)).length = xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      cases h : c x <;> simp [h] <;> omega
  have large : ∃ t : Bool, 3 ≤ (d.filter (fun x => c x == t)).length := by
    by_cases h : 3 ≤ (d.filter c).length
    · exact ⟨true, by simpa using h⟩
    · have h' : 3 ≤ (d.filter (fun x => !c x)).length := by
        have := split d
        omega
      exact ⟨false, by simpa using h'⟩
  obtain ⟨t,ht⟩ := large
  have hn : (d.filter (fun x => c x == t)).Nodup := nd.filter (fun x => c x == t)
  have hm (a : Nat) (h : a ∈ d.filter (fun x => c x == t)) : a ∈ d ∧ c a = t :=
    ⟨(List.mem_filter.mp h).1, eq_of_beq (List.mem_filter.mp h).2⟩
  generalize d.filter (fun x => c x == t) = xs at ht hn hm
  revert ht hn hm
  match xs with
  | a :: b :: z :: _ =>
    intro _ hn hm
    have ha := hm a (by simp)
    have hb := hm b (by simp)
    have hz := hm z (by simp)
    simp only [List.nodup_cons, List.mem_cons, not_or] at hn
    exact ⟨a, b, z, ha.1, hb.1, hz.1, hn.1.1, hn.1.2.1, hn.2.1.1,
      ha.2.trans hb.2.symm, ha.2.trans hz.2.symm⟩
  | [] | [_] | [_, _] => simp


def overlap (a b : Nat) := cube.countP (fun x => adjacent a x && adjacent b x)

-- The first two terms of inclusion-exclusion suffice, even if a column
-- neighbors all three ports.
theorem coverBound (a b c : Nat) :
    cube.countP (adjacent a) + cube.countP (adjacent b) + cube.countP (adjacent c) ≤
    cube.countP (near [a,b,c]) + overlap a b + overlap a c + overlap b c := by
  unfold overlap
  generalize cube = l
  induction l with
  | nil => simp
  | cons x xs ih =>
    have eq : near [a,b,c] x = (adjacent a x || adjacent b x || adjacent c x) := by
      simp [near,Bool.or_assoc]
    simp only [List.countP_cons,eq]
    cases adjacent a x <;> cases adjacent b x <;> cases adjacent c x <;> simp <;> omega

theorem recover (x : Nat) (hx : x < 64) : ∃ u : Word 6, pack u = x := by
  have all : ∀ y : Fin 64, pack (fun i : Fin 6 => y.val.testBit i.val) = y.val := by decide
  exact ⟨_,all ⟨x,hx⟩⟩

def Port (p : Path) (u : Word 6) : Prop :=
  ∃ i j, (p i).1 ≠ (p j).1 ∧ (p i).2 = u ∧ (p j).2 = u
def Near (u v : Word 6) : Prop := u ≠ v ∧ ∃ x, wordAdj u x ∧ wordAdj v x
def Fork (p : Path) : Prop :=
  ∃ u v w, Port p u ∧ Port p v ∧ Port p w ∧ Near u v ∧ Near u w ∧ v ≠ w

theorem liftNear (u v : Word 6) (a b : Nat) (hu : pack u = a) (hv : pack v = b)
    (ab : a ≠ b) (pos : 0 < overlap a b) : Near u v := by
  refine ⟨fun e => ab (hu.symm.trans ((congrArg pack e).trans hv)), ?_⟩
  rw [overlap,List.countP_eq_length_filter] at pos
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos pos)
  obtain ⟨mem,ex⟩ := List.mem_filter.mp hx
  obtain ⟨z,ez⟩ := recover x (List.mem_range.mp mem)
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ex
  exact ⟨z,(adj_pack _ _).mp (by rw [hu,ez]; exact ha),
           (adj_pack _ _).mp (by rw [hv,ez]; exact hb)⟩

variable {p : Path} {k : Nat} {w d : List Nat}
theorem Sheet.port (h : Sheet p k w d) (a : Nat) (ha : a ∈ d) :
    ∃ u, Port p u ∧ pack u = a := by
  obtain ⟨i,j,_,u,v,neq⟩ := (h.ports a).mp ha
  exact ⟨(p i).2,⟨i,j,neq,rfl,pack_injective (v.trans u.symm)⟩,u⟩

theorem Near.symm {u v} (h : Near u v) : Near v u := by
  obtain ⟨ne,x,hx,hy⟩ := h
  exact ⟨ne.symm,x,hy,hx⟩


end Wedge
namespace Wedge

def jumps : List Bool → Nat
  | [] => 0
  | x :: xs => changes x xs

theorem skipRun (b : Bool) (n : Nat) (xs : List Bool) :
    changes b (List.replicate n b ++ xs) = changes b xs := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,changes,ih]

theorem stepRun (b t : Bool) (n : Nat) (xs : List Bool) :
    changes b (List.replicate (n+1) t ++ xs) =
    (if b = t then 0 else 1) + changes t xs := by
  rw [List.replicate_succ,List.cons_append,changes,skipRun]

theorem lastRun (b t : Bool) (n : Nat) :
    changes b (List.replicate (n+1) t) = (if b = t then 0 else 1) := by
  simpa only [List.append_nil,changes,Nat.add_zero] using stepRun b t n []

theorem jumpsRun (b : Bool) (n : Nat) (xs : List Bool) :
    jumps (List.replicate (n+1) b ++ xs) = changes b xs := by
  rw [List.replicate_succ,List.cons_append,jumps,skipRun]


end Wedge
namespace Wedge

def Carries (s : Fin 52 → Bool) (q : Fin 52 → Word 6) (n : Nat) :=
  ∃ i j, s i ≠ s j ∧ q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)

theorem Carries.port {s : Fin 52 → Bool} {q : Fin 52 → Word 6} {k n : Nat}
    {w d : List Nat} (h : Carries s q n) (lt : n < 64)
    (sh : Sheet (fun i => (s i,q i)) k w d) : n ∈ d := by
  obtain ⟨i,j,ne,u,v⟩ := h
  have tab : ∀ x : Fin 64, pack (fun h : Fin 6 => x.val.testBit h.val) = x.val := by decide
  have eq := tab ⟨n,lt⟩
  have a : pack (q i) = n := (congrArg pack u).trans eq
  have b : pack (q j) = n := (congrArg pack v).trans eq
  apply (sh.ports n).mpr
  rcases (sh.good.2 i j).mp (Or.inr ⟨ne,u.trans v.symm⟩) with e|e
  · exact ⟨i,j,e,a,b,ne⟩
  · exact ⟨j,i,e,b,a,Ne.symm ne⟩


end Wedge
section
namespace Wedge.Glued
open Wedge
set_option maxHeartbeats 5000000 in
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

set_option maxHeartbeats 5000000 in
def pos (i : Nat) := 2^(2*i)
set_option maxHeartbeats 5000000 in
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 5000000 in
abbrev Assignment := Nat → Bool
set_option maxHeartbeats 5000000 in
def slot (x s : Nat) := 1+x+64*s
set_option maxHeartbeats 5000000 in
def project (x : Nat) := (x-1)%64
set_option maxHeartbeats 5000000 in
def sheet (x : Nat) := (x-1)/64
set_option maxHeartbeats 5000000 in
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
set_option maxHeartbeats 5000000 in
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
set_option maxHeartbeats 5000000 in
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

set_option maxHeartbeats 5000000 in
def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 5000000 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 5000000 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 5000000 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 5000000 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 5000000 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

set_option maxHeartbeats 5000000 in
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
set_option maxHeartbeats 5000000 in
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
set_option maxHeartbeats 5000000 in
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

variable {p : Path}
set_option maxHeartbeats 5000000 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 5000000 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 5000000 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2
open scoped Classical
set_option maxHeartbeats 5000000 in
noncomputable def assign (p : Path) (n : Nat) : Bool := decide (Seen p ((n-1)%64) ((n-1)/64))
set_option maxHeartbeats 5000000 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]


set_option maxHeartbeats 5000000 in
theorem forest (h : Good p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.2 i j).mp
          unfold Wedge.Glued.near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li
set_option maxHeartbeats 5000000 in
theorem cycleC (m : Good p) (xs : List Nat) (h : cycleOK xs) : Valid (assign p) (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply forest m xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))

end Wedge.Glued

end
section
namespace Wedge.Glued
open  Wedge
variable {p : Path} {x : Nat}
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def idAt (p : Path) (i : Fin 52) := slot (col p i) (layer p i)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def inside (x : Nat) : Prop := 1 ≤ x ∧ x ≤ 128
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
instance (x) : Decidable (inside x) := by unfold inside; infer_instance
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem inv (h : inside x) : slot (project x) (sheet x) = x := by
  unfold inside at h; unfold slot project sheet; omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem proj (p : Path) (i) : project (idAt p i) = col p i := by
  have := col_lt p i
  unfold project idAt slot; omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem side (p : Path) (i) : sheet (idAt p i) = layer p i := by
  have := col_lt p i
  unfold sheet idAt slot; omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem bounds (p : Path) (i) : inside (idAt p i) := by
  have := col_lt p i
  have := layer_lt p i
  unfold inside idAt slot; omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem hit {x} (b : inside x) : assign p x = true ↔ ∃ i, idAt p i = x := by
  have eq := inv b
  have h := cell (p:=p) (x:=project x) (s:=sheet x) (by unfold project; omega)
    (by unfold inside at b; unfold sheet; omega)
  rw [eq] at h
  rw [h]
  constructor
  · rintro ⟨i,ci,li⟩
    exact ⟨i,by rw [idAt,ci,li,eq]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,(proj p i).symm,(side p i).symm⟩
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem edge (h : Good p) (i j) :
    near (idAt p i) (idAt p j) = true ↔ i.val+1=j.val ∨ j.val+1=i.val := by
  rw [←h.2,near,proj,proj,side,side]
  by_cases e : (p i).1 = (p j).1
  · rw [if_pos ((layer_eq p i j).mpr e)]
    simp [e,col,adj_pack]
  rw [if_neg (mt (layer_eq p i j).mp e)]
  simp [e,col,pack_injective.eq_iff]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem inj (h : Good p) : Function.Injective (idAt p) := by
  intro i j e
  have a := congrArg project e
  have b := congrArg sheet e
  rw [proj,proj] at a
  rw [side,side] at b
  exact h.1 (Prod.ext ((layer_eq _ _ _).mp b) (pack_injective a))


open scoped Classical
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
noncomputable def rank (p : Path) (x : Nat) : Nat :=
  if h : ∃ i, idAt p i = x then (Classical.choose h).val else 0
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem rankAt (g : Good p) (i : Fin 52) : rank p (idAt p i) = i.val := by
  unfold rank
  have h : ∃ j, idAt p j = idAt p i := ⟨i,rfl⟩
  rw [dif_pos h]
  exact congrArg Fin.val (inj g (Classical.choose_spec h))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def turn (x y z : Nat) := inside x ∧ inside y ∧ inside z ∧ near y x ∧ near y z ∧ x ≠ z
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
instance (x y z) : Decidable (turn x y z) := by unfold turn; infer_instance

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem twoSteps (g : Good p) {x y z : Nat} (t : turn x y z)
    (a : assign p x) (b : assign p y) (c : assign p z) :
    rank p x + 2 = rank p z ∨ rank p z + 2 = rank p x := by
  obtain ⟨bx,byy,bz,xy,yz,ne⟩ := t
  obtain ⟨i,rfl⟩ := (hit bx).mp a
  obtain ⟨j,rfl⟩ := (hit byy).mp b
  obtain ⟨k,rfl⟩ := (hit bz).mp c
  rw [rankAt g,rankAt g]
  have sep : i ≠ k := fun e => ne (congrArg _ e)
  have u := (edge g j i).mp xy
  have v := (edge g j k).mp yz
  omega

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
noncomputable def phase (p : Path) (x : Nat) := decide (rank p x / 2 % 2 = 1)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem opposite (g : Good p) {x y z : Nat} (t : turn x y z)
    (a : assign p x) (b : assign p y) (c : assign p z) :
    phase p x ≠ phase p z := by
  have := twoSteps g t a b c
  unfold phase
  simp only [ne_eq,decide_eq_decide]
  omega

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
noncomputable def extended (p : Path) (start n : Nat) :=
  if n ≤ start then assign p n else phase p (n-start)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem phaseC (g : Good p) (start : Nat) (bound : 128 ≤ start) (x y z : Nat)
    (t : turn x y z) (sign : Bool) :
    Valid (extended p start)
      (lits neg [x,y,z] ||| lits (if sign then pos else neg) [start+x,start+z]) := by
  let f := extended p start
  have same (v : Nat) (bv : inside v) : f v = assign p v := by
    unfold f extended; rw [if_pos (Nat.le_trans bv.2 bound)]
  have ext (v : Nat) (bv : inside v) : f (start+v) = phase p v := by
    unfold inside at bv; unfold f extended
    rw [if_neg (by omega),Nat.add_sub_cancel_left]
  by_cases a : assign p x
  · by_cases b : assign p y
    · by_cases c : assign p z
      · apply right
        have ne := opposite g t a b c
        rw [←ext x t.1,←ext z t.2.2.1] at ne
        cases sign <;> simp only [Bool.false_eq_true,↓reduceIte]
        · by_cases h : f (start+x)
          · exact anyOk (x:=start+z) (by simp) (negOk (fun hz => ne (h.trans hz.symm)))
          · exact anyOk (x:=start+x) (by simp) (negOk h)
        · by_cases h : f (start+x)
          · exact anyOk (x:=start+x) (by simp) (posOk h)
          · exact anyOk (x:=start+z) (by simp) (posOk (by apply Classical.byContradiction; intro hz; exact ne ((Bool.eq_false_iff.mpr h).trans (Bool.eq_false_iff.mpr hz).symm)))
      · apply left; exact anyOk (x:=z) (by simp) (negOk (by change f z ≠ true; rw [same z t.2.2.1]; exact c))
    · apply left; exact anyOk (x:=y) (by simp) (negOk (by change f y ≠ true; rw [same y t.2.1]; exact b))
  · apply left; exact anyOk (x:=x) (by simp) (negOk (by change f x ≠ true; rw [same x t.1]; exact a))

end Wedge.Glued

end
section
namespace Wedge.Glued
open Wedge
variable {p : Path} {x y z m i j : Nat}
def touches (x y : Nat) := inside x ∧ inside y ∧ near x y
theorem oneStep (g : Good p) (t : touches x y) (a : assign p x) (b : assign p y) :
    rank p x + 1 = rank p y ∨ rank p y + 1 = rank p x := by
  obtain ⟨bx,byy,xy⟩ := t
  obtain ⟨i,rfl⟩ := (hit bx).mp a
  obtain ⟨j,rfl⟩ := (hit byy).mp b
  rw [rankAt g,rankAt g]
  exact (edge g i j).mp xy
def consecutive (m i j : Nat) := (i+1)%m=j ∨ (j+1)%m=i
def label (p : Path) (m x i : Nat) := assign p x = true ∧ rank p x % m = i
theorem neighborLabel (g : Good p) (t : touches x y)
    (a : label p m x i) (b : label p m y j) : consecutive m i j := by
  obtain ⟨a,rfl⟩ := a
  obtain ⟨b,rfl⟩ := b
  rcases oneStep g t a b with e|e
  · left; rw [Nat.mod_add_mod,e]
  · right; rw [Nat.mod_add_mod,e]
theorem different (g : Good p) (t : turn x y z) (hm : m=3 ∨ m=5)
    (a : label p m x i) (b : assign p y) (c : label p m z i) : False := by
  have := twoSteps g t a.1 b c.1
  have u := a.2
  have v := c.2
  rcases hm with rfl|rfl <;> omega
variable (f : Assignment) (idx : Nat → Nat → Nat)
structure Labels (p : Path) (m : Nat) : Prop where
  phys : ∀ v, inside v → f v = assign p v
  spec : ∀ v, inside v → ∀ i, i < m → (f (idx v i) = true ↔ label p m v i)
theorem chooseC (h : Labels f idx p m) (hm : 0 < m) (hx : inside x) :
    Valid f (neg x ||| lits pos ((List.range m).map (idx x))) := by
  by_cases e : f x
  · rw [h.phys x hx] at e
    have l := Nat.mod_lt (rank p x) hm
    exact right (anyOk (List.mem_map.mpr ⟨_, List.mem_range.mpr l,rfl⟩)
      (posOk ((h.spec x hx _ l).mpr ⟨e,rfl⟩)))
  exact left (negOk e)
theorem adjacentC (h : Labels f idx p m) (g : Good p) (t : touches x y)
    (hi : i < m) (hj : j < m) (no : ¬consecutive m i j) :
    Valid f (neg (idx x i) ||| neg (idx y j)) := by
  by_cases e : f (idx x i)
  · exact right (negOk (fun b => no (neighborLabel g t ((h.spec x t.1 i hi).mp e)
      ((h.spec y t.2.1 j hj).mp b))))
  exact left (negOk e)
theorem differentC (h : Labels f idx p m) (g : Good p) (t : turn x y z)
    (hm : m=3 ∨ m=5) (hi : i < m) :
    Valid f (neg (idx x i) ||| (neg y ||| neg (idx z i))) := by
  by_cases a : f (idx x i)
  · apply right
    by_cases b : f y
    · rw [h.phys y t.2.1] at b
      exact right (negOk (fun c => different g t hm ((h.spec x t.1 i hi).mp a) b
        ((h.spec z t.2.2.1 i hi).mp c)))
    exact left (negOk b)
  exact left (negOk a)

end Wedge.Glued

end
section
namespace Wedge.Glued
open Wedge
open scoped Classical
variable {p : Path} {f : Assignment} {n : Nat}
def ind (n x i : Nat) := n + 128*i + x
noncomputable def fill (p : Path) (m n : Nat) (u : Nat) : Bool :=
  decide (label p m ((u-n-1)%128+1) ((u-n-1)/128))
noncomputable def extend (p : Path) (f : Assignment) (n u : Nat) :=
  if u ≤ n then f u else if u ≤ n+384 then fill p 3 n u else fill p 5 (n+384) u
theorem atInd (p : Path) (m n x i : Nat) (h : inside x) :
    fill p m n (ind n x i) = true ↔ label p m x i := by
  unfold inside at h
  unfold fill ind
  rw [decide_eq_true_eq,show (n+128*i+x-n-1)%128+1=x by omega,
      show (n+128*i+x-n-1)/128=i by omega]
theorem extendLabels (b : 128 ≤ n) (a : ∀ x, inside x → f x = assign p x) :
    (∀ u, u ≤ n → extend p f n u = f u) ∧
    Labels (extend p f n) (ind n) p 3 ∧ Labels (extend p f n) (ind (n+384)) p 5 := by
  have unchanged (u) (h : u ≤ n) : extend p f n u = f u := by simp [extend,h]
  have phys (v) (h : inside v) := (unchanged v (Nat.le_trans h.2 b)).trans (a v h)
  refine ⟨unchanged,⟨phys,?_⟩,⟨phys,?_⟩⟩
  · intro v hv i hi
    unfold extend
    rw [if_neg (by unfold inside at hv; unfold ind; omega),if_pos (by unfold inside at hv; unfold ind; omega)]
    exact atInd _ _ _ _ _ hv
  · intro v hv i hi
    unfold extend
    rw [if_neg (by unfold inside at hv; unfold ind; omega),if_neg (by unfold inside at hv; unfold ind; omega)]
    exact atInd _ _ _ _ _ hv

end Wedge.Glued

end
section
namespace Wedge
open Wedge

set_option maxHeartbeats 2000000 in
theorem oddBudget {p k w d} (h : Sheet p k w d) (hk : k%2=1) :
    odd6 (col p 0) = odd6 (col p 51) ∧
    (emptyCols w).countP odd6 + bit (col p 0) = cap k := by
  have a := h.split odd6
  rw [show cube.countP odd6 = 32 by decide] at a
  have b := h.balance
  have c := h.area
  unfold cap
  unfold bit at *
  cases x : odd6 (col p 0) <;> cases y : odd6 (col p 51) <;>
    simp only [x,y,Bool.false_eq_true,↓reduceIte] at b ⊢ <;> first | omega | exact ⟨True.intro,by omega⟩

set_option maxHeartbeats 2000000 in
theorem tight {p k w d} (h : Sheet p k w d) (hk : k%2=1)
    (s : List Nat) (sub : s ⊆ d) (mono : ∀ x ∈ s, odd6 x = false) :
    cube.countP (near s) + bit (col p 0) ≤ 2*s.length + cap k := by
  have m : (emptyCols w).countP (near s) ≤ (emptyCols w).countP odd6 := by
    simp only [List.countP_eq_length_filter]
    apply List.Nodup.length_le_of_subset
      ((List.nodup_range.sublist (show List.Sublist (emptyCols w) cube from List.filter_sublist)).sublist List.filter_sublist)
    intro x hx
    obtain ⟨hx,ex⟩ := List.mem_filter.mp hx
    obtain ⟨y,hy,ad⟩ := List.any_eq_true.mp ex
    obtain ⟨i,j,_,e,_⟩ := (h.ports y).mp (sub hy)
    have lt : y<64 := e ▸ (show col p i < 64 from pack_lt _)
    have f := flip y x lt ad
    rw [mono y hy] at f
    exact List.mem_filter.mpr ⟨hx,by simpa using f⟩
  have := h.union s sub
  have a := h.split (near s)
  have b := (oddBudget h hk).2
  omega

end Wedge

end
section
namespace Wedge.Slack
open Wedge
set_option maxHeartbeats 3000000 in
def mult (s : List Nat) (x : Nat) := s.countP (fun y => adjacent y x)
set_option maxHeartbeats 3000000 in
def demand (s l : List Nat) := ((l.map (mult s)).sum)
set_option maxHeartbeats 3000000 in
def outside (s : List Nat) (x : Nat) := decide (mult s x = 0)
set_option maxHeartbeats 3000000 in
def extra (s l : List Nat) := (l.map fun x => mult s x - 1).sum
set_option maxHeartbeats 3000000 in
def pool (s l : List Nat) := l.countP fun x => decide (0 < mult s x)
set_option maxHeartbeats 3000000 in
def side (b : Bool) := cube.filter (shade b)
set_option maxHeartbeats 3000000 in
def losses (s w : List Nat) (b : Bool) :=
  ((side b).filter fun x => !w.contains x).countP (outside s) +
  extra s ((side b).filter w.contains)
set_option maxHeartbeats 3000000 in
theorem debit (s w l : List Nat) :
    pool s l + ((l.filter fun x => !w.contains x).countP (outside s) + extra s (l.filter w.contains)) =
    (l.filter fun x => !w.contains x).length + demand s (l.filter w.contains) := by
  induction l with
  | nil => simp [pool,extra,demand]
  | cons x l ih =>
    cases hx : w.contains x <;> by_cases hz : mult s x = 0 <;>
      simp only [pool,extra,demand,List.countP_cons,List.filter_cons,List.map_cons,List.sum_cons,
        hx,Bool.not_true,Bool.not_false,if_true,Bool.false_eq_true,if_false,List.length_cons,
        outside,decide_eq_true_eq] at * <;> (repeat' split) <;> omega
set_option maxHeartbeats 3000000 in
theorem countMore (x : Nat) (s l : List Nat) :
    demand (x::s) l = l.countP (adjacent x) + demand s l := by
  induction l with
  | nil => simp [demand]
  | cons z l ih =>
    simp only [demand,List.map_cons,List.sum_cons,List.countP_cons,mult] at *
    split <;> omega
variable {p : Path} {k : Nat} {w d : List Nat}
set_option maxHeartbeats 3000000 in
theorem paid (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) (b : Bool) :
    demand s ((side b).filter w.contains) ≤ 2*s.length := by
  induction s with
  | nil =>
    have zero (l : List Nat) : demand [] l = 0 := by
      induction l <;> simp_all only [demand,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        mult,List.countP_nil,Nat.zero_add]
    rw [zero]; simp
  | cons x s ih =>
    have nd : (side b).Nodup := List.nodup_range.sublist List.filter_sublist
    have one : ((side b).filter w.contains).countP (adjacent x) ≤ w.countP (adjacent x) := by
      simp only [List.countP_eq_length_filter]
      apply List.Nodup.length_le_of_subset ((nd.sublist List.filter_sublist).sublist List.filter_sublist)
      intro z hz
      simp only [List.mem_filter,List.contains_iff_mem] at hz ⊢
      exact ⟨hz.1.2,hz.2⟩
    have := h.degree x (sub (by simp))
    have := ih (fun _ hz => sub (List.mem_cons_of_mem _ hz))
    rw [countMore,List.length_cons]
    omega
set_option maxHeartbeats 3000000 in
theorem cut (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) (b : Bool) :
    pool s (side b) + losses s w b ≤ cap k + 2*s.length := by
  have a := (h.capacity.2 b).2
  rw [List.countP_eq_length_filter] at a
  have bound : ((side b).filter fun x => !w.contains x).length ≤ cap k := by
    simpa only [side,emptyCols,List.filter_filter,Bool.and_comm] using a
  unfold losses
  rw [debit]
  exact Nat.add_le_add bound (paid h s sub b)
set_option maxHeartbeats 3000000 in
theorem oddCut (h : Sheet p k w d) (hk : k%2=1) (s : List Nat) (sub : s ⊆ d) :
    pool s (side true) + losses s w true + bit (col p 0) ≤ cap k + 2*s.length := by
  have a := (oddBudget h hk).2
  rw [List.countP_eq_length_filter] at a
  have bound : ((side true).filter fun x => !w.contains x).length + bit (col p 0) = cap k := by
    simpa [side,emptyCols,shade,List.filter_filter,Bool.and_comm] using a
  unfold losses
  rw [debit]
  have := paid h s sub true
  omega

end Wedge.Slack

end
section
namespace Wedge.Slack
open Wedge
set_option maxHeartbeats 3000000 in
theorem charge5_0 {p : Path} {w d} (h : Sheet p 5 w d) (sub : [0, 40, 48] ⊆ d) :
    losses [0, 40, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 40, 48] (side true) = 13 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge5_1 {p : Path} {w d} (h : Sheet p 5 w d) (sub : [0, 12, 48] ⊆ d) :
    losses [0, 12, 48] w true + bit (col p 0) ≤ 1 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 12, 48] (side true) = 14 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge6_0 {p : Path} {w d} (h : Sheet p 6 w d) (sub : [0, 40, 48] ⊆ d) :
    losses [0, 40, 48] w true ≤ 2 := by
  have t := cut h _ sub true
  rw [show pool [0, 40, 48] (side true) = 13 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge6_1 {p : Path} {w d} (h : Sheet p 6 w d) (sub : [0, 12, 48] ⊆ d) :
    losses [0, 12, 48] w true ≤ 1 := by
  have t := cut h _ sub true
  rw [show pool [0, 12, 48] (side true) = 14 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge7_0 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 24, 40, 48] ⊆ d) :
    losses [0, 24, 40, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 24, 40, 48] (side true) = 16 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge7_1 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 36, 40, 48] ⊆ d) :
    losses [0, 36, 40, 48] w true + bit (col p 0) ≤ 3 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 36, 40, 48] (side true) = 15 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge7_2 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 20, 40, 48] ⊆ d) :
    losses [0, 20, 40, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 20, 40, 48] (side true) = 16 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge7_3 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 60, 12, 48] ⊆ d) :
    losses [0, 60, 12, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 60, 12, 48] (side true) = 16 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega

end Wedge.Slack

end
section
namespace Wedge.Slack
open Wedge
def penalty (s w : List Nat) (x : Nat) :=
  if w.contains x then mult s x - 1 else if mult s x = 0 then 1 else 0
theorem sumLoss (s w l : List Nat) :
    ((l.filter fun x => !w.contains x).countP (outside s) + extra s (l.filter w.contains)) =
    (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp [extra]
  | cons x l ih =>
    cases a : w.contains x <;>
      simp only [List.filter_cons,a,penalty,extra,List.map_cons,List.sum_cons,Bool.not_true,
         Bool.not_false,Bool.false_eq_true,if_true,if_false,List.countP_cons,outside,decide_eq_true_eq] at *
    all_goals omega
theorem point (s w l : List Nat) (x : Nat) (hx : x ∈ l) :
    penalty s w x ≤ (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hx with rfl|h
    · omega
    have := ih h
    omega
theorem pair (s w l : List Nat) (x y : Nat) (hx : x ∈ l) (hy : y ∈ l) (ne : x ≠ y) :
    penalty s w x + penalty s w y ≤ (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hx with rfl|h <;> rcases List.mem_cons.mp hy with rfl|k
    · contradiction
    · have := point s w l y k; omega
    · have := point s w l x h; omega
    · have := ih h k; omega
def regular (s w : List Nat) (x : Nat) := penalty s w x = 0
variable {p : Path} {k : Nat} {w d : List Nat}
theorem pairCut (h : Sheet p k w d) (hk : k=5 ∨ k=6) (sub : [0,12,48] ⊆ d)
    (x y : Nat) (hx : x ∈ side true) (hy : y ∈ side true) (ne : x ≠ y) :
    regular [0,12,48] w x ∨ regular [0,12,48] w y := by
  have a : losses [0,12,48] w true ≤ 1 := by
    rcases hk with rfl|rfl
    · have := charge5_1 h sub; omega
    exact charge6_1 h sub
  unfold losses at a
  rw [sumLoss] at a
  have := pair [0,12,48] w _ x y hx hy ne
  unfold regular; omega
theorem endCut (h : Sheet p 5 w d) (sub : [0,12,48] ⊆ d)
    (x : Nat) (hx : x ∈ side true) (odd : odd6 (col p 0)) :
    regular [0,12,48] w x := by
  have a := charge5_1 h sub
  unfold losses bit at a
  rw [sumLoss,if_pos odd] at a
  have := point [0,12,48] w _ x hx
  unfold regular; omega

end Wedge.Slack

end
section
namespace Wedge.Glued
open Wedge
set_option maxHeartbeats 2000000 in
def miss (w : List Nat) (x : Nat) := ((List.range x).filter fun y => !w.contains y).length
set_option maxHeartbeats 2000000 in
def hole (x : Nat) := 345+x
set_option maxHeartbeats 2000000 in
def threshold (x j : Nat) := 408+18*x+j
set_option maxHeartbeats 2000000 in
noncomputable def counter (w : List Nat) (f : Assignment) (n : Nat) : Bool :=
  if n ≤ 344 then f n else if n ≤ 408 then !(w.contains (n-345))
  else decide ((n-409)%18+1 ≤ miss w ((n-409)/18))
set_option maxHeartbeats 2000000 in
theorem step (w : List Nat) (x : Nat) :
    miss w (x+1) = miss w x + if x ∈ w then 0 else 1 := by
  unfold miss
  rw [List.range_succ,List.filter_append,List.length_append]
  by_cases hx : x ∈ w <;> simp [hx]
variable {f : Assignment} {w : List Nat}
set_option maxHeartbeats 2000000 in
structure Counts (f : Assignment) (w : List Nat) : Prop where
  empty : ∀ x, x<64 → (f (hole x) = true ↔ x ∉ w)
  value : ∀ x j, x≤64 → 1≤j → j≤18 → (f (threshold x j) = true ↔ j ≤ miss w x)
set_option maxHeartbeats 2000000 in
theorem counterOK (w : List Nat) (f : Assignment) : Counts (counter w f) w := by
  constructor
  · intro x hx
    rw [counter,if_neg (by unfold hole;omega),if_pos (by unfold hole;omega)]
    simp [hole]
  intro x j _ h l
  unfold counter threshold
  rw [if_neg (by omega),if_neg (by omega),decide_eq_true_eq,
      show (408+18*x+j-409)%18+1=j by omega,show (408+18*x+j-409)/18=x by omega]
set_option maxHeartbeats 2000000 in
theorem stayC (h : Counts f w) (x j : Nat) (hx : x < 64) (ok : 1≤j ∧ j≤18) :
    Valid f (neg (threshold x j) ||| pos (threshold (x+1) j)) := by
  by_cases b : f (threshold x j)
  · apply right; apply posOk
    rw [h.value _ _ (by omega) ok.1 ok.2] at b
    rw [h.value _ _ (by omega) ok.1 ok.2]
    rw [step];omega
  exact left (negOk b)
set_option maxHeartbeats 2000000 in
theorem firstC (h : Counts f w) (x : Nat) (hx : x<64) :
    Valid f (neg (hole x) ||| pos (threshold (x+1) 1)) := by
  by_cases a : f (hole x)
  · apply right; apply posOk
    rw [h.value _ _ (by omega) (by decide) (by decide),step,if_neg ((h.empty _ hx).mp a)]
    omega
  exact left (negOk a)
set_option maxHeartbeats 2000000 in
theorem incC (h : Counts f w) (x j : Nat) (ok : x<64 ∧ 2≤j ∧ j≤18) :
    Valid f (neg (hole x) ||| (neg (threshold x (j-1)) ||| pos (threshold (x+1) j))) := by
  by_cases a : f (hole x)
  · apply right
    by_cases b : f (threshold x (j-1))
    · apply right; apply posOk
      obtain ⟨hx,l,u⟩ := ok
      rw [h.value _ _ (by omega) (by omega) (by omega)] at b
      rw [h.value _ _ (by omega) (by omega) u,step,if_neg ((h.empty _ hx).mp a)]
      omega
    exact left (negOk b)
  exact left (negOk a)
set_option maxHeartbeats 2000000 in
theorem capC {p : Path} {d} (s : Sheet p 5 w d) (h : Counts f w) :
    Valid f (neg (threshold 64 18)) := by
  apply negOk
  rw [ne_eq,h.value _ _ (by decide) (by decide) (by decide)]
  have b : miss w 64 = 12+5 := s.capacity.1
  omega

end Wedge.Glued

end
section
namespace CertFive
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end CertFive

namespace CertFive
open Wedge
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x s : Nat) := 129+x+64*s
def digit (x s i : Nat) := 257+12*s + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,12,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

abbrev columns := Wedge.Slack.side
abbrev mult := Wedge.Slack.mult ports
def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

end CertFive

open Wedge
namespace Q7.FiveReach
open  CertFive
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
structure Physical (d t : List Nat) (p : Path) : Prop where
  ord : Good p
  sh : Wedge.Sheet p 5 t d
  num : (p 0).1 ≠ (p 51).1
  dbl : ∀ x ∈ ports, Double p x

variable {p : Path} {d : List Nat} {t : List Nat}

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical d t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical d t p) : layer p 51 = 1 := by
  have a := h.num
  exact if_neg (Ne.symm a)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
def endCol (p : Path) (s : Nat) := if s=0 then col p 0 else col p 51

open scoped Classical
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 256 then endCol p ((n-129)/64) = (n-129)%64
                else ∃ s i, s < 2 ∧ i < 6 ∧ digit (endCol p s) s i = n)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]


set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem atEnd {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (endpoint x s) = true ↔ endCol p s = x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),
    show (129+x+64*s-129)/64=s by omega,show (129+x+64*s-129)%64=x by omega]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem bits {x s i : Nat} (hx : x < 64) (hs : s < 2) (hi : i < 6)
    (a : assign p (endpoint x s) = true) : assign p (digit x s i) = true := by
  have lo : 256 < digit x s i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨s,i,hs,hi,by rw [(atEnd hx hs).mp a]⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical d t p) (k : Nat) (_ : k < 12)
    (a : assign p (257+2*k) = true) (b : assign p (258+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨s,i,hs,hi,dx⟩ := a
  obtain ⟨u,j,hu,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : s = u ∧ i = j := by
    cases bx : (endCol p s).testBit i <;> cases byy : (endCol p u).testBit j <;>
      simp only [bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> omega
  rw [eq.1,eq.2] at dx
  omega

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical d t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ t := by
  rw [present, cell hx (by decide),cell hx (by decide), h.sh.seen]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical d t p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.ord.2 i j).mp
          unfold CertFive.near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li

end Q7.FiveReach

end
section
namespace Q7.FiveReach
open  CertFive Wedge
variable {p : Path} {d t : List Nat}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
def idAt (p : Path) (i : Fin 52) := slot (col p i) (layer p i)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
def inside (x : Nat) : Prop := 1 ≤ x ∧ x ≤ 128
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
instance (x) : Decidable (inside x) := by unfold inside; infer_instance
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem inv (h : inside x) : slot (project x) (sheet x) = x := by
  unfold inside at h; unfold slot project sheet; omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem proj (p : Path) (i) : project (idAt p i) = col p i := by
  have := col_lt p i
  unfold project idAt slot; omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem side (p : Path) (i) : sheet (idAt p i) = layer p i := by
  have := col_lt p i
  unfold sheet idAt slot; omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem bounds (p : Path) (i) : inside (idAt p i) := by
  have := col_lt p i
  have := layer_lt p i
  unfold inside idAt slot; omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem hit {x} (b : inside x) : assign p x = true ↔ ∃ i, idAt p i = x := by
  have eq := inv b
  have h := cell (p:=p) (x:=project x) (s:=sheet x) (by unfold project; omega)
    (by unfold inside at b; unfold sheet; omega)
  rw [eq] at h
  rw [h]
  constructor
  · rintro ⟨i,ci,li⟩
    exact ⟨i,by rw [idAt,ci,li,eq]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,(proj p i).symm,(side p i).symm⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem edge (h : Physical d t p) (i j) :
    near (idAt p i) (idAt p j) = true ↔ i.val+1=j.val ∨ j.val+1=i.val := by
  rw [←h.ord.2,CertFive.near,proj,proj,side,side]
  by_cases e : (p i).1 = (p j).1
  · rw [if_pos ((layer_eq p i j).mpr e)]
    simp [e,col,adj_pack]
  rw [if_neg (mt (layer_eq p i j).mp e)]
  simp [e,col,pack_injective.eq_iff]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem inj (h : Physical d t p) : Function.Injective (idAt p) := by
  intro i j e
  have a := congrArg project e
  have b := congrArg sheet e
  rw [proj,proj] at a
  rw [side,side] at b
  exact h.ord.1 (Prod.ext ((layer_eq _ _ _).mp b) (pack_injective a))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
def triple (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=3 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
instance (x ns) : Decidable (triple x ns) := by unfold triple; infer_instance
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem upper (h : Physical d t p) (x ns) (ok : triple x ns)
    (a : assign p x) (all : ∀ y ∈ ns, assign p y = true) : False := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have sub : ns ⊆ [idAt p l,idAt p r] := by
    intro y hy
    obtain ⟨b,e⟩ := ok.2.2.2 y hy
    obtain ⟨j,rfl⟩ := (hit b).mp (all y hy)
    rcases (edge h i j).mp e with f|f
    · have : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
      simp [this]
    · have : j=l := Fin.ext (by simp [l];omega)
      simp [this]
  have a := ok.2.1.length_le_of_subset sub
  rw [ok.2.2.1] at a
  contradiction

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
def six (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=6 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
instance (x ns) : Decidable (six x ns) := by unfold six; infer_instance
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem cap7 (x : Nat) (bx : inside x) (ys : List Nat) (nd : ys.Nodup)
    (ad : ∀ y ∈ ys, inside y ∧ near x y = true) : ys.length ≤ 7 := by
  let l := slot (project x) (1-sheet x) ::
    [1,2,4,8,16,32].map (fun z => slot (project x ^^^ z) (sheet x))
  apply List.Nodup.length_le_of_subset nd (l₂:=l)
  intro y hy
  obtain ⟨b,e⟩ := ad y hy
  unfold CertFive.near at e
  split at e
  · rename_i a
    exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨_,List.contains_iff_mem.mp e,by
      rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,a,inv b]⟩))
  · rename_i a
    have eq : 1-sheet x = sheet y := by
      unfold inside at b bx
      unfold sheet at *
      omega
    exact List.mem_cons.mpr (.inl (by rw [beq_iff_eq.mp e,eq,inv b]))

end Q7.FiveReach

end
section
namespace Q7.FiveReach
open  CertFive Wedge
variable {p : Path} {d t : List Nat}
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
theorem Physical.sub (h : Physical d t p) : ports ⊆ d :=
  fun x hx => (h.sh.ports x).mpr (h.dbl x hx)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
theorem lower (h : Physical d t p) (x ns) (ok : six x ns) (a : assign p x) :
    assign p (endpoint (project x) (sheet x)) = true ∨
    ∃ y ∈ ns, assign p y = true := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  rw [proj,side]
  by_cases l : i=0
  · subst i
    left
    rw [show layer p 0 = 0 by simp [layer]]
    exact (atEnd (col_lt _ _) (by decide)).mpr rfl
  by_cases r : i=51
  · subst i
    left
    rw [h.endLayer]
    exact (atEnd (col_lt _ _) (by decide)).mpr rfl
  right
  let u : Fin 52 := ⟨i.val-1,by omega⟩
  let v : Fin 52 := ⟨i.val+1,by omega⟩
  have ui : u.val+1=i.val := by simp [u];omega
  have iv : i.val+1=v.val := rfl
  apply Classical.byContradiction
  intro no
  have miss (j) : idAt p j ∉ ns := fun m => no ⟨_,m,(hit (bounds p j)).mpr ⟨j,rfl⟩⟩
  have ne : idAt p u ≠ idAt p v := fun e => by have := inj h e; omega
  have nd : (idAt p u :: idAt p v :: ns).Nodup := List.nodup_cons.mpr
    ⟨by simp [ne,miss],List.nodup_cons.mpr ⟨miss v,ok.2.1⟩⟩
  have z := cap7 _ ok.1 _ nd (by
    intro y hy
    rcases List.mem_cons.mp hy with rfl|m
    · exact ⟨bounds _ _,(edge h _ _).mpr (.inr ui)⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨bounds _ _,(edge h _ _).mpr (.inl iv)⟩
    exact ok.2.2.2 _ m)
  simp [ok.2.2.1] at z


end Q7.FiveReach

end
section
namespace Q7.FiveReach
open Wedge CertFive
open scoped Classical
noncomputable def start (p : Path) (d : List Nat) (n : Nat) : Bool :=
  if n ≤ 280 then assign p n else decide (n-281 ∈ d)
noncomputable def middle (p : Path) (d t : List Nat) (n : Nat) : Bool :=
  if n ≤ 1578 then Wedge.Glued.counter t (start p d) n else Wedge.Glued.phase p (n-1578)
noncomputable def total (t : List Nat) (p : Path) (d : List Nat) :=
  Wedge.Glued.extend p (middle p d t) 1706
variable {p : Path} {d t : List Nat}
theorem small (n : Nat) (b : n ≤ 1578) :
    total t p d n = Wedge.Glued.counter t (start p d) n := by
  unfold total Wedge.Glued.extend
  rw [if_pos (by omega),middle,if_pos b]
theorem beforeF {x : Nat} (b : x ≤ 280) : total t p d x = assign p x := by
  rw [small _ (by omega),Wedge.Glued.counter,if_pos (by omega),start,if_pos b]
theorem counters : Wedge.Glued.Counts (total t p d) t := by
  constructor
  · intro x hx
    rw [small _ (by unfold Wedge.Glued.hole;omega)]
    exact (Wedge.Glued.counterOK _ _).empty _ hx
  intro x j hx hj jl
  rw [small _ (by unfold Wedge.Glued.threshold;omega)]
  exact (Wedge.Glued.counterOK _ _).value _ _ hx hj jl
theorem basePhysical (x : Nat) (b : Wedge.Glued.inside x) : middle p d t x = Wedge.Glued.assign p x := by
  unfold Wedge.Glued.inside at b
  rw [middle,if_pos (by omega),Wedge.Glued.counter,if_pos (by omega),start,if_pos (by omega)]
  unfold assign Wedge.Glued.assign
  simp only [decide_eq_decide,if_pos b.2] <;> rfl
theorem labels : Wedge.Glued.Labels (total t p d) (Wedge.Glued.ind 1706) p 3 ∧
    Wedge.Glued.Labels (total t p d) (Wedge.Glued.ind 2090) p 5 :=
  (Wedge.Glued.extendLabels (n:=1706) (by decide) (basePhysical (p:=p) (d:=d) (t:=t))).2

end Q7.FiveReach

end
section
namespace Q7.FiveReach
open Wedge CertFive
variable {p : Path} {d t : List Nat} (h : Physical d t p)
set_option maxHeartbeats 3000000 in
def D (x : Nat) := 281+x
set_option maxHeartbeats 3000000 in
theorem delta (x : Nat) (b : x<64) : total t p d (D x) = true ↔ x ∈ d := by
  rw [small _ (by unfold D;omega),Wedge.Glued.counter,if_pos (by unfold D;omega),start,
      if_neg (by unfold D;omega),decide_eq_true_eq]
  simp [D]
include h
set_option maxHeartbeats 3000000 in
theorem portPin (x s : Nat) (a : x ∈ d) (u : s<2) : Valid (total t p d) (pos (slot x s)) := by
  obtain ⟨i,_,_,l,_⟩ := (h.sh.ports x).mp a
  have b : x < 64 := l ▸ col_lt p i
  apply posOk
  rw [beforeF (by unfold slot;omega),cell b u]
  obtain ⟨i,j,_,l,r,dif⟩ := (h.sh.ports x).mp a
  have ne := mt (layer_eq p i j).mp dif
  have := layer_lt p i
  have := layer_lt p j
  by_cases e : layer p i = s
  · exact ⟨i,l,e⟩
  exact ⟨j,r,by omega⟩
set_option maxHeartbeats 3000000 in
theorem dblC (x s : Nat) (ok : x<64 ∧ s<2) :
    Valid (total t p d) (neg (D x) ||| pos (slot x s)) := by
  by_cases a : total t p d (D x)
  · exact right (portPin h x s ((delta _ ok.1).mp a) ok.2)
  exact left (negOk a)
set_option maxHeartbeats 3000000 in
theorem absent (x : Nat) (b : x<64) (no : x ∉ d) :
    Valid (total t p d) (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : total t p d (slot x 0)
  · apply right;apply negOk;intro u
    rw [beforeF (by unfold slot;omega),cell b (by decide)] at a
    rw [beforeF (by unfold slot;omega),cell b (by decide)] at u
    obtain ⟨i,l,v⟩ := a
    obtain ⟨j,r,w⟩ := u
    have dif : (p i).1 ≠ (p j).1 := fun e => by have := (layer_eq _ _ _).mpr e; omega
    apply no
    apply (h.sh.ports x).mpr
    rcases Wedge.close h.ord (l.trans r.symm) with e|e|e
    · exact False.elim (dif (congrArg (fun a => (p a).1) e))
    · exact ⟨i,j,e,l,r,dif⟩
    exact ⟨j,i,e,r,l,Ne.symm dif⟩
  exact left (negOk a)
variable {r : List Nat} (sub : r ⊆ d)
include sub
set_option maxHeartbeats 3000000 in
theorem uniqueC (size : r.length=4) (nd : r.Nodup) (x y : Nat)
    (ok : x<64 ∧ y<64 ∧ x ∉ r ∧ y ∉ r ∧ x≠y) :
    Valid (total t p d) ((neg (slot x 0) ||| neg (slot x 1)) ||| (neg (slot y 0) ||| neg (slot y 1))) := by
  by_cases a : x ∈ d
  · apply right;apply absent h y ok.2.1;intro b
    have nd2 : (x::y::r).Nodup := by simp [ok.2.2.2.2,ok.2.2.1,ok.2.2.2.1,nd]
    have s : x::y::r ⊆ d := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|u
      · exact a
      rcases List.mem_cons.mp u with rfl|v
      · exact b
      exact sub v
    have := List.Nodup.length_le_of_subset nd2 s
    simp [size,h.sh.size] at this
  exact left (absent h x ok.1 a)

end Q7.FiveReach

end
section
namespace Q7.FiveReach
open CertFive Wedge
variable {p : Path} {d t : List Nat} (h : Physical d t p)
set_option maxHeartbeats 3000000 in
def regularClause (x s : Nat) :=
  if mult x = 0 then pos (slot x 0) ||| pos (slot x 1) else neg (slot x s)
include h
set_option maxHeartbeats 3000000 in
theorem reg (x s : Nat) (e : eligible x s) (r : Wedge.Slack.regular ports t x) :
    Valid (total t p d) (regularClause x s) := by
  have b : x<64 := List.mem_range.mp (List.mem_filter.mp e.1).1
  change (if t.contains x then mult x - 1 else if mult x = 0 then 1 else 0) = 0 at r
  unfold regularClause
  split
  · rename_i z
    have hx : x ∈ t := by
      apply Classical.byContradiction; intro m
      simp [m,z] at r
    rcases (h.present_iff b).mpr hx with a|a
    · apply left; apply posOk; rw [beforeF (by unfold slot;omega)]; exact a
    apply right; apply posOk; rw [beforeF (by unfold slot;omega)]; exact a
  · rename_i z
    have m : x ∉ t := by
      intro hx
      have := e.2.2
      simp [hx] at r; omega
    have u := e.2.1
    apply negOk
    rw [beforeF (by unfold slot;omega)]
    intro a
    apply m; apply (h.present_iff b).mp
    rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
    · exact Or.inl a
    exact Or.inr a
set_option maxHeartbeats 3000000 in
theorem jointC (x s y a : Nat) (ok : eligible x s ∧ eligible y a ∧ x ≠ y) :
    Valid (total t p d) (regularClause x s ||| regularClause y a) := by
  rcases Wedge.Slack.pairCut h.sh (Or.inl rfl) h.sub x y ok.1.1 ok.2.1.1 ok.2.2 with r|r
  · exact left (reg h _ _ ok.1 r)
  exact right (reg h _ _ ok.2.1 r)
set_option maxHeartbeats 3000000 in
theorem endpointC (x s y a : Nat) (ok : eligible x s ∧ y<64 ∧ a<2 ∧ odd6 y) :
    Valid (total t p d) (regularClause x s ||| neg (endpoint y a)) := by
  obtain ⟨e,b,u,o⟩ := ok
  by_cases m : total t p d (endpoint y a)
  · rw [beforeF (by unfold endpoint;omega),atEnd b u] at m
    apply left; apply reg h _ _ e
    apply Wedge.Slack.endCut h.sh h.sub _ e.1
    have q := (Wedge.oddBudget h.sh (by decide)).1
    unfold endCol at m
    split at m
    · rw [m];exact o
    rw [q,m];exact o
  exact right (negOk m)
set_option maxHeartbeats 3000000 in
theorem missingC (x : Nat) (b : x<64) :
    Valid (total t p d) ((pos (slot x 0) ||| pos (slot x 1)) ||| pos (Wedge.Glued.hole x)) := by
  by_cases hx : x ∈ t
  · apply left
    rcases (h.present_iff b).mpr hx with a|a
    · apply left; apply posOk; rw [beforeF (by unfold slot;omega)]; exact a
    apply right; apply posOk; rw [beforeF (by unfold slot;omega)]; exact a
  exact right (posOk ((counters.empty _ b).mpr hx))

end Q7.FiveReach

end
section
namespace Q7.FiveReach
open CertFive Wedge
variable {p : Path} {d t : List Nat} (h : Physical d t p)

variable (ext : Path → List Nat → Nat → Bool) (before : ∀ {d : List Nat} {x : Nat}, x ≤ 280 → ext p d x = assign p x)
include before
include h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem up (x ns) (ok : triple x ns) :
    Valid (ext p d) (neg x ||| lits neg ns) := by
  by_cases a : ext p d x
  · apply right
    apply Classical.byContradiction
    intro no
    rw [before (by have := ok.1; unfold inside at *;omega)] at a
    apply upper h x ns ok a
    intro y hy
    have b := (ok.2.2.2 y hy).1
    rw [←before (d:=d) (by unfold inside at b; omega)]
    exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hy (negOk ne)))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem low (x ns) (ok : six x ns) :
    Valid (ext p d) (neg x ||| lits pos ns |||
      pos (endpoint (project x) (sheet x))) := by
  have b := ok.1
  unfold inside at b
  by_cases a : ext p d x
  · rw [before (by omega)] at a
    rcases lower h x ns ok a with z|⟨y,hy,r⟩
    · apply right
      apply posOk
      rw [before (by unfold endpoint project sheet; omega)]
      exact z
    · apply left; apply right
      apply anyOk (g:=pos) hy
      apply posOk
      have byy := (ok.2.2.2 y hy).1
      rw [before (by unfold inside at byy;omega)]
      exact r
  exact left (left (negOk a))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem cycle (xs) (ok : cycleOK xs) : Valid (ext p d) (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply h.forest xs ok
  intro x hx
  have b := ok.2.2 x hx
  rw [←before (d:=d) (by omega)]
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem pinC (x s : Nat) (ok : x ∈ ports ∧ s < 2) :
    Valid (ext p d) (pos (slot x s)) := by
  have b : x<64 := by have := ok.1; simp [ports] at this;omega
  apply posOk
  rw [before (by unfold slot;omega)]
  exact (cell b ok.2).mpr (h.both x s ok.1 ok.2)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem bitC (x s i : Nat) (ok : x < 64 ∧ s < 2 ∧ i < 6) :
    Valid (ext p d) (neg (endpoint x s) ||| pos (digit x s i)) := by
  by_cases a : ext p d (endpoint x s)
  · apply right; apply posOk
    rw [before (by unfold endpoint;omega)] at a
    rw [before (by unfold digit;cases x.testBit i <;> simp <;> omega)]
    exact bits ok.1 ok.2.1 ok.2.2 a
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem conC (k : Nat) (ok : k < 12) :
    Valid (ext p d) (neg (257+2*k) ||| neg (258+2*k)) := by
  by_cases a : ext p d (257+2*k)
  · apply right; apply negOk
    rw [before (by omega)] at a
    rw [before (by omega)]
    exact h.conflict k ok a
  exact left (negOk a)



end Q7.FiveReach

end
section
namespace Wedge.Glued
open Wedge
open Q7.FiveReach (middle basePhysical)
variable {p : Path}
theorem phaseTotal (g : Good p) (t0 d : List Nat) (x y z : Nat)
    (t : turn x y z) (sign : Bool) :
    Valid (Q7.FiveReach.total t0 p d)
      (lits neg [x,y,z] ||| lits (if sign then pos else neg) [1578+x,1578+z]) := by
  let f := Q7.FiveReach.total t0 p d
  have same (v : Nat) (bv : inside v) : f v = assign p v := by
    unfold f Q7.FiveReach.total extend
    rw [if_pos (by unfold inside at bv;omega)]
    exact basePhysical _ bv
  have ext (v : Nat) (bv : inside v) : f (1578+v) = phase p v := by
    unfold inside at bv
    unfold f Q7.FiveReach.total extend
    rw [if_pos (by omega),middle,if_neg (by omega),Nat.add_sub_cancel_left]
  by_cases a : assign p x
  · by_cases b : assign p y
    · by_cases c : assign p z
      · apply right
        have ne := opposite g t a b c
        rw [←ext x t.1,←ext z t.2.2.1] at ne
        cases sign <;> simp only [Bool.false_eq_true,↓reduceIte]
        · by_cases h : f (1578+x)
          · exact anyOk (x:=1578+z) (by simp) (negOk (fun hz => ne (h.trans hz.symm)))
          · exact anyOk (x:=1578+x) (by simp) (negOk h)
        · by_cases h : f (1578+x)
          · exact anyOk (x:=1578+x) (by simp) (posOk h)
          · exact anyOk (x:=1578+z) (by simp) (posOk (by apply Classical.byContradiction; intro hz; exact ne ((Bool.eq_false_iff.mpr h).trans (Bool.eq_false_iff.mpr hz).symm)))
      · apply left; exact anyOk (x:=z) (by simp) (negOk (by change f z ≠ true; rw [same z t.2.2.1]; exact c))
    · apply left; exact anyOk (x:=y) (by simp) (negOk (by change f y ≠ true; rw [same y t.2.1]; exact b))
  · apply left; exact anyOk (x:=x) (by simp) (negOk (by change f x ≠ true; rw [same x t.1]; exact a))

end Wedge.Glued

end
section
namespace Wedge.Fifth
open Wedge CertFive Q7.FiveReach
def Fits (r xs d : List Nat) := ∃ x ∈ xs, x ∈ d ∧ d ⊆ r ++ [x]
variable {r xs d t : List Nat} {p : Path}
theorem pick (fit : Fits r xs d) (ok : ∀ x ∈ xs, x<64) :
    CertFive.Valid (Q7.FiveReach.total t p d) (lits (fun x => pos (D x)) xs) := by
  obtain ⟨x,a,b,_⟩ := fit
  exact anyOk (g:=fun x => pos (D x)) a (posOk ((delta _ (ok _ a)).mpr b))
theorem gone (h : Physical d t p) (fit : Fits r xs d) (y : Nat)
    (ok : y<64 ∧ y ∉ r ∧ y ∉ xs) :
    CertFive.Valid (Q7.FiveReach.total t p d) (neg (slot y 0) ||| neg (slot y 1)) := by
  apply absent h _ ok.1
  obtain ⟨x,a,_,b⟩ := fit
  intro m
  have z := (List.mem_append.mp (b m)).resolve_left ok.2.1
  exact ok.2.2 ((List.mem_singleton.mp z).symm ▸ a)

end Wedge.Fifth

end
namespace Replay
def Sat (f : Nat → Bool) (m : Nat) := ∃ i, m.testBit i = true ∧ f (i/2) = (i%2 == 0)
def merge (x y k : Nat) := (x ^^^ 2^(2*k)) ||| (y ^^^ 2^(2*k+1))
theorem correct {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) : Sat f (merge x y k) := by
  obtain ⟨i,h,e⟩ := a
  obtain ⟨j,g,d⟩ := b
  by_cases u : 2*k=i
  · by_cases v : 2*k+1=j
    · subst i j
      rw [show 2*k/2=k by omega,show 2*k%2=0 by omega] at e
      rw [show (2*k+1)/2=k by omega,show (2*k+1)%2=1 by omega] at d
      simp_all
    · exact ⟨j,by simp [merge,Nat.testBit_or,Nat.testBit_xor,v,g],d⟩
  · exact ⟨i,by simp [merge,Nat.testBit_or,Nat.testBit_xor,u,h],e⟩
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^7130-1)/3)).log2 / 2
def combine (x y : Nat) := merge x y (pivot x y)
theorem sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) : Sat f (combine x y) :=
  correct a b _
theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i,a,_⟩ := h
  simp at a
end Replay
namespace Replay
inductive Store where
 | tip : Nat → Store
 | fork : Store → Store → Store
def get : Store → Nat → Nat
 | .tip v, _ => v
 | .fork a b, i => if i%2 = 0 then get a (i/2) else get b (i/2)
def put : Nat → Store → Nat → Nat → Store
 | 0,_,_,x => .tip x
 | n+1,.tip v,i,x => if i%2 = 0 then .fork (put n (.tip v) (i/2) x) (.tip v) else .fork (.tip v) (put n (.tip v) (i/2) x)
 | n+1,.fork a b,i,x => if i%2 = 0 then .fork (put n a (i/2) x) b else .fork a (put n b (i/2) x)
def Good (f : Nat → Bool) (s : Store) := ∀ i, Sat f (get s i)
theorem insert {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i : Nat) {x : Nat} (a : Sat f x) :
    Good f (put n s i x) := by
  induction n generalizing s i with
  | zero => intro; exact a
  | succ n ih =>
    cases s with
    | tip v =>
      have t := ih h (i/2)
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact t (k/2) | exact h 0
    | fork l r =>
      have L : Good f l := by
        intro j
        simpa [get] using h (2*j)
      have R : Good f r := by
        intro j
        have e := h (2*j+1)
        simpa [get,show (2*j+1)%2=1 by omega, show (2*j+1)/2=j by omega] using e
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact ih L (i/2) (k/2) | exact ih R (i/2) (k/2) | exact L (k/2) | exact R (k/2)
def run : Nat → Store → Nat → Nat → Store
 | 0,s,_,_ => s
 | n+1,s,i,code => run n (put 15 s i (combine (get s (code%32768)) (get s ((code/32768)%32768)))) (i+1) (code/1073741824)
theorem safe {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i code : Nat) :
    Good f (run n s i code) := by
  induction n generalizing s i code with
  | zero => exact h
  | succ n ih => exact ih (insert 15 h i (sound (h _) (h _))) _ _
end Replay
namespace Replay
def Claims (f : Nat → Bool) : Store → Prop
 | .tip n => Sat f n
 | .fork a b => Claims f a ∧ Claims f b
theorem init {s : Store} {f : Nat → Bool} (h : Claims f s) : Good f s := by
  induction s with
  | tip m => exact fun _ => h
  | fork a b left right =>
    rw [Claims] at h
    intro i
    rw [get]
    split
    · exact left h.1 _
    · exact right h.2 _
theorem finish {s : Store} {f : Nat → Bool} (h : Good f s) {i : Nat} (e : get s i = 0) : False := by
  have v := h i
  rw [e] at v
  exact refute v
end Replay
namespace Replay
def readBits : Nat → Nat → Nat
 | 0,_ => 0
 | n+1,v => if v=0 then 0 else (2^(v%8192)) ||| readBits n (v/8192)
def val (a : Nat) := readBits 7128 (a/32768)
def fits (s : Store) (a : List Nat) := a.all fun n => get s (n%32768) == val n
def carry (s : Store) : List Nat → Store
 | [] => s
 | n::a => put 15 (carry s a) (n%32768) (val n)
theorem splice {f : Nat → Bool} {s : Store} (h : Good f s) {idx code n : Nat} {a : List Nat}
    (ok : fits (run n s idx code) a = true) : Good f (carry s a) := by
  have r := safe n h idx code
  unfold fits at ok
  induction a with
  | nil => exact h
  | cons b t ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨p,q⟩ := ok
    apply insert 15 (ih q)
    rw [←eq_of_beq p]
    exact r _
end Replay
namespace Replay.Compact
def word (i c : Nat) : Nat :=
  if c%4 = 0 then i-1 + 32768*((c/4)%32768)
  else if c%4 = 1 then (c/4)%32768 + 32768*(i-1)
  else (c/4)%1073741824
def tailCode (c : Nat) := if c%4 < 2 then c/131072 else c/4294967296
def unpack : Nat → Nat → Nat → Nat
 | 0,_,_ => 0
 | n+1,i,c => word i c + 1073741824 * unpack n (i+1) (tailCode c)
theorem sound {s : Store} {f : Nat → Bool} (h : Good f s) (n i c : Nat) :
    Good f (run n s i (unpack n i c)) := safe n h i _
def pack (i a b t : Nat) : Nat :=
  if a=i-1 then 4*b+131072*t else if b=i-1 then 1+4*a+131072*t
  else 2+4*(a+32768*b)+4294967296*t
theorem round (i a b t : Nat) (ha : a < 32768) (hb : b < 32768) :
    word i (pack i a b t) = a+32768*b ∧ tailCode (pack i a b t) = t := by
  unfold pack
  split
  · unfold word tailCode
    constructor <;> (repeat' split) <;> omega
  · split <;> unfold word tailCode <;> constructor <;> (repeat' split) <;> omega
end Replay.Compact
namespace Q7.FiveReach.Reuse27
open CertFive Wedge Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 11545476112387) (leaf 37933755179011))) (.fork (.fork (leaf 37935634227203) (leaf 643768717489364360317315907589)) (.fork (leaf 4243717) (.fork (leaf 4276485) (leaf 4342021)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 18, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4374789) (leaf 8246941245443)) (.fork (leaf 21441080778755) (leaf 21441483431939))) (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39035280089091) (.fork (leaf 648721082183211673325238550535) (leaf 4210951))))) (.fork (.fork (.fork (leaf 4276487) (leaf 4342023)) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743)))) (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (leaf 40133852274697))) (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 653673446876986924340606976004) (.fork (leaf 18143619719177) (leaf 57729259741193))))) (.fork (.fork (.fork (leaf 4227337) (leaf 14844279480323)) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 42334217707533) (.fork (leaf 42334217674757) (leaf 42334217805837)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 36, 68] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (leaf 43432789811215))) (.fork (.fork (leaf 43433863553039) (leaf 43433863536647)) (.fork (leaf 43433863667727) (.fork (leaf 44535522664463) (leaf 61028197326863))))) (.fork (.fork (.fork (leaf 18143082831881) (leaf 79716807745551)) (.fork (leaf 44532435656713) (.fork (leaf 79716807745545) (leaf 79720028971017)))) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 40, 72] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888)) (.fork (leaf 4227345) (leaf 4260113))) (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4374801) (leaf 29139004497941))))) (.fork (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (leaf 46732801187861))) (.fork (.fork (leaf 46732801122309) (leaf 683387635040142859982382211090)) (.fork (leaf 683387635040034771392100712452) (.fork (leaf 64327134912533) (leaf 4243733)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 26, 42, 74] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4325653) (leaf 4342037)) (.fork (leaf 47830836387863) (leaf 47830433718279))) (.fork (.fork (leaf 47832446984199) (leaf 18143619751945)) (.fork (leaf 84114854322197) (.fork (leaf 48932092846101) (leaf 84114854322185))))) (.fork (.fork (.fork (leaf 84116465000473) (leaf 35737953378329)) (.fork (leaf 85216110813211) (.fork (leaf 85216110829595) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 4210971) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4374811)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 28, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 28, 76] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18143888236565) (leaf 51129505521691)) (.fork (leaf 703197093815532109814848192524) (leaf 4243741))) (.fork (.fork (leaf 4325661) (leaf 18144022454287)) (.fork (leaf 34636831121435) (.fork (leaf 52228882915351) (leaf 52231030431771))))) (.fork (.fork (.fork (leaf 708149458509379421723259224078) (leaf 4325663)) (.fork (leaf 35736342749209) (.fork (leaf 35736342749201) (leaf 35736342732825)))) (.fork (.fork (leaf 35736342732817) (leaf 35736342700049)) (.fork (leaf 53330676293657) (.fork (leaf 713101823203087120943374598160) (leaf 4325665)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342049) (leaf 54428308889603)) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (.fork (leaf 54429248413699) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29140078338053))))) (.fork (.fork (.fork (leaf 55528894341157) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 30239321546759) (leaf 56627600613383)))) (.fork (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 22542605918217)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 4] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 57727112241189) (leaf 57728185999399)) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256))) (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (.fork (leaf 732911280207620468745741565960) (leaf 4227369))))) (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4358441) (leaf 32438747504683))) (.fork (.fork (leaf 58827831877675) (leaf 737863646672391243276268879882)) (.fork (leaf 4210987) (.fork (leaf 4243755) (leaf 4292907)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 52] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 29, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4309291) (leaf 4358443)) (.fork (leaf 95111044505643) (leaf 95110776053797))) (.fork (.fork (leaf 95111849812011) (leaf 95110776053773)) (.fork (leaf 95115071037483) (.fork (leaf 95111044505637) (leaf 95111044505613))))) (.fork (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95115071037477) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)))) (.fork (.fork (leaf 4227373) (leaf 4243757)) (.fork (leaf 4292909) (.fork (leaf 4309293) (leaf 4358445)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34637770743847) (leaf 25841409253391)) (.fork (leaf 61026049810471) (leaf 96214716899371))) (.fork (.fork (leaf 34637770711055) (leaf 61027123585063)) (.fork (leaf 747768376060085867642511212558) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))))) (.fork (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (leaf 4210991))) (.fork (.fork (leaf 4292911) (leaf 4358447)) (.fork (leaf 26941189365801) (.fork (leaf 35737416622125) (leaf 26941189365777)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 35737416605713) (leaf 63225610018867))) (.fork (.fork (leaf 757673105447744466510940487698) (leaf 4210995)) (.fork (leaf 31339638579221) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591779518863261732))))) (.fork (.fork (.fork (leaf 762625468075538427215415115796) (leaf 762606125262424593148619816980)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4358453)))) (.fork (.fork (leaf 35737953558581) (leaf 31339772813353)) (.fork (leaf 35737953558569) (.fork (leaf 31339772715033) (leaf 35737953542185)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 10] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737953542169) (leaf 31339638497305)) (.fork (leaf 35737953443865) (leaf 34638576115739))) (.fork (.fork (leaf 34638576050203) (leaf 67624193450011)) (.fork (leaf 32439015923739) (.fork (leaf 67623924949019) (leaf 67623924883483))))) (.fork (.fork (.fork (leaf 33539064504365) (leaf 35738221977645)) (.fork (leaf 68723839311917) (leaf 33538661785629))) (.fork (.fork (leaf 68723570810925) (leaf 68723570745373)) (.fork (leaf 35738356244535) (.fork (leaf 35738356244527) (leaf 35738356211759)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 21, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 21, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (leaf 787387293610796814962434359326))) (.fork (.fork (leaf 4211007) (leaf 35738356260897)) (.fork (leaf 35738356228129) (.fork (leaf 70922862583865) (leaf 70922862583841))))) (.fork (.fork (.fork (leaf 70922862534689) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129070137081888) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)))) (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (.fork (leaf 54431396159491) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 46734143692805))))) (.fork (.fork (.fork (leaf 55531042086981) (leaf 46734412128261)) (.fork (leaf 55530505150469) (.fork (leaf 802244386511814691661852196868) (leaf 44535388905541)))) (.fork (.fork (leaf 48933972287557) (leaf 51132995575877)) (.fork (leaf 4227397) (.fork (leaf 4391237) (leaf 47834058006599)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 47833655336967) (leaf 56629748359175))) (.fork (.fork (leaf 44535523123271) (leaf 48934106505287)) (.fork (leaf 57729259987013) (.fork (leaf 40136939708425) (leaf 812149115899509319876720754696))))) (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)) (.fork (leaf 812149115899473287231209766920) (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)))) (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4391241) (leaf 50033081294923)) (.fork (leaf 58829174317131) (leaf 58829979623499))) (.fork (.fork (leaf 44535523156043) (leaf 42336231399437)) (.fork (leaf 822053845287203943693542785036) (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188))))) (.fork (.fork (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116)) (.fork (leaf 822053845287203943693542834244) (leaf 4227405))) (.fork (.fork (leaf 4243789) (leaf 4292941)) (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 4391245)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 45, 53] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 6] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 43435743043599) (leaf 827006209981051255051862458382)) (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726)) (.fork (leaf 827006209981051255601953849414) (.fork (leaf 4211023) (leaf 4292943))))) (.fork (.fork (.fork (leaf 44535523156041) (leaf 44535523155985)) (.fork (leaf 44535523123217) (.fork (leaf 44535388905489) (leaf 50033618231379)))) (.fork (.fork (leaf 836910939368709853920291733522) (leaf 836910939368709852820780105746)) (.fork (leaf 4211027) (.fork (leaf 4391251) (leaf 117103961743381)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 10, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557165278745624596)) (.fork (leaf 841863304062557166928214507588) (leaf 4342101))) (.fork (.fork (leaf 52232775720983) (leaf 846815668756404478836625424406)) (.fork (leaf 846815667870933741150711365654) (.fork (leaf 4211031) (leaf 48934106603593))))) (.fork (.fork (.fork (leaf 48934106603545) (leaf 48934106505241)) (.fork (leaf 48933972287513) (leaf 851768033450251791294591041560))) (.fork (.fork (leaf 4276569) (leaf 4342105)) (.fork (leaf 51133398212635) (.fork (leaf 67626206978075) (leaf 52232909840411)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 11] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 51133398294605) (leaf 68725718605909)) (.fork (leaf 68725718605901) (leaf 68725718556749))) (.fork (.fork (leaf 51132995575837) (leaf 68725718491165)) (.fork (leaf 52232909938767) (.fork (leaf 52232641437727) (leaf 866625127531766708720460546078))))) (.fork (.fork (.fork (leaf 4211039) (leaf 4366867)) (.fork (leaf 124801751228515) (.fork (leaf 124802288099427) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 4211043) (leaf 4276579)) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 59930430972003)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 63, 15, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 57731139264549) (leaf 881482221023039860632889884708))) (.fork (.fork (leaf 4358501) (leaf 57731273482311)) (.fork (leaf 57731273482279) (.fork (leaf 56631493189671) (leaf 57731273269289))))) (.fork (.fork (.fork (leaf 57731139051561) (leaf 891386950410734484999266664488)) (.fork (leaf 891386950410734484999266664520) (leaf 4276585))) (.fork (.fork (leaf 4309353) (leaf 4358505)) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 58830516477995)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 18] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 20, 116] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 37, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68726792478765) (leaf 59930564993069)) (.fork (leaf 68726792429613) (leaf 59930162339885))) (.fork (.fork (leaf 68726792233005) (leaf 61029808201775)) (.fork (leaf 906244044492249402425136169006) (.fork (leaf 4211055) (leaf 4334095))))) (.fork (.fork (.fork (leaf 65428660183123) (leaf 67627683438675)) (.fork (leaf 67627683438643) (.fork (leaf 68727329415221) (leaf 68727329169461)))) (.fork (.fork (leaf 4301323) (leaf 68727732068443)) (.fork (leaf 68727732068411) (.fork (leaf 137997098901619) (leaf 68727732002907)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 23, 119] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68727732002875) (leaf 137997098901611)) (.fork (leaf 137997098901595) (leaf 137997098901563))) (.fork (.fork (leaf 70926889607261) (leaf 940910596906454227163330347068)) (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 4235779))))) (.fork (.fork (.fork (leaf 70927023841345) (leaf 74225961426947)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4538755)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571523) (leaf 77524764762243)) (.fork (leaf 108311090339971) (leaf 108311895646339))) (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4424069)) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4505989))))) (.fork (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 83022725570691) (leaf 91818818592899)))) (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 84122371432583)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 92919001325703) (leaf 110511187370119))) (.fork (.fork (leaf 110512261111943) (leaf 84122371432581)) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 92919001325701))))) (.fork (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 92919001391241) (leaf 110511187435657))) (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 970605443289473469417939566600) (.fork (leaf 4456841) (leaf 85221614641283)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 85221748859011) (leaf 95117487743109)) (.fork (leaf 95118293082253) (leaf 980510172086854270676569718796))) (.fork (.fork (leaf 4424077) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113811198713999))))) (.fork (.fork (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615)))) (.fork (.fork (leaf 4538767) (leaf 4571535)) (.fork (leaf 79724190703633) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 990414902064898750246649168008) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))))) (.fork (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 117110136283269)) (.fork (leaf 1000319631452557347465475424276) (leaf 101716973527189))) (.fork (.fork (leaf 119311307055253) (leaf 134704470073493)) (.fork (leaf 4473237) (.fork (leaf 100615985504407) (leaf 118208171548823))))) (.fork (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 101717107744919) (leaf 119311441272983)))) (.fork (.fork (leaf 84122774184073) (leaf 84122774183961)) (.fork (leaf 1010224360840251973481186525208) (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 106, 108] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504)) (.fork (leaf 1010214688548219814063071363096) (leaf 1010224360840251973481320841352))) (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))))) (.fork (.fork (.fork (leaf 4571545) (leaf 87421711769627)) (.fork (leaf 86322065793051) (leaf 120407060602907))) (.fork (.fork (leaf 120407194820635) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (.fork (leaf 4489627) (leaf 4538779)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 108] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571547) (leaf 121506572230805)) (.fork (leaf 1020129090227928585098253926428) (leaf 87421577519247))) (.fork (.fork (leaf 122606218076311) (leaf 105014032031887)) (.fork (leaf 122606218076303) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517413499013)))) (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 100617059360903)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 127005875364007) (leaf 1044890912811712427400822308902)) (.fork (leaf 101717107876007) (leaf 105015642808487))) (.fork (.fork (leaf 4555175) (leaf 1049843277800734667185862017064)) (.fork (leaf 1049843277800734667185996234792) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072))))) (.fork (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 136904835539113) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (.fork (leaf 4571561) (leaf 102816082665643)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 129204361732267) (leaf 97318390292525)) (.fork (leaf 95119232770093) (leaf 103915460059181))) (.fork (.fork (leaf 130303739125805) (leaf 97318390243373)) (.fork (leaf 103915728511021) (.fork (leaf 97318390046765) (leaf 130304007577645))))) (.fork (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (.fork (leaf 103915459813421) (leaf 130304812884013)))) (.fork (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)) (.fork (leaf 131403384938639) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326))) (.fork (.fork (leaf 4407727) (leaf 4506031)) (.fork (leaf 4571567) (.fork (leaf 97318524526761) (leaf 97318524526737))))) (.fork (.fork (.fork (leaf 132503030849709) (leaf 97318390276241)) (.fork (leaf 132503030833321) (leaf 132503030833297))) (.fork (.fork (leaf 133602945179827) (leaf 133602945163315)) (.fork (leaf 101717107974323) (.fork (leaf 134702322573477) (leaf 134702322573461)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [91, 121, 25] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 122] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 134702859460757) (leaf 134702322327605)) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))) (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100))))) (.fork (.fork (.fork (leaf 136905640845493) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4522421)))) (.fork (.fork (leaf 4555189) (leaf 4571573)) (.fork (leaf 135801968418967) (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 123] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)) (.fork (leaf 1084509830362490931464203714614) (leaf 136905775063223))) (.fork (.fork (leaf 4407735) (leaf 4571575)) (.fork (leaf 101717107974297) (.fork (leaf 136901614297269) (leaf 101717107875993))))) (.fork (.fork (.fork (leaf 136901614297257) (leaf 136901614297241)) (.fork (leaf 101716973658265) (leaf 136901614280873))) (.fork (.fork (leaf 136901614280857) (leaf 136901614182553)) (.fork (leaf 103916399665325) (.fork (leaf 103915996946589) (leaf 139100905971885)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 76, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [84, 76, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140200551866543) (leaf 140200551833775)) (.fork (leaf 4596271) (leaf 124807791796355))) (.fork (.fork (leaf 124807926014083) (leaf 124808731320451)) (.fork (leaf 117111478853765) (.fork (leaf 1119166712108040132263515553860) (leaf 1119166711812874212685653246020))))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 4473285)) (.fork (leaf 4506053) (.fork (leaf 4587973) (leaf 1124119076801887445271303995462)))) (.fork (.fork (leaf 1124119076506712518494186946630) (leaf 4407751)) (.fork (leaf 4456903) (.fork (leaf 4587975) (leaf 110514274869385)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096))) (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4587977) (leaf 132505178595529))))) (.fork (.fork (.fork (leaf 114912858284177) (leaf 132506252353743)) (.fork (leaf 123709085573265) (leaf 132506252353737))) (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (.fork (leaf 1148880899717676649354309533776) (leaf 141303419248849)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 120, 72, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [104, 112, 120, 128] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489681) (leaf 1153833264669805403740172337234)) (.fork (leaf 1153833264669796396540917596242) (leaf 4407763))) (.fork (.fork (leaf 4522451) (leaf 4587987)) (.fork (leaf 134705007206611) (.fork (leaf 134705007206597) (leaf 121510330671253))))) (.fork (.fork (.fork (leaf 121510330671189) (leaf 134705007206549)) (.fork (leaf 134705007206485) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629216065251710269030484)))) (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 123709890961621)) (.fork (leaf 136905641107669) (.fork (leaf 4440533) (leaf 4473301)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 122] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 122, 74] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 122, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 135804653068375) (leaf 1163737994057491022556762914902)) (.fork (leaf 1163737993836125587323841855574) (leaf 1163737994057491022557568221270))) (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 123710025179351)) (.fork (leaf 4407767) (.fork (leaf 123709622509781) (leaf 136903762043093))))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 123709622509769)) (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 136903762043033)))) (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 123709622493337) (.fork (leaf 136903762026697) (leaf 119311307448473)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136903762026649) (leaf 136904298930377)) (.fork (leaf 123709622395033) (leaf 136904298930329))) (.fork (.fork (leaf 136903761928345) (leaf 122610379350171)) (.fork (leaf 121510733439131) (.fork (leaf 122610245066907) (leaf 123709890978005))))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 1178595087880760525202285363292)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693)))) (.fork (.fork (leaf 4522461) (leaf 4538845)) (.fork (leaf 4587997) (.fork (leaf 140202833862875) (leaf 140202833862871)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 105, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 105, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123710025162911) (leaf 140202833862863)) (.fork (leaf 140202833862815) (leaf 141304358772959))) (.fork (.fork (leaf 123710025212113) (leaf 1188499817268446144018875940960)) (.fork (leaf 1188499817268455151218130681952) (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416))))) (.fork (.fork (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)) (.fork (leaf 4424161) (leaf 4456929))) (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4563499) (leaf 4588001)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [111, 112, 127, 128] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 129208120270947) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (leaf 4440547))) (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4588003) (leaf 134705544192197))))) (.fork (.fork (.fork (leaf 135805726941411) (leaf 131407143526567)) (.fork (leaf 135805190037671) (.fork (leaf 136905372803303) (leaf 132506789404873)))) (.fork (.fork (leaf 132506789404841) (leaf 136904835915977)) (.fork (leaf 136904835915945) (.fork (leaf 136905372803301) (leaf 132506789388489)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 136904835899561) (leaf 136905372803273))) (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (.fork (leaf 141303956250857) (leaf 138004750229731))))) (.fork (.fork (.fork (leaf 132507057873069) (leaf 132507057823917)) (.fork (leaf 139104396091565) (leaf 140203907735787))) (.fork (.fork (leaf 132507192090799) (leaf 140203907735783)) (.fork (leaf 132507192058031) (.fork (leaf 140203907735759) (leaf 140203907735727)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140203773485231) (leaf 141304358904047)) (.fork (leaf 132507192107241) (leaf 141303419363565))) (.fork (.fork (leaf 132507192074449) (leaf 132507057856721)) (.fork (leaf 132506789224625) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064))))) (.fork (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)))) (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4530727) (leaf 4555249)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 87] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 104] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [116, 104, 88] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4588017) (leaf 135806129692899)) (.fork (leaf 138005152948451) (leaf 134706483716307))) (.fork (.fork (leaf 138005287166179) (leaf 135805995344083)) (.fork (leaf 138005018599603) (.fork (leaf 133605898215603) (leaf 136905641320661))))) (.fork (.fork (.fork (leaf 136905641320629) (leaf 139104664576181)) (.fork (leaf 139104933028021) (leaf 136905641205973))) (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 140204444672243) (.fork (leaf 136905775538391) (leaf 136905775538359)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 105] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 105] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [113, 105, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (leaf 136905775440055))) (.fork (.fork (leaf 136905775308983) (leaf 140204310421687)) (.fork (leaf 140204310192311) (.fork (leaf 141304358969591) (leaf 136905775554793))))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)) (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)))) (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4497955)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [123, 124, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4588025) (leaf 140204578857179))) (.fork (.fork (leaf 140204578857147) (leaf 140204578857083)) (.fork (leaf 140204578791643) (.fork (leaf 140204578791611) (leaf 140204578791547))))) (.fork (.fork (.fork (leaf 140204578660475) (leaf 140204578398331)) (.fork (leaf 4465183) (.fork (leaf 140204578824415) (leaf 140204578824383)))) (.fork (.fork (leaf 140204310388959) (leaf 1262776220732490710621275799678)) (.fork (leaf 4407807) (.fork (leaf 4432411) (leaf 4489727)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 109] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 111] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4522495) (leaf 141304358969585)) (.fork (leaf 141304358969569) (leaf 141304358904033))) (.fork (.fork (leaf 141303956250849) (leaf 1089541)) (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1155085))))) (.fork (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1237015) (.fork (leaf 1286173) (leaf 1302559)))) (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1384489) (.fork (leaf 1400875) (leaf 1450033)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 2 (by decide)),⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 10 (by decide)),⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 14 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 19 (by decide)),⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1515577) (leaf 1531963)) (.fork (leaf 1564735) (leaf 1613893))) (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1679437) (.fork (leaf 1695823) (leaf 1712209))))) (.fork (.fork (.fork (leaf 1728595) (leaf 1777753)) (.fork (leaf 1810525) (leaf 1826911))) (.fork (.fork (leaf 1843297) (leaf 1876069)) (.fork (leaf 1908841) (.fork (leaf 1941613) (leaf 1957999)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 28 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 37 (by decide)),⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 47 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 51 (by decide)),⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1990771) (leaf 2007157)) (.fork (leaf 2023543) (leaf 2072701))) (.fork (.fork (leaf 2089087) (leaf 2105473)) (.fork (leaf 84122370514961) (.fork (leaf 96216998600721) (leaf 98416021889041))))) (.fork (.fork (.fork (leaf 99515533533201) (leaf 137998441078801)) (.fork (leaf 96217535471641) (.fork (leaf 99516070404121) (leaf 100615582048281)))) (.fork (.fork (leaf 117108256710681) (leaf 118207768354841)) (.fork (leaf 137998977949721) (.fork (leaf 138000454344751) (leaf 9663807499)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 56 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 62 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 11 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 22 (by decide)),(uniqueC h sub rfl (by decide) 7 24 (by decide))⟩⟩⟩⟩,⟨⟨⟨(uniqueC h sub rfl (by decide) 7 25 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 11 22 (by decide)),⟨(uniqueC h sub rfl (by decide) 11 25 (by decide)),(uniqueC h sub rfl (by decide) 11 26 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 11 41 (by decide)),(uniqueC h sub rfl (by decide) 11 42 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 11 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 22 60 (by decide)),(jointC h 4 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 9664815120) (leaf 11274616843)) (.fork (leaf 11275427880) (leaf 12080021515))) (.fork (.fork (leaf 12080734260) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 14228217940) (leaf 16107044875))))) (.fork (.fork (.fork (leaf 16107266160) (leaf 9866182672)) (.fork (leaf 9663963152) (leaf 10939924496))) (.fork (.fork (leaf 92368640737296) (leaf 98965710602256)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856)))))) :=
  ⟨⟨⟨⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 19 0 (by decide))⟩,⟨(jointC h 4 1 19 0 (by decide)),(jointC h 4 0 25 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 25 0 (by decide)),(jointC h 4 0 35 0 (by decide))⟩,⟨(jointC h 4 1 35 0 (by decide)),⟨(jointC h 4 1 41 0 (by decide)),(jointC h 4 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 1 55 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩,⟨(jointC h 7 0 16 0 (by decide)),(jointC h 7 0 16 1 (by decide))⟩⟩,⟨⟨(jointC h 7 0 19 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩,⟨(jointC h 7 0 32 0 (by decide)),⟨(jointC h 7 0 32 1 (by decide)),(jointC h 7 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 116557896908816) (leaf 117657408552976)) (.fork (leaf 131951059927056) (leaf 11275493416))) (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 13422977096) (.fork (leaf 16107331696) (leaf 11274616867))))) (.fork (.fork (.fork (leaf 11275624488) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (leaf 14228414548)) (.fork (leaf 14362632278) (.fork (leaf 16107044899) (leaf 16107462768)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩,⟨(jointC h 7 0 55 0 (by decide)),(jointC h 8 1 19 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩,⟨(jointC h 8 1 35 0 (by decide)),⟨(jointC h 8 1 55 0 (by decide)),(jointC h 16 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 1 19 0 (by decide)),(jointC h 16 1 22 0 (by decide))⟩,⟨(jointC h 16 0 25 0 (by decide)),⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 0 35 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 35 0 (by decide)),(jointC h 16 1 41 0 (by decide))⟩,⟨(jointC h 16 1 42 0 (by decide)),⟨(jointC h 16 0 55 0 (by decide)),(jointC h 16 1 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95668786282536) (leaf 98967321215016)) (.fork (leaf 13087604776) (leaf 109962437656616))) (.fork (.fork (leaf 116559507521576) (leaf 117659019165736)) (.fork (leaf 131952670539816) (.fork (leaf 98967723868206) (leaf 13087653934))))) (.fork (.fork (.fork (leaf 109962840309806) (leaf 116559910174766)) (.fork (leaf 117659421818926) (leaf 131953073193006))) (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 131953475846196)))))) :=
  ⟨⟨⟨⟨(jointC h 19 0 22 0 (by decide)),(jointC h 19 0 25 0 (by decide))⟩,⟨(jointC h 19 0 32 1 (by decide)),(jointC h 19 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 19 0 41 0 (by decide)),(jointC h 19 0 42 0 (by decide))⟩,⟨(jointC h 19 0 55 0 (by decide)),⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 22 0 35 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩,⟨(jointC h 22 0 42 0 (by decide)),(jointC h 22 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 32 1 (by decide)),(jointC h 25 0 35 0 (by decide))⟩,⟨(jointC h 25 0 41 0 (by decide)),⟨(jointC h 25 0 42 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 14228676692) (leaf 14362894422))) (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 116561655005256) (.fork (leaf 131954818023496) (leaf 117661971955796))))) (.fork (.fork (.fork (leaf 131955623329876) (leaf 131955757547606)) (.fork (leaf 2236427) (.fork (leaf 2236555) (leaf 2433035)))) (.fork (.fork (leaf 2433163) (leaf 2465803)) (.fork (leaf 2482187) (.fork (leaf 2531339) (leaf 2629643)))))) :=
  ⟨⟨⟨⟨(jointC h 32 0 35 0 (by decide)),(jointC h 32 1 35 0 (by decide))⟩,⟨(jointC h 32 1 41 0 (by decide)),(jointC h 32 1 42 0 (by decide))⟩⟩,⟨⟨(jointC h 32 0 55 0 (by decide)),(jointC h 32 1 55 0 (by decide))⟩,⟨(jointC h 35 0 41 0 (by decide)),⟨(jointC h 35 0 55 0 (by decide)),(jointC h 41 0 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 41 0 55 0 (by decide)),(jointC h 42 0 55 0 (by decide))⟩,⟨(endpointC h 4 0 7 0 (by decide)),⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 19 0 (by decide)),(endpointC h 4 0 21 0 (by decide))⟩,⟨(endpointC h 4 0 22 0 (by decide)),⟨(endpointC h 4 0 25 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2629771) (leaf 2695179)) (.fork (leaf 2695307) (leaf 2727947))) (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3350667) (.fork (leaf 3481739) (leaf 3580043))))) (.fork (.fork (.fork (leaf 3940491) (leaf 4071435)) (.fork (leaf 4071563) (.fork (leaf 4137099) (leaf 19932512272)))) (.fork (.fork (leaf 20737818640) (leaf 21543125008)) (.fork (leaf 22079995920) (.fork (leaf 22348431376) (leaf 22885302288)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 0 35 0 (by decide))⟩,⟨(endpointC h 4 1 35 0 (by decide)),(endpointC h 4 0 37 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩,⟨(endpointC h 4 1 11 1 (by decide)),⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 47 1 (by decide)),(endpointC h 4 0 55 1 (by decide))⟩,⟨(endpointC h 4 1 55 1 (by decide)),⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 7 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 25 0 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩,⟨(endpointC h 7 0 35 0 (by decide)),⟨(endpointC h 7 0 37 0 (by decide)),(endpointC h 7 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 27448705040) (leaf 29461970960)) (.fork (leaf 31609454608) (leaf 32280543248))) (.fork (.fork (leaf 33354285072) (leaf 33891155984)) (.fork (leaf 2236563) (.fork (leaf 2433171) (leaf 2629779))))) (.fork (.fork (.fork (leaf 3121299) (leaf 3285139)) (.fork (leaf 3350675) (.fork (leaf 3481747) (leaf 3530899)))) (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 3940499) (.fork (leaf 4071571) (leaf 4137107)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 11 1 (by decide)),(endpointC h 7 0 26 1 (by decide))⟩,⟨(endpointC h 7 0 42 1 (by decide)),(endpointC h 7 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 55 1 (by decide)),(endpointC h 7 0 59 1 (by decide))⟩,⟨(endpointC h 8 1 7 0 (by decide)),⟨(endpointC h 8 1 19 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 61 0 (by decide)),(endpointC h 8 1 7 1 (by decide))⟩,⟨(endpointC h 8 1 11 1 (by decide)),⟨(endpointC h 8 1 19 1 (by decide)),(endpointC h 8 1 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩,⟨(endpointC h 8 1 47 1 (by decide)),⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 8 1 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2236451) (leaf 2236579)) (.fork (leaf 2433059) (leaf 2433187))) (.fork (.fork (leaf 2465827) (leaf 2482211)) (.fork (leaf 2531363) (.fork (leaf 2629667) (leaf 2629795))))) (.fork (.fork (.fork (leaf 2695203) (leaf 2695331)) (.fork (leaf 2727971) (leaf 2728099))) (.fork (.fork (leaf 3285027) (leaf 3285155)) (.fork (leaf 3350691) (.fork (leaf 3481763) (leaf 3580067)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 1 7 0 (by decide))⟩,⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 21 0 (by decide)),(endpointC h 16 0 22 0 (by decide))⟩,⟨(endpointC h 16 0 25 0 (by decide)),⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 35 0 (by decide)),(endpointC h 16 1 35 0 (by decide))⟩,⟨(endpointC h 16 0 37 0 (by decide)),(endpointC h 16 1 37 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩,⟨(endpointC h 16 1 11 1 (by decide)),⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 25 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3743907) (leaf 3940515)) (.fork (leaf 4071459) (leaf 4071587))) (.fork (.fork (leaf 4137123) (leaf 18322096168)) (.fork (leaf 19932708904) (.fork (leaf 20335362088) (leaf 21543321640))))) (.fork (.fork (.fork (leaf 22080192552) (leaf 22348628008)) (.fork (leaf 22482845736) (.fork (leaf 26912030760) (leaf 27448901672)))) (.fork (.fork (leaf 27717337128) (leaf 28925296680)) (.fork (leaf 29327949864) (.fork (leaf 30670127144) (leaf 32280739880)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 35 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩,⟨(endpointC h 16 0 55 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 59 1 (by decide)),(endpointC h 19 0 7 0 (by decide))⟩,⟨(endpointC h 19 0 19 0 (by decide)),⟨(endpointC h 19 0 22 0 (by decide)),(endpointC h 19 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 19 0 35 0 (by decide)),(endpointC h 19 0 37 0 (by decide))⟩,⟨(endpointC h 19 0 38 0 (by decide)),⟨(endpointC h 19 0 7 1 (by decide)),(endpointC h 19 0 11 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 13 1 (by decide)),(endpointC h 19 0 22 1 (by decide))⟩,⟨(endpointC h 19 0 25 1 (by decide)),⟨(endpointC h 19 0 35 1 (by decide)),(endpointC h 19 0 47 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33354481704) (leaf 33891352616)) (.fork (leaf 34294005800) (leaf 18322145326))) (.fork (.fork (leaf 19932758062) (leaf 20201193518)) (.fork (leaf 20738064430) (.fork (leaf 21543370798) (leaf 22080241710))))) (.fork (.fork (.fork (leaf 22348677166) (leaf 22482894894)) (.fork (leaf 26912079918) (.fork (leaf 30670176302) (leaf 32280789038)))) (.fork (.fork (leaf 33354530862) (leaf 33891401774)) (.fork (leaf 18322194484) (.fork (leaf 19932807220) (leaf 20335460404)))))) :=
  ⟨⟨⟨⟨(endpointC h 19 0 55 1 (by decide)),(endpointC h 19 0 59 1 (by decide))⟩,⟨(endpointC h 19 0 62 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 19 0 (by decide)),(endpointC h 22 0 21 0 (by decide))⟩,⟨(endpointC h 22 0 25 0 (by decide)),⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 37 0 (by decide)),(endpointC h 22 0 38 0 (by decide))⟩,⟨(endpointC h 22 0 7 1 (by decide)),⟨(endpointC h 22 0 35 1 (by decide)),(endpointC h 22 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 22 0 59 1 (by decide))⟩,⟨(endpointC h 25 0 7 0 (by decide)),⟨(endpointC h 25 0 19 0 (by decide)),(endpointC h 25 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543419956) (leaf 22080290868)) (.fork (leaf 22348726324) (leaf 22482944052))) (.fork (.fork (leaf 26106822708) (leaf 26912129076)) (.fork (leaf 28925394996) (.fork (leaf 31475531828) (leaf 32280838196))))) (.fork (.fork (.fork (leaf 33354580020) (leaf 33891450932)) (.fork (leaf 34294104116) (.fork (leaf 2236483) (leaf 2236611)))) (.fork (.fork (leaf 2433091) (leaf 2433219)) (.fork (leaf 2465859) (.fork (leaf 2482243) (leaf 2531395)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 35 0 (by decide))⟩,⟨(endpointC h 25 0 37 0 (by decide)),(endpointC h 25 0 38 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 1 1 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩,⟨(endpointC h 25 0 22 1 (by decide)),⟨(endpointC h 25 0 41 1 (by decide)),(endpointC h 25 0 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 25 0 59 1 (by decide))⟩,⟨(endpointC h 25 0 62 1 (by decide)),⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 1 19 0 (by decide))⟩,⟨(endpointC h 32 0 21 0 (by decide)),⟨(endpointC h 32 0 22 0 (by decide)),(endpointC h 32 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2629699) (leaf 2629827)) (.fork (leaf 2695235) (leaf 2695363))) (.fork (.fork (leaf 2728003) (leaf 2744387)) (.fork (leaf 3285059) (.fork (leaf 3285187) (leaf 3350723))))) (.fork (.fork (.fork (leaf 3481795) (leaf 3580099)) (.fork (leaf 3743939) (leaf 3940419))) (.fork (.fork (leaf 3940547) (leaf 4071491)) (.fork (leaf 4071619) (.fork (leaf 4137155) (leaf 18322358344)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩,⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 1 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 37 0 (by decide)),(endpointC h 32 0 38 0 (by decide))⟩,⟨(endpointC h 32 0 7 1 (by decide)),⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 1 11 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 1 25 1 (by decide))⟩,⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩,⟨(endpointC h 32 1 55 1 (by decide)),⟨(endpointC h 32 1 59 1 (by decide)),(endpointC h 35 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 19932971080) (leaf 20201406536)) (.fork (leaf 20335624264) (leaf 20738277448))) (.fork (.fork (leaf 21543583816) (leaf 22080454728)) (.fork (leaf 22348890184) (.fork (leaf 25570115656) (leaf 26912292936))))) (.fork (.fork (.fork (leaf 27449163848) (leaf 28791341128)) (.fork (leaf 28925558856) (.fork (leaf 32281002056) (leaf 33354743880)))) (.fork (.fork (leaf 33891614792) (leaf 34294267976)) (.fork (leaf 18322456660) (.fork (leaf 19933069396) (leaf 21543682132)))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 19 0 (by decide)),(endpointC h 35 0 21 0 (by decide))⟩,⟨(endpointC h 35 0 22 0 (by decide)),(endpointC h 35 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 31 0 (by decide)),(endpointC h 35 0 35 0 (by decide))⟩,⟨(endpointC h 35 0 37 0 (by decide)),⟨(endpointC h 35 0 61 0 (by decide)),(endpointC h 35 0 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 11 1 (by decide)),(endpointC h 35 0 21 1 (by decide))⟩,⟨(endpointC h 35 0 22 1 (by decide)),⟨(endpointC h 35 0 47 1 (by decide)),(endpointC h 35 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 59 1 (by decide)),(endpointC h 35 0 62 1 (by decide))⟩,⟨(endpointC h 41 0 7 0 (by decide)),⟨(endpointC h 41 0 19 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22080553044) (leaf 22348988500)) (.fork (leaf 26912391252) (leaf 27449262164))) (.fork (.fork (leaf 32281100372) (leaf 33354842196)) (.fork (leaf 33891713108) (.fork (leaf 18322473046) (leaf 19933085782))))) (.fork (.fork (.fork (leaf 21543698518) (leaf 22349004886)) (.fork (leaf 26912407638) (.fork (leaf 33354858582) (leaf 33891729494)))) (.fork (.fork (leaf 17517379696) (leaf 18322686064)) (.fork (leaf 19933298800) (.fork (leaf 20201734256) (leaf 20335951984)))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 35 0 (by decide)),(endpointC h 41 0 37 0 (by decide))⟩,⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 47 1 (by decide)),(endpointC h 41 0 55 1 (by decide))⟩,⟨(endpointC h 41 0 59 1 (by decide)),⟨(endpointC h 42 0 7 0 (by decide)),(endpointC h 42 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 37 0 (by decide))⟩,⟨(endpointC h 42 0 7 1 (by decide)),⟨(endpointC h 42 0 55 1 (by decide)),(endpointC h 42 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 1 0 (by decide)),(endpointC h 55 0 7 0 (by decide))⟩,⟨(endpointC h 55 0 19 0 (by decide)),⟨(endpointC h 55 0 21 0 (by decide)),(endpointC h 55 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20738605168) (leaf 21543911536)) (.fork (leaf 22080782448) (leaf 22349217904))) (.fork (.fork (leaf 22483435632) (leaf 22886088816)) (.fork (leaf 26107314288) (.fork (leaf 26912620656) (leaf 27449491568))))) (.fork (.fork (.fork (leaf 28523233392) (leaf 28925886576)) (.fork (leaf 29328539760) (.fork (leaf 29462757488) (leaf 30670717040)))) (.fork (.fork (leaf 31476023408) (leaf 31610241136)) (.fork (leaf 32281329776) (.fork (leaf 33355071600) (leaf 33891942512)))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 25 0 (by decide)),(endpointC h 55 0 31 0 (by decide))⟩,⟨(endpointC h 55 0 35 0 (by decide)),(endpointC h 55 0 37 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 38 0 (by decide)),(endpointC h 55 0 41 0 (by decide))⟩,⟨(endpointC h 55 0 1 1 (by decide)),⟨(endpointC h 55 0 7 1 (by decide)),(endpointC h 55 0 11 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 19 1 (by decide)),(endpointC h 55 0 22 1 (by decide))⟩,⟨(endpointC h 55 0 25 1 (by decide)),⟨(endpointC h 55 0 26 1 (by decide)),(endpointC h 55 0 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 41 1 (by decide)),(endpointC h 55 0 42 1 (by decide))⟩,⟨(endpointC h 55 0 47 1 (by decide)),⟨(endpointC h 55 0 55 1 (by decide)),(endpointC h 55 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 11545476112387) (leaf 37933755179011))) (.fork (.fork (leaf 37935634227203) (leaf 643768717489364360317315907589)) (.fork (leaf 4243717) (.fork (leaf 4276485) (leaf 4342021)))))) (.fork (.fork (.fork (.fork (leaf 4374789) (leaf 8246941245443)) (.fork (leaf 21441080778755) (leaf 21441483431939))) (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39035280089091) (.fork (leaf 648721082183211673325238550535) (leaf 4210951))))) (.fork (.fork (.fork (leaf 4276487) (leaf 4342023)) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743)))) (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741))))))) (.fork (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (leaf 40133852274697))) (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 653673446876986924340606976004) (.fork (leaf 18143619719177) (leaf 57729259741193))))) (.fork (.fork (.fork (leaf 4227337) (leaf 14844279480323)) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 42334217707533) (.fork (leaf 42334217674757) (leaf 42334217805837)))))) (.fork (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (leaf 43432789811215))) (.fork (.fork (leaf 43433863553039) (leaf 43433863536647)) (.fork (leaf 43433863667727) (.fork (leaf 44535522664463) (leaf 61028197326863))))) (.fork (.fork (.fork (leaf 18143082831881) (leaf 79716807745551)) (.fork (leaf 44532435656713) (.fork (leaf 79716807745545) (leaf 79720028971017)))) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888)) (.fork (leaf 4227345) (leaf 4260113))) (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4374801) (leaf 29139004497941))))) (.fork (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (leaf 46732801187861))) (.fork (.fork (leaf 46732801122309) (leaf 683387635040142859982382211090)) (.fork (leaf 683387635040034771392100712452) (.fork (leaf 64327134912533) (leaf 4243733)))))) (.fork (.fork (.fork (.fork (leaf 4325653) (leaf 4342037)) (.fork (leaf 47830836387863) (leaf 47830433718279))) (.fork (.fork (leaf 47832446984199) (leaf 18143619751945)) (.fork (leaf 84114854322197) (.fork (leaf 48932092846101) (leaf 84114854322185))))) (.fork (.fork (.fork (leaf 84116465000473) (leaf 35737953378329)) (.fork (leaf 85216110813211) (.fork (leaf 85216110829595) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 4210971) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4374811))))))) (.fork (.fork (.fork (.fork (.fork (leaf 18143888236565) (leaf 51129505521691)) (.fork (leaf 703197093815532109814848192524) (leaf 4243741))) (.fork (.fork (leaf 4325661) (leaf 18144022454287)) (.fork (leaf 34636831121435) (.fork (leaf 52228882915351) (leaf 52231030431771))))) (.fork (.fork (.fork (leaf 708149458509379421723259224078) (leaf 4325663)) (.fork (leaf 35736342749209) (.fork (leaf 35736342749201) (leaf 35736342732825)))) (.fork (.fork (leaf 35736342732817) (leaf 35736342700049)) (.fork (leaf 53330676293657) (.fork (leaf 713101823203087120943374598160) (leaf 4325665)))))) (.fork (.fork (.fork (.fork (leaf 4342049) (leaf 54428308889603)) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (.fork (leaf 54429248413699) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29140078338053))))) (.fork (.fork (.fork (leaf 55528894341157) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 30239321546759) (leaf 56627600613383)))) (.fork (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 22542605918217))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57727112241189) (leaf 57728185999399)) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256))) (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (.fork (leaf 732911280207620468745741565960) (leaf 4227369))))) (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4358441) (leaf 32438747504683))) (.fork (.fork (leaf 58827831877675) (leaf 737863646672391243276268879882)) (.fork (leaf 4210987) (.fork (leaf 4243755) (leaf 4292907)))))) (.fork (.fork (.fork (.fork (leaf 4309291) (leaf 4358443)) (.fork (leaf 95111044505643) (leaf 95110776053797))) (.fork (.fork (leaf 95111849812011) (leaf 95110776053773)) (.fork (leaf 95115071037483) (.fork (leaf 95111044505637) (leaf 95111044505613))))) (.fork (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95115071037477) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)))) (.fork (.fork (leaf 4227373) (leaf 4243757)) (.fork (leaf 4292909) (.fork (leaf 4309293) (leaf 4358445))))))) (.fork (.fork (.fork (.fork (.fork (leaf 34637770743847) (leaf 25841409253391)) (.fork (leaf 61026049810471) (leaf 96214716899371))) (.fork (.fork (leaf 34637770711055) (leaf 61027123585063)) (.fork (leaf 747768376060085867642511212558) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))))) (.fork (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (leaf 4210991))) (.fork (.fork (leaf 4292911) (leaf 4358447)) (.fork (leaf 26941189365801) (.fork (leaf 35737416622125) (leaf 26941189365777)))))) (.fork (.fork (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 35737416605713) (leaf 63225610018867))) (.fork (.fork (leaf 757673105447744466510940487698) (leaf 4210995)) (.fork (leaf 31339638579221) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591779518863261732))))) (.fork (.fork (.fork (leaf 762625468075538427215415115796) (leaf 762606125262424593148619816980)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4358453)))) (.fork (.fork (leaf 35737953558581) (leaf 31339772813353)) (.fork (leaf 35737953558569) (.fork (leaf 31339772715033) (leaf 35737953542185)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737953542169) (leaf 31339638497305)) (.fork (leaf 35737953443865) (leaf 34638576115739))) (.fork (.fork (leaf 34638576050203) (leaf 67624193450011)) (.fork (leaf 32439015923739) (.fork (leaf 67623924949019) (leaf 67623924883483))))) (.fork (.fork (.fork (leaf 33539064504365) (leaf 35738221977645)) (.fork (leaf 68723839311917) (leaf 33538661785629))) (.fork (.fork (leaf 68723570810925) (leaf 68723570745373)) (.fork (leaf 35738356244535) (.fork (leaf 35738356244527) (leaf 35738356211759)))))) (.fork (.fork (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (leaf 787387293610796814962434359326))) (.fork (.fork (leaf 4211007) (leaf 35738356260897)) (.fork (leaf 35738356228129) (.fork (leaf 70922862583865) (leaf 70922862583841))))) (.fork (.fork (.fork (leaf 70922862534689) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129070137081888) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)))) (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (.fork (leaf 54431396159491) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 46734143692805))))) (.fork (.fork (.fork (leaf 55531042086981) (leaf 46734412128261)) (.fork (leaf 55530505150469) (.fork (leaf 802244386511814691661852196868) (leaf 44535388905541)))) (.fork (.fork (leaf 48933972287557) (leaf 51132995575877)) (.fork (leaf 4227397) (.fork (leaf 4391237) (leaf 47834058006599)))))) (.fork (.fork (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 47833655336967) (leaf 56629748359175))) (.fork (.fork (leaf 44535523123271) (leaf 48934106505287)) (.fork (leaf 57729259987013) (.fork (leaf 40136939708425) (leaf 812149115899509319876720754696))))) (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)) (.fork (leaf 812149115899473287231209766920) (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)))) (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4391241) (leaf 50033081294923)) (.fork (leaf 58829174317131) (leaf 58829979623499))) (.fork (.fork (leaf 44535523156043) (leaf 42336231399437)) (.fork (leaf 822053845287203943693542785036) (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188))))) (.fork (.fork (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116)) (.fork (leaf 822053845287203943693542834244) (leaf 4227405))) (.fork (.fork (leaf 4243789) (leaf 4292941)) (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 4391245)))))) (.fork (.fork (.fork (.fork (leaf 43435743043599) (leaf 827006209981051255051862458382)) (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726)) (.fork (leaf 827006209981051255601953849414) (.fork (leaf 4211023) (leaf 4292943))))) (.fork (.fork (.fork (leaf 44535523156041) (leaf 44535523155985)) (.fork (leaf 44535523123217) (.fork (leaf 44535388905489) (leaf 50033618231379)))) (.fork (.fork (leaf 836910939368709853920291733522) (leaf 836910939368709852820780105746)) (.fork (leaf 4211027) (.fork (leaf 4391251) (leaf 117103961743381))))))) (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557165278745624596)) (.fork (leaf 841863304062557166928214507588) (leaf 4342101))) (.fork (.fork (leaf 52232775720983) (leaf 846815668756404478836625424406)) (.fork (leaf 846815667870933741150711365654) (.fork (leaf 4211031) (leaf 48934106603593))))) (.fork (.fork (.fork (leaf 48934106603545) (leaf 48934106505241)) (.fork (leaf 48933972287513) (leaf 851768033450251791294591041560))) (.fork (.fork (leaf 4276569) (leaf 4342105)) (.fork (leaf 51133398212635) (.fork (leaf 67626206978075) (leaf 52232909840411)))))) (.fork (.fork (.fork (.fork (leaf 51133398294605) (leaf 68725718605909)) (.fork (leaf 68725718605901) (leaf 68725718556749))) (.fork (.fork (leaf 51132995575837) (leaf 68725718491165)) (.fork (leaf 52232909938767) (.fork (leaf 52232641437727) (leaf 866625127531766708720460546078))))) (.fork (.fork (.fork (leaf 4211039) (leaf 4366867)) (.fork (leaf 124801751228515) (.fork (leaf 124802288099427) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 4211043) (leaf 4276579)) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 59930430972003)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 57731139264549) (leaf 881482221023039860632889884708))) (.fork (.fork (leaf 4358501) (leaf 57731273482311)) (.fork (leaf 57731273482279) (.fork (leaf 56631493189671) (leaf 57731273269289))))) (.fork (.fork (.fork (leaf 57731139051561) (leaf 891386950410734484999266664488)) (.fork (leaf 891386950410734484999266664520) (leaf 4276585))) (.fork (.fork (leaf 4309353) (leaf 4358505)) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 58830516477995)))))) (.fork (.fork (.fork (.fork (leaf 68726792478765) (leaf 59930564993069)) (.fork (leaf 68726792429613) (leaf 59930162339885))) (.fork (.fork (leaf 68726792233005) (leaf 61029808201775)) (.fork (leaf 906244044492249402425136169006) (.fork (leaf 4211055) (leaf 4334095))))) (.fork (.fork (.fork (leaf 65428660183123) (leaf 67627683438675)) (.fork (leaf 67627683438643) (.fork (leaf 68727329415221) (leaf 68727329169461)))) (.fork (.fork (leaf 4301323) (leaf 68727732068443)) (.fork (leaf 68727732068411) (.fork (leaf 137997098901619) (leaf 68727732002907))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732002875) (leaf 137997098901611)) (.fork (leaf 137997098901595) (leaf 137997098901563))) (.fork (.fork (leaf 70926889607261) (leaf 940910596906454227163330347068)) (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 4235779))))) (.fork (.fork (.fork (leaf 70927023841345) (leaf 74225961426947)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4538755)))))) (.fork (.fork (.fork (.fork (leaf 4571523) (leaf 77524764762243)) (.fork (leaf 108311090339971) (leaf 108311895646339))) (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4424069)) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4505989))))) (.fork (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 83022725570691) (leaf 91818818592899)))) (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 84122371432583))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 92919001325703) (leaf 110511187370119))) (.fork (.fork (leaf 110512261111943) (leaf 84122371432581)) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 92919001325701))))) (.fork (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 92919001391241) (leaf 110511187435657))) (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 970605443289473469417939566600) (.fork (leaf 4456841) (leaf 85221614641283)))))) (.fork (.fork (.fork (.fork (leaf 85221748859011) (leaf 95117487743109)) (.fork (leaf 95118293082253) (leaf 980510172086854270676569718796))) (.fork (.fork (leaf 4424077) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113811198713999))))) (.fork (.fork (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615)))) (.fork (.fork (leaf 4538767) (leaf 4571535)) (.fork (leaf 79724190703633) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))))))) (.fork (.fork (.fork (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 990414902064898750246649168008) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))))) (.fork (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077)))))) (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 117110136283269)) (.fork (leaf 1000319631452557347465475424276) (leaf 101716973527189))) (.fork (.fork (leaf 119311307055253) (leaf 134704470073493)) (.fork (leaf 4473237) (.fork (leaf 100615985504407) (leaf 118208171548823))))) (.fork (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 101717107744919) (leaf 119311441272983)))) (.fork (.fork (leaf 84122774184073) (leaf 84122774183961)) (.fork (leaf 1010224360840251973481186525208) (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504)) (.fork (leaf 1010214688548219814063071363096) (leaf 1010224360840251973481320841352))) (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))))) (.fork (.fork (.fork (leaf 4571545) (leaf 87421711769627)) (.fork (leaf 86322065793051) (leaf 120407060602907))) (.fork (.fork (leaf 120407194820635) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (.fork (leaf 4489627) (leaf 4538779)))))) (.fork (.fork (.fork (.fork (leaf 4571547) (leaf 121506572230805)) (.fork (leaf 1020129090227928585098253926428) (leaf 87421577519247))) (.fork (.fork (leaf 122606218076311) (leaf 105014032031887)) (.fork (leaf 122606218076303) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517413499013)))) (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 100617059360903))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875364007) (leaf 1044890912811712427400822308902)) (.fork (leaf 101717107876007) (leaf 105015642808487))) (.fork (.fork (leaf 4555175) (leaf 1049843277800734667185862017064)) (.fork (leaf 1049843277800734667185996234792) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072))))) (.fork (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 136904835539113) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (.fork (leaf 4571561) (leaf 102816082665643)))))) (.fork (.fork (.fork (.fork (leaf 129204361732267) (leaf 97318390292525)) (.fork (leaf 95119232770093) (leaf 103915460059181))) (.fork (.fork (leaf 130303739125805) (leaf 97318390243373)) (.fork (leaf 103915728511021) (.fork (leaf 97318390046765) (leaf 130304007577645))))) (.fork (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (.fork (leaf 103915459813421) (leaf 130304812884013)))) (.fork (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)) (.fork (leaf 131403384938639) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326))) (.fork (.fork (leaf 4407727) (leaf 4506031)) (.fork (leaf 4571567) (.fork (leaf 97318524526761) (leaf 97318524526737))))) (.fork (.fork (.fork (leaf 132503030849709) (leaf 97318390276241)) (.fork (leaf 132503030833321) (leaf 132503030833297))) (.fork (.fork (leaf 133602945179827) (leaf 133602945163315)) (.fork (leaf 101717107974323) (.fork (leaf 134702322573477) (leaf 134702322573461)))))) (.fork (.fork (.fork (.fork (leaf 134702859460757) (leaf 134702322327605)) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))) (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100))))) (.fork (.fork (.fork (leaf 136905640845493) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4522421)))) (.fork (.fork (leaf 4555189) (leaf 4571573)) (.fork (leaf 135801968418967) (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)) (.fork (leaf 1084509830362490931464203714614) (leaf 136905775063223))) (.fork (.fork (leaf 4407735) (leaf 4571575)) (.fork (leaf 101717107974297) (.fork (leaf 136901614297269) (leaf 101717107875993))))) (.fork (.fork (.fork (leaf 136901614297257) (leaf 136901614297241)) (.fork (leaf 101716973658265) (leaf 136901614280873))) (.fork (.fork (leaf 136901614280857) (leaf 136901614182553)) (.fork (leaf 103916399665325) (.fork (leaf 103915996946589) (leaf 139100905971885)))))) (.fork (.fork (.fork (.fork (leaf 140200551866543) (leaf 140200551833775)) (.fork (leaf 4596271) (leaf 124807791796355))) (.fork (.fork (leaf 124807926014083) (leaf 124808731320451)) (.fork (leaf 117111478853765) (.fork (leaf 1119166712108040132263515553860) (leaf 1119166711812874212685653246020))))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 4473285)) (.fork (leaf 4506053) (.fork (leaf 4587973) (leaf 1124119076801887445271303995462)))) (.fork (.fork (leaf 1124119076506712518494186946630) (leaf 4407751)) (.fork (leaf 4456903) (.fork (leaf 4587975) (leaf 110514274869385)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096))) (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4587977) (leaf 132505178595529))))) (.fork (.fork (.fork (leaf 114912858284177) (leaf 132506252353743)) (.fork (leaf 123709085573265) (leaf 132506252353737))) (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (.fork (leaf 1148880899717676649354309533776) (leaf 141303419248849)))))) (.fork (.fork (.fork (.fork (leaf 4489681) (leaf 1153833264669805403740172337234)) (.fork (leaf 1153833264669796396540917596242) (leaf 4407763))) (.fork (.fork (leaf 4522451) (leaf 4587987)) (.fork (leaf 134705007206611) (.fork (leaf 134705007206597) (leaf 121510330671253))))) (.fork (.fork (.fork (leaf 121510330671189) (leaf 134705007206549)) (.fork (leaf 134705007206485) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629216065251710269030484)))) (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 123709890961621)) (.fork (leaf 136905641107669) (.fork (leaf 4440533) (leaf 4473301))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135804653068375) (leaf 1163737994057491022556762914902)) (.fork (leaf 1163737993836125587323841855574) (leaf 1163737994057491022557568221270))) (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 123710025179351)) (.fork (leaf 4407767) (.fork (leaf 123709622509781) (leaf 136903762043093))))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 123709622509769)) (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 136903762043033)))) (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 123709622493337) (.fork (leaf 136903762026697) (leaf 119311307448473)))))) (.fork (.fork (.fork (.fork (leaf 136903762026649) (leaf 136904298930377)) (.fork (leaf 123709622395033) (leaf 136904298930329))) (.fork (.fork (leaf 136903761928345) (leaf 122610379350171)) (.fork (leaf 121510733439131) (.fork (leaf 122610245066907) (leaf 123709890978005))))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 1178595087880760525202285363292)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693)))) (.fork (.fork (leaf 4522461) (leaf 4538845)) (.fork (leaf 4587997) (.fork (leaf 140202833862875) (leaf 140202833862871))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025162911) (leaf 140202833862863)) (.fork (leaf 140202833862815) (leaf 141304358772959))) (.fork (.fork (leaf 123710025212113) (leaf 1188499817268446144018875940960)) (.fork (leaf 1188499817268455151218130681952) (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416))))) (.fork (.fork (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)) (.fork (leaf 4424161) (leaf 4456929))) (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4563499) (leaf 4588001)))))) (.fork (.fork (.fork (.fork (leaf 129208120270947) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (leaf 4440547))) (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4588003) (leaf 134705544192197))))) (.fork (.fork (.fork (leaf 135805726941411) (leaf 131407143526567)) (.fork (leaf 135805190037671) (.fork (leaf 136905372803303) (leaf 132506789404873)))) (.fork (.fork (leaf 132506789404841) (leaf 136904835915977)) (.fork (leaf 136904835915945) (.fork (leaf 136905372803301) (leaf 132506789388489))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 136904835899561) (leaf 136905372803273))) (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (.fork (leaf 141303956250857) (leaf 138004750229731))))) (.fork (.fork (.fork (leaf 132507057873069) (leaf 132507057823917)) (.fork (leaf 139104396091565) (leaf 140203907735787))) (.fork (.fork (leaf 132507192090799) (leaf 140203907735783)) (.fork (leaf 132507192058031) (.fork (leaf 140203907735759) (leaf 140203907735727)))))) (.fork (.fork (.fork (.fork (leaf 140203773485231) (leaf 141304358904047)) (.fork (leaf 132507192107241) (leaf 141303419363565))) (.fork (.fork (leaf 132507192074449) (leaf 132507057856721)) (.fork (leaf 132506789224625) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064))))) (.fork (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)))) (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4530727) (leaf 4555249)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588017) (leaf 135806129692899)) (.fork (leaf 138005152948451) (leaf 134706483716307))) (.fork (.fork (leaf 138005287166179) (leaf 135805995344083)) (.fork (leaf 138005018599603) (.fork (leaf 133605898215603) (leaf 136905641320661))))) (.fork (.fork (.fork (leaf 136905641320629) (leaf 139104664576181)) (.fork (leaf 139104933028021) (leaf 136905641205973))) (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 140204444672243) (.fork (leaf 136905775538391) (leaf 136905775538359)))))) (.fork (.fork (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (leaf 136905775440055))) (.fork (.fork (leaf 136905775308983) (leaf 140204310421687)) (.fork (leaf 140204310192311) (.fork (leaf 141304358969591) (leaf 136905775554793))))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)) (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)))) (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4497955))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4588025) (leaf 140204578857179))) (.fork (.fork (leaf 140204578857147) (leaf 140204578857083)) (.fork (leaf 140204578791643) (.fork (leaf 140204578791611) (leaf 140204578791547))))) (.fork (.fork (.fork (leaf 140204578660475) (leaf 140204578398331)) (.fork (leaf 4465183) (.fork (leaf 140204578824415) (leaf 140204578824383)))) (.fork (.fork (leaf 140204310388959) (leaf 1262776220732490710621275799678)) (.fork (leaf 4407807) (.fork (leaf 4432411) (leaf 4489727)))))) (.fork (.fork (.fork (.fork (leaf 4522495) (leaf 141304358969585)) (.fork (leaf 141304358969569) (leaf 141304358904033))) (.fork (.fork (leaf 141303956250849) (leaf 1089541)) (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1155085))))) (.fork (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1237015) (.fork (leaf 1286173) (leaf 1302559)))) (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1384489) (.fork (leaf 1400875) (leaf 1450033)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1515577) (leaf 1531963)) (.fork (leaf 1564735) (leaf 1613893))) (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1679437) (.fork (leaf 1695823) (leaf 1712209))))) (.fork (.fork (.fork (leaf 1728595) (leaf 1777753)) (.fork (leaf 1810525) (leaf 1826911))) (.fork (.fork (leaf 1843297) (leaf 1876069)) (.fork (leaf 1908841) (.fork (leaf 1941613) (leaf 1957999)))))) (.fork (.fork (.fork (.fork (leaf 1990771) (leaf 2007157)) (.fork (leaf 2023543) (leaf 2072701))) (.fork (.fork (leaf 2089087) (leaf 2105473)) (.fork (leaf 84122370514961) (.fork (leaf 96216998600721) (leaf 98416021889041))))) (.fork (.fork (.fork (leaf 99515533533201) (leaf 137998441078801)) (.fork (leaf 96217535471641) (.fork (leaf 99516070404121) (leaf 100615582048281)))) (.fork (.fork (leaf 117108256710681) (leaf 118207768354841)) (.fork (leaf 137998977949721) (.fork (leaf 138000454344751) (leaf 9663807499))))))) (.fork (.fork (.fork (.fork (.fork (leaf 9664815120) (leaf 11274616843)) (.fork (leaf 11275427880) (leaf 12080021515))) (.fork (.fork (leaf 12080734260) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 14228217940) (leaf 16107044875))))) (.fork (.fork (.fork (leaf 16107266160) (leaf 9866182672)) (.fork (leaf 9663963152) (leaf 10939924496))) (.fork (.fork (leaf 92368640737296) (leaf 98965710602256)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856)))))) (.fork (.fork (.fork (.fork (leaf 116557896908816) (leaf 117657408552976)) (.fork (leaf 131951059927056) (leaf 11275493416))) (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 13422977096) (.fork (leaf 16107331696) (leaf 11274616867))))) (.fork (.fork (.fork (leaf 11275624488) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (leaf 14228414548)) (.fork (leaf 14362632278) (.fork (leaf 16107044899) (leaf 16107462768)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95668786282536) (leaf 98967321215016)) (.fork (leaf 13087604776) (leaf 109962437656616))) (.fork (.fork (leaf 116559507521576) (leaf 117659019165736)) (.fork (leaf 131952670539816) (.fork (leaf 98967723868206) (leaf 13087653934))))) (.fork (.fork (.fork (leaf 109962840309806) (leaf 116559910174766)) (.fork (leaf 117659421818926) (leaf 131953073193006))) (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 131953475846196)))))) (.fork (.fork (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 14228676692) (leaf 14362894422))) (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 116561655005256) (.fork (leaf 131954818023496) (leaf 117661971955796))))) (.fork (.fork (.fork (leaf 131955623329876) (leaf 131955757547606)) (.fork (leaf 2236427) (.fork (leaf 2236555) (leaf 2433035)))) (.fork (.fork (leaf 2433163) (leaf 2465803)) (.fork (leaf 2482187) (.fork (leaf 2531339) (leaf 2629643))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2629771) (leaf 2695179)) (.fork (leaf 2695307) (leaf 2727947))) (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3350667) (.fork (leaf 3481739) (leaf 3580043))))) (.fork (.fork (.fork (leaf 3940491) (leaf 4071435)) (.fork (leaf 4071563) (.fork (leaf 4137099) (leaf 19932512272)))) (.fork (.fork (leaf 20737818640) (leaf 21543125008)) (.fork (leaf 22079995920) (.fork (leaf 22348431376) (leaf 22885302288)))))) (.fork (.fork (.fork (.fork (leaf 27448705040) (leaf 29461970960)) (.fork (leaf 31609454608) (leaf 32280543248))) (.fork (.fork (leaf 33354285072) (leaf 33891155984)) (.fork (leaf 2236563) (.fork (leaf 2433171) (leaf 2629779))))) (.fork (.fork (.fork (leaf 3121299) (leaf 3285139)) (.fork (leaf 3350675) (.fork (leaf 3481747) (leaf 3530899)))) (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 3940499) (.fork (leaf 4071571) (leaf 4137107))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2236451) (leaf 2236579)) (.fork (leaf 2433059) (leaf 2433187))) (.fork (.fork (leaf 2465827) (leaf 2482211)) (.fork (leaf 2531363) (.fork (leaf 2629667) (leaf 2629795))))) (.fork (.fork (.fork (leaf 2695203) (leaf 2695331)) (.fork (leaf 2727971) (leaf 2728099))) (.fork (.fork (leaf 3285027) (leaf 3285155)) (.fork (leaf 3350691) (.fork (leaf 3481763) (leaf 3580067)))))) (.fork (.fork (.fork (.fork (leaf 3743907) (leaf 3940515)) (.fork (leaf 4071459) (leaf 4071587))) (.fork (.fork (leaf 4137123) (leaf 18322096168)) (.fork (leaf 19932708904) (.fork (leaf 20335362088) (leaf 21543321640))))) (.fork (.fork (.fork (leaf 22080192552) (leaf 22348628008)) (.fork (leaf 22482845736) (.fork (leaf 26912030760) (leaf 27448901672)))) (.fork (.fork (leaf 27717337128) (leaf 28925296680)) (.fork (leaf 29327949864) (.fork (leaf 30670127144) (leaf 32280739880))))))) (.fork (.fork (.fork (.fork (.fork (leaf 33354481704) (leaf 33891352616)) (.fork (leaf 34294005800) (leaf 18322145326))) (.fork (.fork (leaf 19932758062) (leaf 20201193518)) (.fork (leaf 20738064430) (.fork (leaf 21543370798) (leaf 22080241710))))) (.fork (.fork (.fork (leaf 22348677166) (leaf 22482894894)) (.fork (leaf 26912079918) (.fork (leaf 30670176302) (leaf 32280789038)))) (.fork (.fork (leaf 33354530862) (leaf 33891401774)) (.fork (leaf 18322194484) (.fork (leaf 19932807220) (leaf 20335460404)))))) (.fork (.fork (.fork (.fork (leaf 21543419956) (leaf 22080290868)) (.fork (leaf 22348726324) (leaf 22482944052))) (.fork (.fork (leaf 26106822708) (leaf 26912129076)) (.fork (leaf 28925394996) (.fork (leaf 31475531828) (leaf 32280838196))))) (.fork (.fork (.fork (leaf 33354580020) (leaf 33891450932)) (.fork (leaf 34294104116) (.fork (leaf 2236483) (leaf 2236611)))) (.fork (.fork (leaf 2433091) (leaf 2433219)) (.fork (leaf 2465859) (.fork (leaf 2482243) (leaf 2531395)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2629699) (leaf 2629827)) (.fork (leaf 2695235) (leaf 2695363))) (.fork (.fork (leaf 2728003) (leaf 2744387)) (.fork (leaf 3285059) (.fork (leaf 3285187) (leaf 3350723))))) (.fork (.fork (.fork (leaf 3481795) (leaf 3580099)) (.fork (leaf 3743939) (leaf 3940419))) (.fork (.fork (leaf 3940547) (leaf 4071491)) (.fork (leaf 4071619) (.fork (leaf 4137155) (leaf 18322358344)))))) (.fork (.fork (.fork (.fork (leaf 19932971080) (leaf 20201406536)) (.fork (leaf 20335624264) (leaf 20738277448))) (.fork (.fork (leaf 21543583816) (leaf 22080454728)) (.fork (leaf 22348890184) (.fork (leaf 25570115656) (leaf 26912292936))))) (.fork (.fork (.fork (leaf 27449163848) (leaf 28791341128)) (.fork (leaf 28925558856) (.fork (leaf 32281002056) (leaf 33354743880)))) (.fork (.fork (leaf 33891614792) (leaf 34294267976)) (.fork (leaf 18322456660) (.fork (leaf 19933069396) (leaf 21543682132))))))) (.fork (.fork (.fork (.fork (.fork (leaf 22080553044) (leaf 22348988500)) (.fork (leaf 26912391252) (leaf 27449262164))) (.fork (.fork (leaf 32281100372) (leaf 33354842196)) (.fork (leaf 33891713108) (.fork (leaf 18322473046) (leaf 19933085782))))) (.fork (.fork (.fork (leaf 21543698518) (leaf 22349004886)) (.fork (leaf 26912407638) (.fork (leaf 33354858582) (leaf 33891729494)))) (.fork (.fork (leaf 17517379696) (leaf 18322686064)) (.fork (leaf 19933298800) (.fork (leaf 20201734256) (leaf 20335951984)))))) (.fork (.fork (.fork (.fork (leaf 20738605168) (leaf 21543911536)) (.fork (leaf 22080782448) (leaf 22349217904))) (.fork (.fork (leaf 22483435632) (leaf 22886088816)) (.fork (leaf 26107314288) (.fork (leaf 26912620656) (leaf 27449491568))))) (.fork (.fork (.fork (leaf 28523233392) (leaf 28925886576)) (.fork (leaf 29328539760) (.fork (leaf 29462757488) (leaf 30670717040)))) (.fork (.fork (leaf 31476023408) (leaf 31610241136)) (.fork (leaf 32281329776) (.fork (leaf 33355071600) (leaf 33891942512))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,513829190448619188720340996,62721974620447916003341,26611551472501694385986224773140508,43974660955555465882030788471492640,4476666847251496850742612987937,204715715923834479875035254791665913892,26611551468874179003327384360587301,180786690887054981592196098807461842982,2795589178279578608743152335584827031729545696354209435690,43567507215594198805125342282715180,42512821916204311943080085215842349,38944762048520955777485351886524464,180786690887057399296261342489443831858,1851276983629407728684592083897777163898932,32886730854116157514563312765433374896712696565816,4496476306026850073976747790393,22068687851214777970012097658523718,180781498580256658232740009300354928718,43567269502090665129625028923592784,4753999269073820604872522731611,139864739932,271180037251692689122361962511932854365,145237708894,281815159004971260743622292214492958818,147387617379,129130860646,2951377208353343733151826251880,139865002091,3347527697054309484932488564844,146311647343,146312695920,281811264772426257750606996552715341938,139864215667,142013272180,42918648374063510722972253082226806,159516447083345077272912675471578501239,3288099320137791868688260272248,3288099321908733349556975439993,1484759985806680735895459857299617038740705919328587899,2341300881777161219535163002824500014649468,220668398984603230484223859161219600532,212692057483891333409445134186775613591,24016036828635119678110564402598044,25963385847162776283964542435725511,2177964678688214697677821434983189379027144,34401264525765547754731697400451274,26936109646286007343011323707789715,43162096766047774152942870219264404,220668398816222833402478697478090789294,24990355211806855621439434022064560,2308641084901010426155525582032168899842489,43242750948432238402841872903016891,180786690857339584946068513693184037308,329669314608361220000863092695000158654,271180037251692689122488069898568995263,271179793743935201531046476141237637568,4199373111202938668743448072641,34401432955729768821830085427597763,13484457176445822310948682598218565868774261891148901346703388727053533014118710200918264576086468,1670496333137623007279953427932817991713544980818782966604467766549199401839127774287329923525,1572718606273567653428051262436003942224523219697189793680630514336625193269932483756690936262,15553694617495236092480396731896751632024695773931392659342087526452947979244094682339128554983879,15553694617495236092480396511040868534726654576019205066477273048017460869791724917138353393406408,204715715329584574506237204186199101900,265862476172014914599720371986606068173,285803329829594543882776625237187826126,334986226591504507318584238012697940432,314022167692855073746685016477934839979123795776731785579458689572579593188987875861970403316886239149431180095820242,138792767955,265862475835286759219624245176182510037,204711253397550640790729943694411698646,2911758290802637286683556647383,271180767438245461506337321580575330777,289791500535351403257753963260164870619,4679294939232693221370652563541134938040749668932427215701534283896595611613991835252825573218173038571721181,38944752137747086612768778280243679,571202994944366612275790475436942397339540002019338770964185337864399081477600935526705553565048869655009,40891863459700451058728490971697635,334986145461866095073265998020944335332,289791500822561956476607493682885169637,311059148824479106845913790120268009958,22068687848796335998934887491473896,41657524977320113908159717963498964063937754141164,42594189297145527381072347183256046,34401314102605517420796239815283185,35374632025900666463176820036080115,24015016763624158979734246875468278,212692057483966287548203083734434746872,38944762012252738377101318684676601,329669314529129430118844100839923421691,2269384910179961894931859687872011273304125410330939991398190548015823597788993637271412838908,329669314529127012267078770800868200957,38332784142194222869468385800529155288983747408726507379252592949374008840408574214571657219743869336438934245887]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 44169284733746254062074916259915329875620775076300856583672645692624840437948457694061453654388112689859478954684015266352283569164411727383550838435631712739729406133771974467933240581669792770147839358869356693757925861418967006858379624453463946772916359968410109395097975498778566825193878602149477010603442460515658465878913795209938947340524889262241914021377126386523492613666475357096808654030811892814914144444732720374231033191157891512811557127110066281735004299889687763807390065278666704841399677204579641675328338226843288630225300422394892759060276861854554527002692479741313162064122403494528154276944889006890338130937834598415589087028896314392771749658757240406039909718120757555515039159978776603528264872116092397167067834625174660325727972475202179917785887825821946284391505267237953417873891071973646291219918626873091113059463082363545866022744379809633372954588539192053278176671852258026668504900571372691325410905210997850379832968173561174918186667729021847890054093409305734519606244073219401833910187069426005351402927932822805811636827843368343669297235490586273406256952143650850522247054115082730129724188761131758184217380198459220875155556259450028301784459032558914860767828772299343077511975827271592472348932900518467744119989456558416007686818559344127419030368981782672462758166659641730444897823552634772379304345212779967769695021944466043842117372964669335000658205212136177730979495947959991066360954366632865217274941605409659248472350564406036107396966126040325010969873666023392881840129736317516347638401266003192823742496475820844908071416589749678172429045320544878310250464651631311845579415599522660027635346901946352568325937185326128920104430847575769796807433495152787751574800191357388934909210271134327949169884127206283814810617694431715921084842548991306826902331685268503802725530422379077286568259988313649419316204389086238608060346688112359587716262609355805363661756622344107237761811091239777921139010143320062078335804747166773317176777569906828254987265015167609487723128530548627270446981702574593676388040808865617917838351209701866949758968921452647101599480350633474450388926558598840742429868136340751895616763984305344839944243686418804076376045287305651258893817256176190393443404374754525722071623629681073288102155739500693517774556783712696223770604680410404448006502494167726388666950298765317313407878317028133956822047848798464816586746453499042870177924074895579641362071184116566261818146811661084277158789862332664139849983772030711031935267097410420854967777289957186344706444384700949159372751990851138670102949232117543903306791713398190521640259028340164395255428495496575387968772466932455633979736500558501902138482982414526608528654673730820916410885639164324364272965519663806681520074281069560124214357256143303698109336798124442841443555722285353952575643935783606412162932923471587822663217993883828315152821292314404613349263240541992724138525920070108370707398659655738280733954037861087528535838587751365902324508902382019395369292983008373921885379111496496561907254015106217369280869921818316317042667721879895133052377216449954550806294415183013341410626526683648952761350057973067012243749687614102856788034219881659871550789880158899712905831370784313799103063406529087146134)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [44542568424457712653901311507501570,957920064979232636976704988630423006101575012922626565,41945152189828673927506035142103558,2733473160643470340087429075468,30830530399281991810323858977591825,40242826342711010456606833787802131,2236792334558610117551564556857461222727301916032285011388012300826153496992780249972478480917,2373977959347879584934389398718513078211096,26611551472501694331934218119287321,291121621541477460303176515840265359900,24502874109260193320881697697501726,24502874215648174456366869068976671,1644360053834124834132871930343378427253280,22392612138036380899976930207601189,26936099741556029352577140663915049,1481004570367263352856031381048371540398634,265862475865002157194043504385235358252,180786690877146625427060612515202601517,32453915510862602248077773164024372,42837340469862738669863241236419130,5268800961895575607762986799677,5189572799381311270169442849342,43486615319706200879726026239840833,43812025250645402905723453286257222,2232718262605941167090044437933806364163750257470581371780042530571008640573808705193947599431,45110475893359959425771834543510091,45434994447018386152554990564086348,138791064141,138792374862,138791195215,138790802001,138791588434,138792112723,138792243796,138792637013,138793161302,41944676733798531495709248820712023,41944914447302065171209562179834456,5120248157181329974775091892825,139867361882,139863954012,139865789021,42269195287456958222492404841288286,5159862238438462143571863867999,145238495840,145239020129,145240330850,145236660835,145237971556,145238889061,2204199758937258340171269425842911172150478421733630031377834053636483396196566862673544122982,2204199758937258361882286198296075069909029699959258264271136564280047302377121991307380036199,146312958569,2220496046747934228861416991350186197438890168882957521382923177231318446594673556323011301994,44218049870799285927118155486925419,140938351214,140939399791,140939924080,140940448369,42593713841115384949275560861864562,142011306611,142013141620,142014190197,42918232394773811676058716882440822,5239090400952726481165407818359,143086883448,143085048441,143085179516,143085572733,143087014526,143087276671,143087407744,43242988661935772078342186262139521,144158790274,147384472196,147385389701,147386438278,147384996487,147386045064,147385913993,147384341131,148457951884,148461097613,148458738318,148459786895,148458934928,148459655825,2253088622369286006241712122364736248015713663181612501393101424420988547390886943621945660051,44867086978116139380684467528077972,149531955861,149531693718,149534315159,149531628184,149534184089,2269384910179961916642876460325175171062676688556568224291493058659387503969548765905248752282,150605697691,150606615196,150605435549,150606221982,150606418591,150605370016,150606680737,2285681197990637783622007253379286298592537157480267481403279671610658648187100330920880018082,2285681197990637805333024025832450196351088435705895714296582182254222554367655459554715931299,42269848960903835281478738002481828,42594367514562262008261894023058085,43243404621879115461828206064210598,43567923175537542188611362084786855,159518069715737120298897820064782914216,41945350216704183943947613135671977,42594387324021037397513925176824490,43243424431337890851080237217977003,42837994143311386508185462827782828,42270086674409139736314939791774381,42838013952770161861408697499456174,41863963074673623860926996015354543,43162037289307330768059620097659568,42513000181990477314493308056507057,8762595218031459531729805416698546,8762595218031459531729811590746803,8762664557181212124314915003830964,42269611266746657269405941041074869,115651598228505712549790953035593552566,132931562292566370073920231939003257527,43163225779453746131677400647471800,43811946032154885476094455557788345,44217594224227918884573400583508666,44542112777886345611356556604084923,44866631331544772338139712624661180,130278948546192657973803832949946323645,159523262527675440884594720916302336702,146230333572347556178044010528775213759,156865131292377609901809105535169204928,34401264526974030852492955592594113,1646051901421609168816977856227852278903108141009387371423753506720401979262537866323030348482,26936753373896771997326899487871683,15553694617495236107308116975905624463853291209305199827357633143781357036688839431958324563055300,15553694617495236107308116975878664517186140569510532812270613513107719892266298859477220952806085,36672854840490146402280107889758918,2931508511770125558515583161031,2931520601028285667213412930248,32291636424574613711617968346075849,3763492480381300689683561190091,3466384448821147227396076671692,3624840776211147409582806471373,4753961791930654664802058638030,4753999269073784576075503768271,4516285764802221305012859179728,4516285765982939033117443494609,4516285765982939033116906623698,3941850147122770305940413682387,3307908780684068547398021354196,3307889435804919377075756274389,3307908778618033211142551573206,3307908780684086572792720855767,2931567749578026538715247284952,2931509719957967308410813944537,3248480404358026903089242706650,3248480404358026903088705835739,3347527697054273456135469601500,3882421773157893877671758271197,5051104882929962842485103203038,3565412400770423373424913289951,4516285765982939033117445460704,4516266421989107470946063880929,3565412400770423373424914338531,3288099321908733349558586053348,3288099321908679299764377228005,4753999269073820613670763238119,4753999269073820613668615754472,4199315081582879438439014732521,4199373110022220940639400628970,4199373111202938668743985861355,4714380351523042100809141457645,4595523598870706597417238139630,3406956073380423191238183490287,2733473164185317266431576445680,3307908780684086572791647113969,3307908780684086572792722690802,3149471793893482829642153792243,2931567749577900431328611144436,2931567749578026538715785073397,2931567749578026538715784155894,2931567748397308810611199841015,3248480404358026903089244672760,3248461060364195340917863092985,3248480403177309174984658391802,3248480404357900795702069695227,4496476307207549781085215986428,4476666848432160529054062220029,281816538684205374286563181400411247358,34401432955729768767786889899152127,34400789156790314666822143133881088,4199373111055364716153771660033,2931530272877618485211369181954,26936277996459205673996728802874115,26936278003712760627722096963097348,26936109643868155703786464212030213,40891863459700451058748290502497030,571202995511803371749347236760395099058505108680602150591370191771681387534977285634466403694657177817863,571202994944317723412358425530649189803809860627100053252617185806323079609508177466008227381776566653704,265862475865004575045682733644121641738,4549711394572603867728902718383357571207631628,26611551472501989533895802172478221,26611551472501989515868194491077390,3211666669366701461346791100682493295813825296,354244615838900883189965544579389297426,2341300877963929563555027906908830953804563,265862394982955378107340423002442961684,4679299420635888453825822705150592623684367984990206446258961597602607240327958056992817036819674102672823064,24015403025096113002293316307948314,285803330275256584802972368094839116571,252563705030931376126233574522846286623,18056804425214020374559705360203408711105059894469724373592461179371022198063884987078476603757345,81323718504469635183031472921019553597477378295930100696592254648785700488342381579013363581619774145728458691365,2232718262727535835835600862251795117977192259159664659767769626049568762035368707254543356711,372203474579307724337596985681841820457,314022167692870753053672509709306954800082264458084343657031065200864979118013377758575504720384221414287250998858538,2874788520043643710325391624171279861748524,3746884554131760994724474461358798584930210606,212692057483963869696599885472127685423,2700651025758472939899007879572004011414320,18323802804704134134859083073474602724024278116213873896394122572090608782683073011459131956433713,38944762048520955687397962955100978,18724300373939304775308149643381393745512285214155746290759192873557274981266943114588437347734324,2880193821469335973430541766318724724396853,1677031144686099795064038543006562897466167,30830530399283615249887734573470520,1287211731689061390534399006215223190654449637381280570,38944762048524497642419495325668156,34401264526975211570229864594412351,41378651200962698327502338215842625,26611383109028836191610010159289156,334986226650931676194744017943636218694,38944762048524497642430492320994120,18724300373939304723431483419683124877003822759220454960730538864110004012184999614164771953611594,2945653665003042088581688901435088437089099,4728248030571272513877362856824835262816523085,265862475865002155865607695309296112464,8141586134879372922817173994998779313848241154857617167189,334986226650931677965469251263178478422,204715715923870747649659740058528387927,3288099320875715681430851162968,43486476661956663344217073532375897,41378651200962255605644562474701658,24989711445502495691966087917867867,34401432944849288871359028661457757,571202995111269127908095000614314052479742929442139908146557038451560797172184038384111388026719677354847,281815159470450015765102546134716814176,34401264526974473646414915732411233,334986145461851586930250754379193520995,372204042546194121397460360335843201893,24014927625896553688260121381278569,1898644362487248492348941314217890091525418992203901697195585332102240311569509079326163112811,265862475855098635551324661907001447276,751327671079381300143742187551609514912241527158018925,34401264547527393225536329593557870,4753999269073712500858944394096,904041075565377917918433631717740013201130757940319089,2931567749430452586125570872179,334986226650931676047007904981048890229,285803329839493228493781202322612228983,2923765917118564074844770685184097810453370,150108592576136267197016025830228146312605993857433849954934947330010705174135556957128661929916011387,2700651025271695116664775025046064295482237,107672989922924603427946649144337168615704443799778809363174275,32291636424574613711635562948039556,2931567750906282192812317610886,265862475864986437616253205729169937288,3248480404210543035688134415241,180786690857339584945564070951157765002,22068687851214777970012093631697803,113561277324,334986226591506926498353009581555979149,200727545010072261828227523482348884879,3248480403915305045320213468049,334986226650931673833344533357150344082,334986226591469448026535107444248155027,348928272010818129802198241841128772501,329669314667782341886561350289278374806,334986226591504507318584238012697940888,334986226591506929154738201590283113369,334986226591503298392206174830169166746,3049094187148236516265884678856758157972379,334985658654310537019091836544430642076,26611393006504373730557868005102493,862311080207371770828475226045567417779263266879826537581291836320,3248480404358008888690196353954,18590801184194247843281794563047516350907395361433618215832492221379964606046802916097249129173923,2269384910179961894931859687872011273304125410331252223612364529669329049183045107616362959780,397739251164516792961962919,2236792334558610117551564556857462628847145466464670685320994540670540051778876092532336792489,271182714529760371142857923549102609323,271182714529760371142984030935738749869,1030085803425866628615685378992,11683460271360928952060639893885875,24015403025094932410672598896251829,2204272368494202471005813442287226399701614159745163032377127356728013334464345027505936569270,138253991962742876746046859520825103288,2236792334558610117551564556857461222727301916032597243602186282479658948386831720317428601786,10147667566730460075667646919336443642032183870274932500653640493266026814570216290521967844377571079834047420,35537218121318102842157424604058559,38332784104114186549356753508593122750231677746223449677053734008003057737237131951061250730408102425281410012096,41378651200962698327495732555649986,137187070915,334986226591506924726925142144591860676,271182714559505990934601981783142306758,354245183993966258135752028319805182920,1611651070329456825902422628406545120236490,289791500535351403848500148974770361292,2814898825899734948486219871193763530478541,334986226591504507170451836862151267278,2253088622369286006241712122364736248015713663181924733607275406074493998784938413966895780816,34888101785837554388561591849423825,289791500574969112473386972039515608018,289791500574969112473386983034631885779,289791500535351403996074101564446774229,30173966184555622394717064935306935847278995218008976957067794309145918221011895358427,30173966184553855129773113209946237387073524383312959183661642431300633939095114388446,3971604240612295381216374363104,34238985495088146722386423364817889,34401432955729768821830085965386722,180786690877151461277913056608269046756,269408099157023010857464874322448136472502234062623718,362234832558000212017263669949102101480,3307889435804919377075757356010,212692056859965925798992848436161450988,285803329829580036330057194135986017262,36997502145959058812132676432303087,269415772397458143863466829732639541073837354066744305,2285681197990637789954608110764330291200230128681121335271400340342651522441206854684799046643,82526172306849837795710890467959825116219419127708767389176269465093056524931492456015487430545977318398993273845,200727545634048443732645679314963469303,2700651024622628291532537856485110651982840,38332820853852479156581984059489770712027101601151142093671957383478542764370510472636080885387969822988772479994,24015403000916416018380011912565755,26611551471292030570492455897830397,25963385847163809301628271050363903]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 22921757173449575888953605819279391599377588291861868106176031973856977764014872951162416863894650616080308921588283357263399757227739473942668960458927569049667815166868847584502707918773549771499029565178750163122638718772535564734141131313340437166031652623676566183889033189339055577045013665407716462284395586007284285108361267923830375646119277132737420483828929477025686396292207066549378045293454791141231426424782054991678470333691386414640165934362923503688142471503458939672464260422462117037058648027279445179359508786642223585150041024811662082821100342093182682843082481074834226184204977146098494119138546728105677676909420565591943584750064353209009761172545173519678413381198044717817079715284507870769004221767031172411572358142036719950192711590778965203663132799336107997914705070024383121789338407136309160170033715200188496516618704890222178667311645275548858438704948683970736790961409682730915357413022487051700397580135230419797529606627164609172030945257970653183356688569290902864975211744366415730630721529221166949008410693967705759330488886483284351992724698830968255207534324356818707407313570018986355658417653509720626357176216387054380697402267286414180584471380144628951739782662254481103600546747422970953443066069603453558211342721348622941563264530480806378813033947910673777318361988601252724409415877684683570529745860641669449315221055895378559046860682228503465817393624829147160321301330051524016203939653216707957964573905505744232589824512337983523807905836443296495449045859296197531872184428185021358687997169151463882464742946137361895188179221396020136903242118999372974110291285585768610385628914270767492999642420942154524310820771139687335418438803476287365886650290391208140609538456993163033299794845040889425529550876826543175960262295590441697025969180449948565870365347400296553090224104871305694316444722043016757353939586345530404129621205740750902400078654739195292786634244025862727165735476697313635002813329716861559124030003978306362409682506627517667944754439792076781815543368896395044766888243241147608038278329830867618500598081630015406896710136637583720247007492820581351622409492114102307763539471241492188041093253228293900357573352941805371796103984532480399798162501269567282655634665627061919407485540010279017577795500236734094306212614557506599891657600256367570692463198306063794835335858467353734467941919122322944044796128646140835502502933718136760199251162251270076641296257535061040277683817372520080871198742380845866022712856030512847871731610204643052963069485761239524341227752346737202774858748196918486940653828051880183279435492277661198703712389104439149398174119999334876302875759345438975940426151170913944333338178766685119519936184026306810071088856212472873898041930632013476714948367039985933791982543313234037127368243385268763110146054535747485269037579533945089527651842725096124250405141860900128728273482597632120969577207473971096500013367251664321028336690819145001196289792958884120788756672241358469321872955064510762313498297881057163230965095191902767866005311126581254454122095210432599699005689652388215742893459598261377984293781404501935953721833765688776632126671388356918567565094811557615784089252070499983029774923109283715861742395872628948461028643861026673274911953370411734179759881128445129461701531155683380540650763700491275232125841430002868514315378981601946118404733012584938422909708258525097274915012378490845785415489034973945670446010707468963025016832185015847349621137120963713504916471248175408569141778423382234886957739736460617470479898691618398633330778085326849535265087876608716133032049948142218557746844510132531061893180077899264213902242920294885669357938422648088494035290251919021503797865427507968772712523728330470614677832316650015776690149986809500086040054133529863848976267798702496307839435514813434494426955614824572522321804700557097772790253726755427121839475030837608900727470582895683910563962044711856995285942255481651876490433035562409762163004709468852435272421435925534647962354451492317057466335755298647119107315596480453804702622927161128173457515033650533611564724119451154256625600320211967858151655237701512191552684799448296853667452687623101288113132797197000767693314682933041232453690084050304644190528740966303991111209585957698546997647336195923149012747460307093283868714772268107323059672449292)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [4277165382749135222370669600870526332794457283095068394985766115676200323024305772516525439081597418992668398488548447238,1851276984359812158903595012172658842047495,27098388731365660535821866189132808,24016086405474498940258565040116746,24015403015424706445376282910921739,30830530399283615249872344632398863,34401432907372293315395946845312021,24014927625896258540359344638301209,329669314667782341886993695853505942555,24015095995414188626730668753359900,4152127990820226573958276153550868164364326363594021326639509989856286,24015016763624011405781651561878560,252563705030939839788697532302248219681,334986226650931677965451300636611843109,329669314667782341887047811617607128109,26611551472501694331934220267066414,1898644362487211438880385373032063539695573799989078712435377626111782213411359387397981115439,3288119872614595078127415235636,24989711416483701102559725712348214,25963385922126507492943202916537401,26936099727048771907200412662764603,354245183993957794326849152608494523455,180789044280397931634582743388680098881,27098200556015585089220392424805447,271182714549567412066571908728794911819,2285681197990637783622007253379287704712380707912653155336261911455045202973196173480738329677,348267877318712142683245419468543038545,351586159847331051444157930458828608594,281815159004973679185611412434631169111,157130338433517982908890793244296364134971775292507,334986226650931677965451300632585311324,4679299420635888453825822705150592623684367984990206446258961597602607240327958056992817036819674102672823389,34401432944848993723449451261203550,4199393661761154389335370634336,354245183993957793293813470082250151010,4199393671353677495840957207659,24015403004542750683273349849846892,285803329829580036329624637465257284718,162184233775764140360870569237741704309,2945645024209743396757208639063229174191222,312388539099347892855931011531362997368,2931567749135250637747737105529,37971087502988172222401559665480826,2814859607994071457883925199271443317232766,22068687851210498055109441380160639,334986226591490000208712833665045632128,36997412994932974555168432090944641,2700651025271695116663889076865795320353922,1601237109942250458635809502073735236479243777208512901189536480627586531466619197643258500227,285803330275256584802972368088396665988,311059554472671179879322269063951553669,24015403025095965428340726094664840,334986226591506927531406708697816896649,2700651024622568841394661654154507363718282,271179956122054274515806374113321948300,69726928093788784596235159366534324927222883377331549469313621314248422803895041194581082444064527503,40891873363221060201375107441267857,329669314529122176121204561909292471442,2700651024622628290324645054591385770300563,334986226591490001536878406972133348500,40891873363221060489669272447751318,24015403025095670316473141196264600,24014927624687332720740317417149594,69726928093788784899792003306852008202210140799226045001677498185929915638799383986557098871567586460,666178500078648016661749103677112460840699828456805909880381886272651473849840084920663118614342755041626372672230559,334986145461862468295644954169500767394,38944762012252738377101307678594214,4199373110760162767775937893544,24015403025097441311990608369849513,329669314529127012267511116365095769259,2896650335486922270927977336381814061733036,271180036964461581656322212317681587377,2700651025758472944737219338763801766401202,2700651024622628283070057119235482987173043,271180767418438420582623331999615292596,334986226650931677817895292068379235509,2700650360657697179471860376453654129317049,334986226591506928859320080425771865275,6794624082069071378408971651600285636096213562630155426063444928632000,329669233399483760924209034749625668802,4753998062509238274873430643907,4679294939232926873472204728237021674582412365923955902752975898803684706612934453837012132554913313226921156,271180036964489387983389212711083316421,40891863459698680045124049199436999,265862394982954168886372903193915430088,40242766921589419978316412020593866,271182714549567412066698020513477563596,34888101777375073651259213396513997,38944752137747086360564989118158032,55661182876506036890938361972925225726295194144375898094568521934838699219,38332784142194222869468385800528977412429821287905963287436155416721599995949383635495415800558168563130457035988,265862475835275876673440246468148991191,33103002145452433817909320525550809,271180036974392908297564157524103140570,26611551471292030678585444024489179,354244615838900884223001227105633670366,4753998060147964961446329062624,38944752108732128964152934479205601,334986226650931677965631449019753174243,38944752137747086234360845190075621,1287211732179710479923571814735222447685150040179250411,334986145461851586929980538401551291628,281816538129596146542946794053580526829,35537218121317955232211248051066095,334986145461851586930250752176412169456,334986145461851586929980536201991165169,4753999269073820598275452966131,212692056859963508390201584337504179444,42269383506330724808859309045880059,42269383506330724898931301593289980,3248595254672073534295125529853,11419206704401200025327748303118594524987528447,200727545010051708318298544116743771392,33573948000515155781291007683504280512666139848573031786111405627495159825475527152910,271182714648602611815201425556213863695,18056804425214020322683039136505139841793128417404937905792824129911176250347030634052824371467536,271182714549567408672370972777689912599,3683345481512921765478314818455612472568517006965883698227478770021434832408974616,27422946905149826026989546490664218,1898644362487211438880385373035354548810216212073388650800492327121747685142626547124678333723,484814970777868088527394076,1426203646406363384273394832669,32291636405231357677767748917237022,23853123972658047252902510973785375,203386325559850936588295129537867519264,36835133924361464179372770690438433,36835133924360283479665662222243106,25963385923326578659207678086092075,5159836853209985630387390551341,32453915507237153225034192329905454,5268813058533514346204580943151,5199430377267353556949168985392,5199432795414176724581936764209,5159845313771883211573554451762,5229169955971864506967905408307,5397655544949697129464526443828,5348137943378281918468561474869,5229172374118651645804191094071,5278660957928441062175480714552,5120204632899912386988392813881,5476883707463961467058070394171,5159816296010221388152397010236,5318272621038750063339484910909,5278658539781617894542712935742,4753998063689829893392087127359,40891863459698680045194426265113920,5051103673118555368540612793665,4753998063689829904389082453314,4199313872657059819408840693059,24502874146737336648951355551454532,40242766921589124632237455900677445,24015403025097441167866622859056454,34401432944849288853340232105465159,197398795728060430382278419822793561416,265862475855098636879760462186579236169,19472222495993072064118043697124682,19473054507772880967357754018108747,17850382516155707541265138004006220,15903191961205158444067850701903181,571202995111277281523041658168747729042919375690053760345894552342622757442372429046288582003104029250894,265862475855098635551324661907005347151,180786690887050145741343654714395563344,35374988619123491063346348387079505,180786690877146625427060645501893743954,181245115454917082018488752111769658049402578048339,1611651070329456825902275018425158424859989,18724300373940276287610911576434529648476898836349571411525292873512430313754739497475602008937814,1484759985806680734566151157740958848232116860325631319,9927211731502641013553646596804144726254549296999758539559556582449204520158854406788454589841996770828522842,10073617124423572097711040064981409288233654255208693128631478176747141380698671283029441851854294355480581468,110356576607101796620902541725073395621210079106397,1256566527289870478860131529150323353118689312558983009553384089434349275787847941099726390336889034282334,32887310717063413337113088666322112093838343509343,1484762177746926299468461386946955825161184173786305888,1256566527289841951901967827377837169089876391774604434010173801845299188131955399850449987662651614303585,6794604315927633450776279633827625209982678424247710827861520495023461,48552154674371923907942,3238703858841627575051802236022250906411900372830175857684102411240622772685542759,3149775534307368736966499719535578593180589024606963904501798986722545489122071912,43829788191502278694249,330041766593454182076880234,27422946905149825990960749471700331,8762595218031459423623622881809772,8762981469831269181649889574098285,42512980422099431470921939364713838,43162017529416284924488251405866351,41945072953197184699051416328705392,42269591506855611425834572349281649,42918628614172464879400884390434162,4728297049178066305686955455784187424462181748,2024940593019823577244626942813659725816410696894466818584905735627009503638188730692412118389,993845969037969559076463646693601009167681156938831222,105262583033126436868710354741890553928132723007791325388051831,1604372926958157698836743419768482128931013011853153656,862311481966456641026256861575338835238032302225819112693119128953,1666118846724368421419410788357719806023034,26611363294734209913816903898600829,135576196478,42269383506331905562609613042521471,108521135589657365812252031733120960210839166621067,43242939167307185580800907216590221,10294243181892802145146117113908906711639318851116771550252328717054393742530850132842160402990644464933311886,38944762041267400859782169448191375,44542112798440445962242664922518928,114098214289,135573312914,24989711405600417246976269611570582,329669314529129429675545782333893776792,6686856682335079507896354508159535910949128147187002248253572974679453,1252389994361004062564640208081472282793376,388070205934956382462776739,33103021952493062383989320865027493,9927211731502641013553647021777793525171273152181116652261363603787009792713641265834372614450729407967827370,29207858387111308239065901912298923,34401264581377316174745946485429676,10294433606401759137592463988491352633743012791174477099171647289852890874295866314906081205740512597578782125,43242770778445114142980012639425966,329669314529127011234061102679575762352,18056804425214020322683039136612986209877309439986837918015729857321689616968283921118323554031025,212692057483891333409246967007078290866,271180036964461581656322210144965105076,334986226591506929154738194985697154485,36997581365657911747542756737947063,4516266421989107466531910227384,180786690887057399443330880924664698297,2703749302401941072917420938683,29207858387111308239065902180701628,2703710616775713404783830341054,18056804425214020359738317937826935695481853969807240005729200216718357091477366839582284376872383,4714380351523042100796253967808,4595523598870706588606110537153,36672854840491326939714692990801346,36672854840489556052283616873846211,43811549880461391500070068442011076,36673023200336669751432079271695813,329668746621658110020739245842059761094,2221528798401352623796457001004328005932487,2177945402042579981707936028535229224818121,303081509101033622453000683732127028682,329669314667792014031492556575431202252,2700651025758552178941706838402279394416077,1365044001117487929582151035816812345350146132627527122,12176773166748799625150492976980727700895405525,34401264526974473574346326309705175,1481004571746467187767210688394810408146392,4516266421989107470929955558873,180791964947377231140621025841147811290,329669233399488596627505512079257245147,3288119873500074831258585699805,194751516268134061732313154670074722448657325594084,350923493198474048044319940170211464678,32291804823107943934244923040175591,4516285765540217175348414256617,9809162813379557668365207738423880430771185112591521813994,24015403004543193477223899436586477,343610791872621557239770770623390914030,2700650360008570969491268022784478535914992,960911027232220818239393647272359377425656651473589748,64284780483449567751748926558223934168470591161020286968796665,18056804425214020359738317937826935696486239302292924599488409296013749888093081226102247100159482,343610791872621556206735088097146541564,12176773166748799644962375064497673980281460223]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 6163998259094210523780790553083161375112743214672180595401037886662110025138743483279081978319053462593767043012513576674947109926801488097057161080824148049016452830343175555638001889476475584451461799460527934504995348704650725503116945945500138512454342311283277409751079720500733889236635944002750787757014867644437138870256269526910524897303297342173212362800659660070875126055092730109935647162903085357374064180035884275911201844364727640869124369186560257788079287557666731296427979003721992778120725891297285390163180578681595622232307236054103565105511994792313954538664649383713792576747062385903182225548959982423342806842143389384370415061502570295234189889849256569134344219504159260288313771032842086119721399676316337037332631533110936141369525567284711427788655283403610562265195274386919834414491523795376947828579373747809171865980029570845181514969965287500759241011702833013883403607270124353626265040403713610455204553128838411482145642624547608466222718999097440875496891765545522614889967818383271862041388222029012082049158901324790159621021024415069105829074166227604101839190005689376406158978576966724226548363291194871680556067809294214133599325951078853816739737168565449150053754264093473600678277741168525624423056909851110152899593350564782163150895204594677342159853795194177628448485336545117335443746445529360532941491221474225216037528548935480667693922248320368836992369843250815911095945577997179468142366237361738030409523928739892846454067589113296694619533133272103908326014828063607678971058417312895768457584156230146364184396166680597928807259959644910946482838783267088156792711122960781823848190559879734529126555523125717508218841505326627926430894865354280776732629464269150417873320765448167218601483208321755045888920045979339736277237919986524390287805144354460264402023740368328234918195638751860481311546671367568890446944444309360382995288782381552161314723067694208214602565527852053445449395685801327195127381811786269425521201003263175609614366140336331271092156592362246354688560706856568409016581807157413215391626110774799920425850809502018645337177353014494658022324972120576253070669888859978460037609751057938053390726548887397753714522207115305983917972987894407122781297579351055382549129604897566598320695695671769446781940981241468022438791366817327987960563117611890994018420223623961251424341674652704751491070971249290357422052144764474500834808987788063878087698733792592755378986975517192706781988635930320503593599591183901996483919219216882081865552389673649790904343632246093441210241359107710295754890615300915497755503393145681520243634094743396252421918343603020498766226979738009987274604961017382840096135716489680586637697987797210242910573870992252199075136035062628572668025223290994301337337783714252353161699183223279336577446608414054819174879763814590682739674305905455881019795319270645359309020050191524334561799103564470861570156334624014207121824990575615519122986913623818066182525582469590403835213518758272364988398942155247911887902253901689187724742090842956046997348738869461189997228006120019872866668832970564740684951101878384518980690649569649515519313138918592457666270293739955656553784112748302926067318754537520914317266238726158114054269429042151804999089198798847651409337194656108511267580017660324591947513143442353243107771460699215249022762720763382259091120501898022931378821279284900383677402693608019906989606778961481491978078658654426550628306666879974003951777610513232616725598311724865094746381950977921293790988691728472046065780329429343405547740631245420467376526637711453960168113818470234875662817362360137692197792231757158583821040679251526824604258290419533917159810349609968064471521557558242342296320360019079677220158194793957905380384253639437535095247449425208206626987522318481529236189287716644564121500999822532894980541168428175450439953085490454929353692287840424047280329100390279491497100042392984023005630733939683944071530627616481336662897421629456781602274849322551831236227240818304619074849693448937727290549799456908170406522099878822)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [1287202231928277182200142455520274339261030427176408578,359576863403677153798818078271645521412,271180036964486970131641859677476361739,271180036954583449817358817478283367948,271180037251692689122488069902330762765,329669314667782341887047864394165261839,334986226650931673685770582966497187344,334986145461866095072833575474259826194,334986226591489999765774803113902609939,329669314667782341738987399898625218068,38944752137747086342447234636355093,2384862337355084324319774098459819037627926,334986145461851585602031137876040488471,334986226591506928859320078226748610072,13266586508458067491423077315635459847788824906457327212057,33103358707245695955364507380618782,81323278152735364855608404853100400948143127412509213940836801546926069754811304528907005767220490843597943871009,329668746621656897552262067939249231395,40891873363220765341770689896257061,348928596598719402675954264545849153063,38944762012251852897356972601284136,301056916409315745814025771,73348740552325189604911,2204199759058853030627842622614063823722471701648341552258863659758607423838681993367975794225,334986226591504508646749811319785657908,671146738650028855921831808245963268874635688739912647138142678324803808817762108518740010977487347479950793431750199,1643333277851200350167818181110087466559919368892454457,40288013329350044784186,576324388235552845881828197444608281402668726726717586282590902511915054137230248145937831840409122248054539046786619,16227710467706179821688084836947518,16054316579038592308997528337315055565784890627949730325890395101936900403644310065056330259273282,2297891170954439507351533884999,10293792991558618970985758958915837657952346796969908949220621780766654306318584660942606687203395522004424267,44715231907040337172044,2236792334558610123884165414242505215334994887233138865256132969558146371246886773736397510222,190364379786527528689797573576860951731489330009679,13247208934284346372990160887819479571677419088,38944762048520955687397951949018706,11525384230023843872052219589949090487547455396440048801364,45600675622578395649625,42269215117471162128203851665413722,2341268975356205878203607750531360696505947,1211817838318193479617090719048767656138254453773552317465403823670283284022309590278518724966878786524765,850780496270947030184693009000118460968403774504092543313112045152,271180037251692689122488069902327092833,4753999269073784573876480513634,3248480404210434936088977512036,289791500822561956476607513468725761639,334986145461851586930250752179633395315,70352098173285258839485746559302294619311567941509797436772702501357968264082756120743587245128787872334663292534,225985960004859883121437423467369731704,18290428008263973641302035888689677804858806138101160480768223161421756895370199481660073494091387,47371563053654512604804,311059554472671179879322269065293731461,370207522650437814187655836135850776198,334986226650931677965469249056102160013,41378651200961074779814674208364176,99641929076152199379474181043649264244650373318143371218687635,35537218114064400260445067331999384,2024940593019823564579646205262885893977949203091027641321853694093297841817393232529405154969,203391599669690787708135267567518455451,3307948677597569298569443350172,904041075565377921905630841241999991822377204750489248,2167055037884549215110542810222628668806817,33103031854804450847416890883315362,2248360270018290800717692245669,18724300373939304723431483419683124878008208091706139465286763826212914780368158650573637952116390,33103031852386599208192030580414120,135573837481,335650840510161551546911232611184973484,2700651025758472939902402098495965078394541,36750111991715876574895,4199393665450719392253900002993,310730685608763657932773042,47375869029320257705651,19473212983437327904354151263147704,492563410239035101606374486266400737208010304578918976348054812980457490254738824865249804694394062991265095869798079,26123742508572972947137,69726928093788784596235159366534324927222883377331549469670482238085749389298351412886926402782664387,330042799611146500409759428,2703769857682865580741826778823,25111423198109535113332885581654124277511383157483258131879630,330047521977629370054973135,138253748573827632040485981406441772754,2416733410593332912086616512211,2248356640289046589891889731284,40242836246231619833434049112184533,14318020388176185384215104365935133688061859542,3248457433439234608620227499736,40242826352383154955394987140323035,329669233399488596626911032522881636061,34888131550802225155689387042215646,212692056859963508242483509961071531743,69726928101946378371617607241060918664730277872241368201745935232854371506104470273321528420560443104,40891863459697646595110361531946721,1486422505706640579242003248976725815695074,1481069051069654847481852208435033685628643,7258473630585043336981404548618150312086532377698063455973,10073617124423572105871120152966837311635876558009753961341813252185509710214090119367884906104823456095180518,153389468663310785144283182052958638804916551730298392823507533278209450264413200897521134378934605543,23773378450699958707557758138436855767389804264,4549891071638355204385110300131858758770988777,12848960464113831284714535611809212740503681601742701696746,9927211731502641013554643125304158933865536118770814047388529644567336978311618507217682371657126096238188267,105258708695825956097131514980273238888610954925605628286408429,3564774382133909981364578129806716054926708649648619686019214967806906145751602927,3031204434928356952852763030886682175538840560309347966925394420698442444370777840,2060145019929749903983484868337,30173966184553855318492739880049794719896897027073712824208032515253200182966332430066,5278679097571677947133996209907,181448059778641439907432735099429426932,14317862480538446400941813670589425821788772085,1229689590383736829329970669921043519619038840674039230334361991913350323848846390545930042726897539258102,5457581792498879235399809782211295963533211484831532599316642870869098597742000562064871797316192320692395099981193058039,26936109663212002033449241367942904,220665883629064880959728941110247462650,350926333013140101358080030046031255291,38944762048520955651366955906537214,980554908393378670689491457793,43811946043038317049765481429505796,142244596270373913730397472127357163270,271179956122050645967460099145922778889,82523071483277902691296223752952877403720733093949626653526640987622354498998328130084940426979139961273585506061,2700650360008570969486398046258649544169231,2024940593019875469291916772821340564309862787810915829283954207364194421028854965308191315734,1023782637246374174374468139226923248000974142375565081,149835219634792195537291476337008768496560781395706361569762625058984371235214734412910030547230037791,18172382337507579881250827357366212724118296412485469435885377055345976234186372528973588785737763711023339343246071432051939814936057636,341258444614200913996833975057638725687079334980982565,26936109643867417779956117622101799,140911798570491501165787385638741743401,29202631738440990567338624039376617921960087901540443824074635018443536508495475414826,44217594235110612588481478073161517,183443605544249166657239052229727033134,301753417108369114557421735297004181295,676071989424573681685740898527777121064588810515814022353944138583999238802475052969025447132403294469492401386198833,2297891165050778758643886167860,147921341851353255636945820275756492743952259797870197030058752398520476144189932803947264100149925685,36541956938209240966662420811063165305217582470967,121319088017330268441941222807873188454673724577592,1069699889406013868998261839675,1677031144117637729024191920768487007295292,1486409877147907927196495103754901710280510,22068044119972070678404813124015936,1211813463816743913594152600087544120942612456668467663196532303052231168880122201457421221742358867744579,4516266421989107334573065410373,2618982591947545738260058080837899010873158,3308064732114816859955184211783,364888988044835015278616128166884972360,141578684743054746360569282718940665673,32291636445128713828308099138688842,271180037271496099874524291627716712267,151202217938527772369978209947257875383120763517648240326396279377072245320073818088778997447068653389,247185130983865181223101343415879576674906311435872995964616071019691919921530334594111310,44542310872472918786137769783334735,348932491227475346269392866984326141779,212692057483963869696599885471322249044,24015393153007870083274670648596310,33103031856013376667005104130004823,285804709479109633116561196507926566744,40891863459698680045194425459808090,213360647319469169265970980660164269926,16855580609242781203358621058186436809372333642078342611310277932760692641015312585454393181247352,14318020388172696730525442357800960131483146109,177735384003760520365056612203318711447033788479850412985051879298,13634588975388199043094391367419139333993302822670820972431,3288099321908715335158465959825,1039013191181105260634821132230773124832185279835561768207905759831178760741877124223784720291,43162116570670403235581058788661158,334986226650931676194563805780498978727,212692057474060349382010565506749732777,6794624082068899688024753666735433501049681592151480514940812948936618,18724300373940276287610911576434529648476849790504126030243131539544006563350307839643701426427819,13732668690003615864693781575792508071997690160757914474413,546329209269126762632302446688593689638892361587204096438724302769,10073941889052193294468230693524212079292019567497308502436341771054141903154000147534151943729149845487228854,289791906777763158809924318839562704825,180786690857339587454879779502661605307,3307908780684068553995091122108,354246563187936337726579457820912326589,3248480403915251002112605722558,3248459852176353591022632310720,40891873363220765053469928088442817,271179793743935201531046476143653558210,571202994944293278980642411696708790618674671464666959136389853842967001395353736114364611596056045983683,33716426877897862870679871603108006657808205019389114662571730019998946420499044463300663323762931492022922175399004751009733,334986145461866094040086127722213676998,356905019179506169472387071941473015752,40891863459697646811283146866956234,2373975297808347677849115158994580443404236,2232718262727535849408630563157109845931141517226756114691159710628437965212322301204067948493,281816538674303064078691374547804264398,30830530399282434243902862874023888,3387302585072822131430645241811,27098388731364037204315770187913172,19472222506878865271443247440500697,22068687851214777970012095779477467,4679294934584251287763275574779433929471640349880792196905973389648810757610770399019283407733840855776532457,419653683948991505572175660726344636415003753787513241475781793779,15543241089980489901452817337698597046947719009641898295182454644676747106660082030591]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1672606791893935777175869392875115474089924390884535641488424015588948354682788607497825668244929794622832830847896394950256422145153591768707412059104330733453719344453718589596139549369238974746593335932361621046192548961038758267855357410501742450862336164408441688598066978860372608881271202466763429277955303603800531135996338172302086613185726478936397434848040233084716790167954538354226487247716963838839383209554567338917736710822628900210837259880831276509598780457351867386122752850703265742259548670367657264167987461269067546068123340894867615125598971175904494550725514740558713030803461181641763274660152952507704317108368103781315336848903571039379081604381028860666756718101465778024125911207975228942874907662290180144723980964168810215871035244282167487325840673006407876834041260429264472936984015221669752594007100977672301194038187494297377750451916574283833866805466957309550021578708521704902663603178249563639713916504357588342438179522132454258082497129922327452908495385659889595060595019946889620886277993772551335183933297330152410089895781809650993804551750374882349571860448614212014583621968092265389322269676428739710571327570149482461516736836134577100924401399382813479801972638074430981126704430167363146670672277716683458779746390066584222594820017183650125776044016425743737200866123112442310963717865286422143761793627728226328709509713890420930848472558953872880342916604515510662030265518507986277809588284979216486267994361973935848750156207504816569447696600813693075624715126673139118483810836948203414965427773524927845589301106264245781666030120081480902667527145023748506224850431742357486788355024785690259347014411724717495747299945257798803632603862382097594202504687786905986894870113957685528567010861499587985401912499187980243411049928143835185638519676743318111319023370698112909374341888690159253872475156719482558048988951204695127646867043045648988279589052500003974734010115801620247323584020045302452700810483944590923844945230198445560968649146227434597736094778372355504597061811843555376848726772830613490424070093965584680928469420798926472255658474558978881837035044309450206114743235337325859055752455582201233318549887764341202393194823348267381000465535120672475049320608293546054068236025651938433099888469392971427291225602038946875017193784337943607399208279967249638089002585697814536154710891849911068219329867298963527854968833218549234214478354863223480993353544519949392496962752784329838697683612069490707707538907073517617641303393277206836051931998081415421914633883165583139878422771763067571538204995646784213104018708716572434384927430215894005154314365243539822076674085626663338542717520767910434308955523194078936506353236013750656048829559525448790276650905298129347864883010966397795117237106243373879230749199368634833794648313023255541311293943734258865968104090409881208219168418558827302029176732236442530467322367856910120553183568880965128097603597987795973395123488911109056390169396357364018125208546434752800458988703583799728890875579636798101473944656441797742693671655099015281667259291443090472476433148180363360846202900098022812686400595653718342057749927003226619096014046559269571290355341726029709152294502053919466372570720346077005360519961574845531576072904742217747915627771396025447720725598621562776203590917944600557612607687598311916668574480740932395379242268895441349685257760442761211071777463524353018129232327226597189447892606801167871639335957491184234150928808549274929226007613295091941091647606861184912568066940357411549740071681226347654446052657330809078740732314026601243574880120590651722582620248531943242763145911048410778592078238479844942652621640642260096936291724329003364408060900431594281166744346305923908494421648495738)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [3248480404210452950499029424133,40891873363221060489675868712212498,3050580465614672569824460445717,51227256341429627145040974209758866749878387913514799984842776,4679294939232693221370155118658186071998311409179400373784643182050622422624187385111887887746305020369737753,26936753373896624423361109497649179,33103358709663842742498945082857500,329669233478722805394613746869342836765,329668746621658108986784820195738785822,26936109630568790988305223232165919,506646052782286946726517082553632365956100771325606827437520147064906837399586,22068687848796336359231651895089187,334986226650931673685770576361911228452,196734181541973276900448600354816366630,265859879706664532434231938141869578280,334986226591490001536878400371842357289,38944762048520955651369154930251818,6471137617292096751133777456745589411463418167251852678410321908865072,957920064979232636976705127283334183523009689149216818,40242836246230291163457577316522036,2700651025758472938690081951870983779817525,175401428183101427229613827673078337083423846733880,12163081967999850429120689927180798771620075045264288127035,2232718262727535844885502077324445962197899915324884714177453719409738166244830009738359380031,334986226591503298392764623382986364992,2285681197990637783622007253379286298592537157480579713617453653264164099581151801265830139970,112498021908509621475820009055347863115289884623480265897678918,289791906777793382988576456890967005255,289791501060241607873256039778228803657,289791906708468739755433353964437280844,4679294939232693221370652563541134938040749668932427215701534284208827825787973488758276967269643383521843277,40891804034950016671849786357061711,26611551471292030678585439728965712,13470597561009151205735280425850159129778657361,150108592576136266407791958833367726944385561897194148383665918467168552190055592251797046082214991954,303081509101033622453144798920202885203,1436888499675966891864996436651135483107625590678001749,61846441990025262051561823238542164794096663125356203369710350406073620567,300425406057157998603785636589214996568,22898170628608098219819002288643357145648624237922534031872822411332337754433195308579797125419361866460636580504632270545445354939652191,12163321420428735275814719365679841825706025424301233444960,271180036964486970131713954655714941025,285804709508816567281951479211538978914,34401432941222658986463332766324835,334986226650931676047007867593627015269,271180767418438420582623332003373389926,181245115454922399173920214842192416816550093690984,180786690857339584946068480707029899369,34401432955729621229871894677821546,285804709479109633116561196501484116075,5003631253858688590413622625655958783874126130522256408339345609390853450077205446677230560770389213881182079260059670638,343615579333458902830439810956124035183,24345959507876667890039969272317820655353758577142432752020291331925573754636215949425,27098388727738292781167619959363698,125703770752719159187607211191646153839816340674676,41945241321511058780127383565473909,10294451478153824652410739881609426910448071833911364698616053520654583942149404178494417364784991362427132022,16855482831515917148048192183525181440593637339428323282276270898432095568702129384149346786482300,42269215107799165185404467014703229,271180036964461582246708094695778293886,34401264525765547826800286557706367,1256566527289841951902392801027541484425622270085831076173609355285639766738521807518668956666540455368832,1898644362487211438880385413471983540421533491989601342964823636567498847222218109053396490369,81927092120364303596803616917326296722608952046654753932027316533234025854850371606615905684783618551528184780931,180786690887019920381739585985157634180,43243572981725786817421268131944582,4150444464392494667582623383307368984168193120791489028884398605566097033665091721,13732049106845492340141890923353330707832537940715158018192,74707121767806585708880024866989417629814829240449015921549229951336795467026936581966748129607798360735319758995,1617187315398089851679821049880717083908252,16855311717509479965515267583536171548199532379287500237821631466667988053696679016205510182869149,9913357927822900093216622420157118530937520809847913504510815836097331911516601010891423768549540,180786690857339584503274565343962732709,6309371347836717335312060380802060555901227139016220132164962760169651,197402040834368852134777561208724887736,218001829652820687655492902081750341820,896899620176666431362707861996946441581986797663126349316273739965,37683186348401461914657662673835486392550103641742690223271095380773350227845288041510468236016015925660168005582962974365899,197402040804651032914572155796490131665,2177973983284185192088931905767614252423379,80356661767205336419247791762621884832238187176470805066389717,43242859928264339102089824987945174,82525878739026990832897161549340502355022371856844496844348644783303631532710319895571635471848019635938337233112,364890610667298150696040607894729398489,13247426716993504584752901622648199924745869536,239230508998715517925364107461583177811102636120745400013229980921847757833743705783671017,448727146331043184132124818440120680461049885408763995837848576287431190485330,26936109645076196025629157068282292,610775741820827213448109161993298976997599057302962959452323052299505853589241384716801320112127865878731120017775056,3675972782854333659874442144397023079247945100509416332419681489974958141909244391,893396687033261396596393424973458930880728213010410818417657913545988210122189486294454735765396759029692496389532348446916890070272565656268545554141780479]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 74012207469336454311576455962777842959313395546691093797156746715208495146596661945241658005132098563319436214518911025580787566636272884886715742177019699916142590796614421757144742645570064197724972268955901068846390170092992905934385937361352746103846445436480785310778949035093562852679698350274486515122809788874536207055047871867077921251613090200642759509151694978078091010197004753339763371384461537724223111966057830625453896704487350343568095349352183626530167578939087072172212732031549316613422298647926314366082311419198082123514779593433904430310865256478796941647898848792339135428345165649834531235067255560609461530338143012780092999436330172683170340610197415697495027788950603372038442955247050027889166142577160084135745642841188155891731612136729553691027926928025124230847369804747247163274888556776446416867208319466253531693973202317507705048792832186349359323893946284682522982217069122033533734699752127166459887073460550154877817003798931473596713732034939984822324962530076608277544629828094710256576440641303290567781247782887496911129822230300670000936274713563809862105333287901809813880514196266097293216846509429173813441513683263889090887769407139642250118235077832219706350858110227125856564629260134451714206424632908707981013106188080129695422268069963514868718558627884412048367050119186517746428541643909931096310262705435620558678144487309431027511149704436826526968848961016073057294792419198629996525664108926299639150494550367769221696939105353437229472597435765807718622002295363705299563211670143205647881240460724377225590472153441356115039966982575520460259341402961650942725240959681822328803811985503831071129807850215518475774255338843940735758195188057686718254682617335041996960099340238666272043581953252151050967745628757170700168299346015518060839897507433797011048601690688212857056060555786862641684573396340711526044076613261777791526036781561556374111793361520446706757177895993057073749500433863118158922555172695930617690404622810628319453914194334935642558915325494657250420230484701675777802423003156421632049217484769807492336018552780255273976719588031698889923107068312575603898412411578371658096466780882081266141869425652322171486108211446631927039502382035625356228158402863107514420558536541377627382763502018506629461411798644499672738644163390351684587900443724889090564192249683408840991780635093335659192077727427821667946152816805468307617301535405356495732177352104802882984975799401473068507858515549011912364841967382208443388353792622133956322632823617595620984131754184558535600940303832676228316515718101820297654804975593269717126992063120483571446805525980072415855004962604970741499918916626461163636316714768459788478006103883642025252156195726269882039682956951860411193277679986385716541454164492704692014522495021763794714921562010772120546894185126657799272489177615550868371846504463180840955055266337840179730188074344254139770869186371198170444188472626079429300271017769810661784909902132563234962335212737351059277754790152629193552087800992106597926634947982651418627259630948)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [9101267782164025507094102531571671023929105062826915971224354593206074964259536927926752948970590104843295709,5449923915134967991215874154414431013561842132389660537668227225722813975996084264299153240976429833965902834,36997502145960387247928571922226163,36997581385003233888797828038532084,303088081007837899793567166108914686965,2482897559616049607891733890010987309997048,334986226591504509679785460852628134905,12358933102229655988379709839733783570944153363902602779647]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 341279377171217903119653558283260775390425059760519345222442246516756670148715866722297058435313602960867909973243201906608386948995868989955758654175900041963040355364271772210126362996116732383726850634898255530082700708868014923202390170055942659892546632640210398813747931549236815227985518467664758475649920855227388252932355867363505453931214280892714569900744418257012801962913896447327487045748407215011986966307026012440440533820402138299709242989895630046288526119233687739676393821946647940934310349970692815852992701793746928070537914703772636413902916196130525475826036404569949677893844843460473780318363851371274886812904978609783429249077909781377783580579529099113831633825635340278812104779732751620560421888960016009263745762726774543397607761929613064055276144395250391535227759084102376398641078745683679407487227565103630041786258323282383329062945545825677149477428259054962773380783502244011766135360382810872744389556198917735545903726540252086104772168256471394045359930719775575119276878900368824299790497615794293475469238123328167754080607212015519294416725038666379527138937243077416132386659294501067901315135233838222092182011460773849346501979533245388144833102833955767047547351521617512990374610475775294895473228120090590600794358545625140902537099715425379817630429896086176828481715607150105513110716210766375494965477198197223336810910158423134274683875839501857609369112870886096833312893267500238167145186432359378932012176219278499882454303668481598434613204973838232242274894401346731606274418669391073530784049492872642129431131317950725708005185217586678162009564055510281256407987269031248438194294301361184526418092906042215064944891502093031620049266772585529988427105691618371018214444982448263540613773814514505809308172622163676510138547517636983663465723566456180888985767944975559151052339029914825123105680519299661776839725512063609694276516115379816547235752713839917421788772832497457649698440718966328360793675342382113616817806504039222072534551057283660475950656962536359062843234208976232263908517489834624210731294042225105379475191496146553653048551869897145870343581808921727687284483008948504885001534453865373310151227800077007252342435377369127906092200223044751387809863130703532161638888463361307122457850597719760529754316385955254368881426732295667796253748849366449407682399593173693830988235116512175475147299728881185865068135316931121514788481247520165974987728374733500946806620521642188537677655944550450443326738294149067033010827887843848638877673526452661618296375525604610753916766145725375442374816445456362281719332643196955445316903508079648310382857403284598629277709331808759863894759534156420863362899442443454650130113852720155595151545116449546105989115864372234724)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [303084186705946492017247991068830637092,334986145461862468295626939762938223875,74707121767806585708880032327687948120443734833477128200318136032739959611310679572647920654508998235951998606597,22068776980479164906611444632034566,3308045391662868248526655528199,5051103673118609405130481048842,353595011656118440685056017081438379275,84329412658685871387306943995576643621477138318169848549908854794136503685739742860252355630428970883745824906511,153389468663310785144283182052958638804916551730298392823507544167245191734444031725508572195517373712,1484751216484646309053753141372181425455228160123084051,2700650360657697224210527417536525614095638,3367464108536527704703445376281,348267877170094058631378020885573541147,289791906470745565996116862691509181726,2572472061417274668739408456663573178749346614627812838500729518245001766800641576643797235817594125196885460610665520415,2572472061417274668739408456663573178749346614627812838500729518122342259693019308635405664630770703886021354867851894048,2572472061417274668739408456663573178749346614627812838500729518245001766800641576643797235817594125492195515170497338657,314022468434725911711353571370065085296551100418434184387296083770141817236406442461401000047492818849355668417256738,2572472061417274668739408456663573178749346614627812838500729518245001766800641576638480080405921509850634132318232616227,314022468434725911711353571370065085296551100418434184387296083755168732872683020409449588157240248300038309690842404,38332820853848377894452340255134898107489148000297141648839853974019620711997438852486876933034800941115906301221,38332820853848377894452340255134898107489148000297141648839853975847389799366020808246778702666915933671659773222,2572472061417274668739408456663573178749346614627812838500729518245001766800641620205921727678749570232050248826805656871,1674865130926685626718357245235981516342048067022713983764446247300068327679593590073085211399963482104160545006240577039428707523880,21073691127130314086313234076987991480314647467031042772997976214869247921864579909233216830404290785450809903713554970811689,314022468434725911711353571370065085296551100418434184387296083770141817236406442461401000047492819011505048896249130,314022468434725911711353571370065085296551100418434184387296083755168732872683019079734794729958337264045558948011307,2572472061417274668739408456663573178749346614627812838500729518122342259693376169564560552305754099868182532304186481964,2572472061417274668739408456663573178749346614627812838500729518122342259693019308635405664630770702557819752762939907373,314022468434725911711353571370065085296551100418434184387296083770141817236406442461157611132247375454761020358237486,2572472061417274668739408456663573178749346614627812838500729518245001766800641620205922376715856887085503815142068034863,2572472061417274668739408456663573178749346614627812838500729518245001766800641620205922295586218472183674214173710064944,314022468434725911711353571370065085296551100418434184387296083770141817236406447779043149932887475451956227079249201,2572472061417274668739408456663573178749346614627812838500729518122342259693019308634741050632875826769728619974987193650,314022468434725911711353571370065085296551100418434184387296083770141817236406447779043229165886430864499892272864563,2572472061417274668739408456663573178749346626388609496279832298031845742407238846255615858588233007060992979120808893748,2572472061417274668739408456663573178749346614627812838500729518245001766800641576643797235817594123868683858505753533749,13720495152551408654076782552973160581874057765050072954998343657882159750224258033805950304450712444206442015966959550363539553694883126,2572472061417274668739408456663573178749346614627812838500729518245001766800641620205922133346753520040025143852597878071,2572472061417274668739408456663573178749346614627812838500729518220481838146787354910063683383189178258985634655727885624,2572472061417274668739408456663573178749346614627812838500729518245001766800641598427850893805510622518378382388988321081,2572472061417274668739408456663573178749346614627812838500729518245001766800641576641803393823916750059328147916138323258,200727545010089185166370624409654500667,212692057483963869696599878874252483900,4199393669582826097960979569982,334985658654325047818636385176176565567,221990000487332983556174780021484920128,38332820853848377894452340255134898107489148000297141648839853974019620712002756738104910570467059350881859378498,148112887547411795972980754703655199046873712032893758155765423578,2923872924840597328651607569360796778831323,334986145461866096400999148781347544540,329669233399480131637884917059992165854,42837360299877385333459056964804063,571203542558079628563707176672442229203718128436009115196332852189404942616163279384559367569968552058338,2700651025758472938690081447459029421301219,18290428007267870040822451089196677658646361147834902963251230567892902789144938222710735358041572,153395109028533882728388576806373562386382817795325400363629884895401465976271455320698874784720002537,112497825749082582939114511650876170894565322913915353217637867,40891863459700450932625502382071276,27586176758401172406582488152710638,2750775372360517286563932133111179506831921588998328390804203928918805353384125789120362341822726550760749593429053854272489621200372,271180036964486971459933571157525798389,5084119701865956581674634494814808735625391584237438358319015033766034054531606600284985788616466473451660522296805072377,289791906470754029510015992413751483898,40891873363220765035453339414568443,2744202514560108774670660899529955756219900,455979503454699795245110543359549452870561509420738133948466324150266733796863]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 208427528367191272161669485062965557172417825829936049930395498797379989287529610192567259377742709995677782227391022036560511740575291781700901709633476155839721090232911203837954611116763963665705587589769311622633988183022942772575419801387354256470686426609321910072724326673499682003375875383749360540440268994317010423346015952764568732635878468291026222526332841589884781787253760712424576417904537514066574049962686663473099968698055323575828326608655564518137425403432720167758861521162294027548527248853217351130566575372449388806318475153908462077691089555165652512404608465421827623072315021830635260658691737023234363163450231794006683292209427777249601669617341819089210494253682908506836928748546396470823060834597419570031106717105066094429825857297249616074475115507562322730302901327043124938771625410598787282664039910057463651236317271935509813456461107269637079146910167785276739992164413492239867445828305259386933634571706239713098219683371293431313387938077295982820957659395119021892628031410970625813419286930478982291655141950454258405916005140690591309588451077433674785236411175309447753026304304915843078734954371794769918801336679223212881257541101207530553366333319968086456923317887514545078304553770653242398390738017087106954042646090467450032690455235739866159257958868997961803438177667234683794851633023421464373039517724882816529885886133869460435180855795818228287666474063223243731955966301684264636237581351893450033374156758789406142780876791960985929957184838431034488261571102628360493664168135325868571883085999423813932861520777122142027401307167578783037417107973208329474935573045457634217571737581948984025333484537747392049009430756533442416404515048921782261576116982527245034834425432255098969676102099642778151154216051400099772589886377466245320483507705419713386644712992579850191553186854013408780461915748406743413580771273364497585111970168601309485988472811521657465819212314516603082107311533971665901194822428300347336838598794962056203965079441472146094083816453061672037822042452696712284249199443793877098266296923217150513843223233007085906771922544987443974418005831312547391774946841928846976698459633906976019032151612649372413107819203673571437158094326766495363878121743092855931937463884527275266561247449563117013545393729580329255513369790720527375331481440274872061635790353325627016700970344241420419573772858889501951003528546486119747551884565884121057381339876431798021314524384902682846590497729111278550619283169340971538128001583939156195965792968942482279204366042949427757892659362269133211335408852387831052428874616960077717821980975047894711368197260154025359259918560719044302270487540126080774649026542904011707566371398414172532032965080388570725790569861339799660104401498445357480612564183730010513716271594003558737364181299582923543442178054488424566776767526444390889554915582583134096120459500515849930997369571531041965086690597870232764177426652486869260208141068759830154598356137276211530417322887376073861501365125158885283756052736978024966028957186736784348)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [101247788698507841154367541994595316036013583491739690013040131,265862475855098635551324653110103121412,10074067314757755316701607691070435912825765767417980845619795169513480807462015248344996656190102580294491653,181446518226377461109133404569010806280,2743954517935775102421125473824570181560608955982904060690226913040506437109852128078958680181204256714545076424186895881,54839703463099742184117926415514785609537552906651333455617553,314022468434725911711353571370065085296551100418434184387296083770141817236406442461401000047491195373736600275099155,40891873363220617479515155763830292,271180767418438420582497224612979154453,8511587902073826244657612227360147085842637122041720760045607810002746803037344223024102696721943,2971918885238851060795894686562233966717966328160539998137192137686390921995132440,492563410275784838531382518781678066473219432533898889899391440509638894807488154364850526464816909206637718559366681,334955385490206921682266293191475852241285272947131843345974964970764945936261246103388510764307160333566525604732442,492563410275784838531382518781678066473227574717340074484241942745766796524590915583637303069178094400206265986948635,40888108580347524619417272118100079619297518670304180095944209591157830314485015393400792894729319274616822275612,40888108580347524619417272118100079619297518670304180095944209591157830314485015393400792894729409366403263340061,314022468434725911711353571370065085296551101854078307651346716068340544727446148224562482737821411994750119521132062,40888108580347524619417272118100079619297518670304180095944209591157830314485015393400792894729319290012669419039,1747805223165612392653747998189517231201825,40888108580347524619417272118100079619297518670304180095944209591157830314485015393480042817908336690931358080546,329669233478722801114410671000509652515,5159836853800137316764074810916,22478475410929869639033859881570878927344508567411950065174338871627828732804274097856921099622837355389295915259940382547493,4035079456979229397249085593859506720730835143505456743531157519294840382225906805236711155019689688138148199273234275878,33055370911573847222264509184897079056227001495596701643034208927753195739034663420625108082427595352666910850353657727262247,4035079456979229397249085593859506720730835143505456743534449331878504923805354514582872026610956420970912250396349144616,22478475410929869639033859881570878927344508567411950065174338871627828732804274097856921099622837349343338579555893383372329,2743954517935775102421125473824570181560608955982904060690226913040506437109852128078958680210919654098704562869525126699,4035079456979229397249085593859506720670126748765586151252800596057995021126927518133188368057791013801016614332905135660,4035079456979229397249085560521380408374737197038340846054161935323033847103660507832591383851521794823624001014089227821,334955385490206921682266293191475852241285272947131843345974964970764945936261246102739305297143635812617735364517422,2743954517935775102421125473824570181560608955982904060690226913040506437109852128078958680201016133046389614941225197103,22478475410929869639033859881570878927344508567411950065174338871627828732804274097856926417914044170857765340391171980107312,2743954517935775102421125473824570181560608955982904060690226913040506437109852128073640388994200664576964483709359201841,2743954517935775102421125473824570181560608955982904060690226913040506437109852128078958680201016133784421520671405874738,4035079456979229397249085059826077611484417374502946053607263218046712148188565078801650778568914576208648962471809359411,40891863459700450932555125316394549,289791906470745566143690815281185594934,492563410275784838531382518781678066473227574717340074485648013534493413015690132414435820346385022019766209717837367,4035079456979229397249085593859506720730835143505456743534449331878504923805354514582872026610956420970912250396349144632,2743954517935775102421125473824570181560608955982904060690226913040506437109852128078958680210919653360672661538464702010,571202995511803371749286513508079354491981373190844766202370528095220667456236233695030568131718267969083,26611551471291587848570910898626109,33103031852387927499872723498966590,200727545010089185018760643022959124031,18290432084325219181797371073424539859594471052285643825491285087253253872514273684378164871470656,1674865130926685626718357245235981516342048067022713983764446247300068328884797123267327918023767944135622404405408860063073585700417,4460688102808745235149595802857950492928089666,571202994944366612275790475436942618343706097397557641223873704791110606669732075644112243564554499825219,46359122283477600276171804759123382497775132369096880443130656216124657184627308557737967210746777529247679525734705516355140,41657524977319447509379147341180510025884494831173,3044662113743162328773543565046111299526912058961108960412498031467439182802747377966501969814143655003008469096451944885974676381254,18173175325102370145812852610262324154325883048082215344191414915317842438417315487230454271301715598400749619300109311661474879549578824,1664287923620950975713233509933789797460869917592788555,1676260545033900396875156731832351840745925584327810636,8511587905556242344351347922423632048676539264750845368315281143994880735280397688904700074040910,13731926387110321368124134350590634615138937980970755169871,148868156119957511034399893763005295324267722154778015815151458695449457681530725682781730868932785623511839614450562571193785277189539864144,829421885018176231448334187833250445959690543246081858101511462481,829421885018197189747188922313823216351112902923654479088160874066,620619930377353003438787494655221045772672584250674645331024850516953029679601740109959909670475908442403842383322707,66690577303360200516638482261790904947753847081882024176361044,610794830793296947071975418170893406234634537417267627970508824716579860075799606606101183258694082605064073013272149,4679299420635788317202344779211688980417511448246519460182413750776963650771154989313883411821069197543317080,4035079456979229397249085059826077114161247665483054082349046698348939904351600566160645120917487404476392007206126591577,40989505145684306321699772375620484735289581901360729143230726114928310992181999856089037916270415254937965853349003892203098,181247613132940117219784655344673245799795559669339,2648463604698016819374578202661668431648409930377264733788,1676351158135453029134208657396451941024630504339283549,109421937163313611166342910954178729697021588530266657923574013835574254833678227630192791156664542536123803264364517445452892852614068280932,4035079456979229397249085593859506720730835143505456743531157318427584849852122362491449612374364372862773976424129863270,21073691127130314086313234076987991480314647467031042772997976213463054473630855795822430148237853057831637291667776484777575,41944716373270625256885196192718440,70652711623880310126858236285452503602873850772516521644083414179066694570432625497788206710824187021533010894444,166626084729669667230207910864066079616867043319405,2572472061417274668739408456663573178749346614627812838500729518245001766800641620205922376814896926374334553417041682030,34401432943640362997688000956505711,397747368002151592428150385,212692057483963869696599867879135682164,1674865130926685626718357245235981516342048067022713983764446247300068328884797123267327918023767944135622391105896606658057130319477,38332820853850018399379971237561001701139546768016884593789874204127024107179416317314911484906690118108707921526,281816538684193284142797183596667248247,334986226591503298244632217834930052728,2814864261346811340001456716493312160276089,343611360027686931152521571837562429050,42269779647145509667787327188377334,334955385490206921682266293191475852241285272947131843345974964970764945936261246102739305297142897780703208285511494,2528945550636690764891958526815657347445359068789652186552443556644386286576906155685155378998260876630712961058589720057470410399594,913926319481733562084050723913314274422146877472144684774950412033038578829055173371220883322543832571756,48253138119926266089334011933995552604228786289679902874390029879299349104086662337839158936494887390538193018869,610769579245085533233317855743700180444842678968606847778857231291500350607927704781751686658258494532509679496896504,16555207432316403341624587047519993262749844184633354191932777999827987918705182612203798342836223]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 335459012846092368336562352352057688902860451507027901421573041151663862188972444568452059401480725431709683786913163466659843514362662358495144723807685803584582375464388167900651483132702505712063883196101461735862496544730775374379661649890962066323059417349461641756255811367389218036381587254037852380279409343408014294180160423751806205372211865024367929247840042169933800162691205026342656896651696591603981855078733019772573007656935387066527870902287903071867806609683446125666285806125907352501861638573908417331403623586309450389331564253727459895960936857196316875191086088369806047977134115564596745238960717992256315027439137572143841628850480266614305090871645951077453606743667927570162120768347631943528684465751959368192279046042232978556077962998291038208353091593527106939885621268204145699705959695285370190133767507664952935173958461635970354561634208233355350466736260835628199382792152806794712088640461798561378887863070742635116005939700388569943034273635155103834098811404177900759031996006224362036687048658570796043811520286518388512062984124915949774656996705044804634951542795938552656831009924274592265176559970175034743223748481043115990620865790148716312496883812332619650818686698415036209583884269890249020424199479665534627899956025940946988225598221167652166308343880007199109981201169501733920368646532273367657072433045453919284289920037489669980122449451952897737838980551680619055624051780054212903234841326744980140611350652045248236847478161708199602492989239350847091926304876761240229639004734617557450827306632082952048871898292385548031298889858798002884592753356714519753826813613878113456441410632320111306807461519116802145274885014173331132358502344887000235056202279843873350402190720883495350514675502192852186254603746296374603523052317110988253231963287370871917943263946389305780899673187546069114743118478452650389433273081757026389167320685887657412487909433196420124681422687612084476984198991167384386368808004859363382681357097186215567426062552055230639956643348032431448408898329831515022717078467256673363443471411933162969561612862927390775934237429311851707847631880215067599684831864096416907236762653182996576919985741211677309224840725491660448825262185626819440461249054908288171045148653326961642043319155729049441169960279075250831810666841218890328108336769186568319247425900838095038661678005782550994291209060729382290020888008405794315921254155270167736790385904419947469589319242871324056158309640707048969449794635945452661151977967923937860636295750409536683540246032353350929803285821849741093204041305899235514960811149828931310290246091566455422775466206443137388511819067095831124146218591935906700603254623341559948912286447686608650354755110012178561952096054800015381465382561005747885197504848241871535972054073488757386197324636077404249821227171210620551281890736585638883525115301151660247856562195907963132440502243972802303648906022137998807414105347980545837898086110340286578021841001328414768998184246932276211968864670388622731305193233542462847516745326447752324597676175786997172412250829171936117053159767156733536791718688557597014042757082391707978556757043598081)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [30830530399283614961624373072928781,10293792991558385269987385765436078560378057871580658121653766669201204689243274564500976318641211971513884686,719027789234016323418597694428071647433396025829456744038616252380649084190935796813602485153037681795087,3000299398637229291020288938102059791102936419331349004596778670100439617801102955291897767497745152135409759258646283004257755045911,26936109630568790988305232090538008,18724569265673577577358974671395246043907999511733660343490008286186265615647944238285802314309661,303082807254484881892779219302358294558,26936109645076196025618161952006175,42269215117471162128214846781693988,1131140821727913444065443261452698084530698935769350464572046817912837742221850927217924873457125006155815,251167723674219567407121221400750969322414334617041751962750192734883836593622520039907375,153399281147105149603506723875214939016892841728330200406865359193225126277580721561689132231155949620,21073670943454443884210296847317400530067944990618622117529382469783910411627864060832718556740656485838232747093412476788796,2024940593019823584481411556423037571092555065326393983928900209189997884549797152692716183726,48253138119926265622078683269692223058727511289359401031476868198436696736801568576606937387393223288638339653844,13732644768510191430915183092472705230320383196804416971104,48253138119926265622078683269692223058727511289359401031476868198436696736801568576606937387393223301835700412789,3238213283663347449659954553872582262998858025838297210943654247012048951466230805803365334371724008699684323282701623807]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1228384321844494687351685760967227375325329906058078143905436211594608272968794669979507108247601783349671945561716962868125480626637949115913815796797665906144258284521229111720507697604080255902847125524398257177503655391914989961056583021453939141615870543946943192963203533457069541195046923980607529128846203274077755431613917733949742880638372972757302525043358985275009923914365508887608479942975797257945244624689900193630216460653555782142771777756814723272614860627882168503071250010083172117636158476793724031148091686498847213039713335761308116104117668112777729749677967798393021126180151942463938434832685377666197090708633703297690578200171001543591182399201727187230893854646519145122861018418457171146098279346039888556411906498929430369088422320324475196405459369552373429365742951629114371759056052249547512699020041574439345307055631561525580139190560446189624754977343257620252133998487763651751805483565743978977856853744602894163348269297362572147353799931872492258606554826249454342229446551127278935887835281907612155403759746799679000120294412098196518089610227705428238510744856174097544314720517593766126420455785243313218632847527532839871092715616300777691282571882029598656932285661711465991031969523406758301627977658910191384529183661559238895943961896706803048044029134662979954440705055049212709069792739548506491427101671957447345281415862093024313921827106073166843193163302325134094611847494940963087495317829519572873053385354832947172767674182577293673087067310994527141413875755762932112870729817397830540848511008982322214808266390573314334050513769654150702758021069669348891598324899321803035185411536980890127972851415754155868181318235290359377639165372693197346890950338652272685914153576068202303007930636075054970390982586448825530261812932027521715737184862361617603725727617064864792188629391830574615347473112240179677133340124115493778398086066843059352718582818740800610200890182755231401216787179556620011247335160118921069929322650038345630507055904984512715773226473443308577761629233641689297677586755453567285580373284775895709754850599963540588739822401116028786192287062304953124229208903901316744937270066534778118592694243471780286304703366936466771009133465021620484183993577254359018202503172373693997985019726722167131002615214481594257863225623435629761156726293516493376305821919609044525531501244954301604918267310233966360992833443741627669573944014111598170598649053930445603633097394851580439155631316207546245286501278549152280996369173677307687485968337848708922833455645298276536110736367211375215995968588183052195703142096734268544602144792045122466840194498517418163862628164549458005340841943511760445026899819928198447797223125943048676078504763472921500806861281258063781910732148536123146419298778510375083345034787559279014946312686404)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [87771946927980508229809280727988953980725744520276345512656037254409539225773116163143467948816048862,314022468434725911711353571370065085296551100418434184387296083770141817236406447779043248972927059430584287974499039,138078713589839151968856838673961973744272136971444473065485165270843350085855804793316558895115051748,7780284251459033845935591606885675858709000854762414740540296334530110981643985997952925185640810332560990960,5003514279152793044303187465497069400888656250473558824732403851763991450203826305797654691413504332307278730284766765814,397742645635668722782937850,346270140607149572258312223732376183549,2572472061417274668739408456663573178749346614627812838500729518245001766800641620205921646549111155330220647858984559358,397742645509565734193308418,42513168562388296929422340031816453,43893491649858896056794203632902920,397747367876048603838522124,26694136973138362909997292354872079,3318908592353563343086701226965865794204332511417535858468928410395260009199584037702806912110084077139695227164237603606,26692542433822621910448136922899230,84332220559478438674219578994832917141535067541956293673686001582056325484425072792324713812280452251004862735136,38332820853852205650104754249485433500678034044020212884442182946870189264842248422917278617121689682429398328102,5084209587692628820476697763866713478601415959068572653141153214801729823736069185409539162509317670450467305241184412478,671445810660889723659896255665334687742463882614445397176679670592,2024977395303746190778605426118720991470692945044130658527970798737922310326171287877671723893,49455591922306468234758097335187588517618406026805663643803401205793689060428701330656345408012903940195304448888,22579252463403950107544032416791560501166637679150637687434409604117617785728846571007380185279051326271922721474289381658738970687808389,2572472061417274668739408456663573178749346614627812838500729518245001766800641576643797154687955709261876039937486332806,405140209027534587779138333369856725136329982171591996570037462677861900783031921301386016774672843525639910744761302,314022468434757268685658183484898115198173493271613981411226223511738696843606329134784064774826911341259140081230829,331732923325244727924277513404881134502463766577387422209137512642625930175956830904346747818742119582842732748379768153391532433571320019180833599260081697491989406719]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1752205990291387811460435937016237659405545266757201538742921991703924803206213591109590043168166997866001167999237814612288418251048841693340322980339290114769635387371679279076744983227475756609345550116142538897045972230889907075814939403729107856191034561817344225793255575808161831377038404505249472685586767308557366991826601635570947930569644690950641527332903348515076607224704937444751202477967178263984966692148744584757545177372417285790731889884924154483881437580583775384710804920617521502062127312573255386781471184880797693852778922974235199803550338183002937655314209389505189000620022516721286201239231530198227209309270599530704103867079779457355420262596205796359819357610933191349156914557467905936916181682490422204278884996192821637676632915780309116192453389698178554710668299163714754868365742771143980231067529963747306382649216809730906545094470691899669844450012977095906467568442972568233108382648683335468717751229191553024657749075603909068022008392615426256189034810060670739396893464466459215014642926639971740726152232865565364202858981425657235541218283868273796440796703385810234166105464045424687286448323303706760068361587562324820357386225224183563908452047701111822649364248094244992616038960583603273484089173428098516768660753263444703690725847120714711926798500403473454995515733060937208694410094799135087878480061483856214720987930684299753942347019767186481247273364308067155447718647463381270356453155251169035354681262981210091440345463868097545194468986323803421041957929453806711765483309618047261911336666511589359167904162904471286766672960640366127423837556085468841671965628652673579073208067551810818978272580954572097177884591746916514297402839388561005739310483443686561479428375439321722618568591611751286501241540111774492653739062289577357435592496042492976433828706867800908871400985699562838561581606450416609128609447863619710015289299958223789161233990043299332575220328384794817231548506757044994897602738653509618822851790976794200771993530226552785613636794230243042120607294428421478503104286450871743170799512171529807645861056279090288526208525475854417250214095348192938238753473270937684153602503468760038598756292581764607244751177289382311252059097152709827539956010033361993313233552280185732799567203756871136827048263443537022230204912520965876801061398284714322717369751579272384406365082684566619744560805643908159493028609410734718877180407652373161300387438543606924451595953368315039585535768804687225471894937785138782038343458049280250276809244499552153895051280855571884764018594279475804858581451576832540838999713438949056214716093010460471297977581182229422910819773939837804818164371149711177973851084696277741512620378954697750412193913229056093726748348866678753559960755084168349029686391175399176577123805518316783480127819849568781137)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [40242766921588976751982916153123986,329669314608361218967845431165408781469,2700651025271695108202441393321888502424735,204621336309722945621448038459299403909772506571946,157130338400843564443795387540773098955725361030326,763345604306869719209372315730999393046369178603660480,153399414377403160812773404272000060389863813871628275491869309401142232637906231924307514817676485998,93181479602308454806548370797077446473870369793510,89959197652763520154181782955106575346078913951169557949081807860819492224972492086366981125839103463,4035079456979229419647080395755490623354904017780887320672725834835660525558675224515489351189288831900422726309367621096,43567457720965612307584063237170666,571202994944346242910673588574266458388766068595716435859556264871361401111853796372358357758139253401070,402582038136814802204468721,7358114763091327436123909123555209604543245604332277934349021106600241868030442552211221364297089352507074035,287724612988427764111095806565046920398642946514179633686184986254620052854489733454672473051009986145127440870587428074642580981,2466248599035781614866368931322,2750661649497422018762929030538172453221338584796409231157502577348112177133646484506668590822520501053778828551171563620514213766655]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 820266745574247928989787237236068614808303446273575949067126076098424422196312191022772132851229507968023728474236756495554203964628872186567948522936350280624512380639871959578460949596050231796924774204829055100913009536352198570995591823962703066438345688327665554319715848756612952431058857305234368146946027093125597264091277157576400982417725420670273065295674491389781769635515787797149729648167999070242758441362507561917682502209942824508750031295614774754937658465886174708264231738450418728669727951094657608282380634744625758651168390793377955855575007175616469012506004030998330402003202014919683423851403530091065972494865789541384802999218304052266482156122274814362980796672862454966812562161034299450295967063690462159292956822986266054477917000837370460238123778295278003881916032224268115403906071136580115869778439008638322347234410671892414230410096934704682163990136365348617138418147475943259152218477512321073229520549617712581776003532718838046953456458053037538647952838782326761359644471738778399614450339771144306531865265262415112923111121264651799823406903761529165714578778306430283103660264598588460750058738150330045800367912753322559941132064382684020477241742786222210065588397246166049753146036605649420297426052693676752232423938929823813009726609746843043349940213742527355249453338061179868213908579426176643200717154250260520647475268088671587017591404671221231362262202802901691127285939850617478298315068361345485738981581424794251202354069916092149759656276866148247255887428211760279088739457975720737998936295419803529990010307453061193640776528915207706828657245879027751906851936393355156100147171597040255661464700280209865202655816492708133002600595996411518276489976303738749290869482467248065592563854662336096699832195121494074138593966265902708708559773323793752407828652774755773753372582778938990024943975287950985729551824696684939422968029320272479533893855430395065176138247076527771902705149138394281651751725036227119205705795540257997846440737134424358567654442876999804638829741462246951668933164308036409547602532993531273986312797293313798946297135215177833543319427563709691549374176878212128429310937495131101386574470653478721194238476437835612658730612452751897047101950756823880286654402130175228713641049141724873414719378210985724304506517854587312622420629382622393705871548869591178582053562249600964679476921006874457350427863681247736330023581248690139566414215785144062215515796687121593399666873285427033396534880199319890181332586618581547566112320615808095834469226052988374305938143632582308867121646950735615802295141352344637234698579683694172451214485295502771635021735355220419658695159177777960930365056661232804599456912048341705333798416267825605094139855162106617593850484593581005545828779355057878865340887982005513528144560816624025773214514877881558275479702628269345759201071634320168)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [492563410275784838531382518781678066495463274353693450137277160227313517682867403111089028608326009701894380671051289,1959755441777120022485472244024692262797805669890294922603920614559206057724609983982198072939,30831689114788491701978873265038956,27098388731364037204315770993223277,6471137617292096751133777456745589411463160673301549999291447904609903,314022468434725911711353571370065085296551100418474627598908722322217497082106956087333676745188668975865701670692464,314022468434725911711353571370065085296551100418434184387296083755168732872683025062315570008658246627359369115838065,2572472061417274668739408456663573178749346614627812838500729518245001770089377154244561827759748941990714877304037811826,2572472061417274668739408456663573178749346614627812838500729518245001770089154141346729098249269034151514957966806722163,4714342874379803979978128139892,2572472061417274668739408456663573178749346614627812838500729518245001770089154141346729098249272663880777132614923429493,2572472061417274668739408456663573178749346614627812838500729518122369199187949355053222704941357183146631459606368462454,2572472061417274668739408456663573178749346614627812838500729518245001767166106254302831759725293350259997398229384799863,2572472061417274668739408456663573178749346614627812838500729518245001770089109528964637596132663015692563437541249885816,5406899704712899585503792119952676176963118054836605164173580323889814905524185955533882598124727620763373573970323416697,5366552050367791638790418382890129116426716401823648546785601271443867286430172811867794389479725467147187586908249237114,651402747755000082855882333995754250613331928962882212371169065192911107655775260358145429840031072661067415718831739,646477496980450772954347453983236298887696961554074031537675528517380392434338109031718646558170458205966587220043388,656327998529549392757417214008272202338966896371690393204662601868441822877212411684572213121891687116168244217620093,636626995431352153151277693958200395436427026736457669870688455166318961991463806378865079994449229295764930222466686,38332820853848377894452340255134898107489148000297141648839853975847389842927481822162697834971866017742006101631,2572472061417274668739408456663573178749346614627812838500729518195964909955883841841011056909661780477441581251148490368,362850896945218137329230356862175831995857822557974278184222474348997539529035300942654198371481596767951021353990195400700700289,38332820853848377894452340255134898107489148000297141648839853974019620711997439582732855663155290948882665678466,21073691127130314086313234076987991480314647467031042772997976213463054497577195372658715596376865390368329108911960216413827,2572472061417274668739408456663573178749346614627812838500729518245001768993027913348551909596505409614302693224857314948,5376638963954068625468761817155765881560816815076887701132596034506275413010124120089451708297200373292186537036714452613,1414231471828594958295679087072752649885594354072930733231304057917112415486592197468066322229666814549593617506333134567166164706950,5376638963954068625468761817155765881560816815076887701132596034506275413010124076520016137871341126815569746507388266119,314022468434725911711353571370065085296551100418434184387296083755168732872683025061747583307964789580847308624471688,7692765909952426011489184908684237740459986821751000056010149926320536045841142473290410510332776111005715978198424513588420173894967121404512806537,38332820853848377894452340255134898107489148000302078564319912392848815561780634287935261270641914770721817601674,4679299420635788317193889191300646741636858886755423957490550681983234935619882438653574899341401023372699275,21073691127130314086313234076987991480314647467031042772997976212458497516611102185667544087139516376764666617195714779915916,5336291309608960678755388080093218821024415162063931083744616982060327793916110932853927929226338973199383759445314086541,38332820853848377894452340255134898107489148000297141648839853974019888331836833952200159220218706712629176542862,2572472061417274668739408456663573178749346614627812838500729518245001769723778732014003368648806045294340904510505985679,314022468434725911711353571370065085296551100418434184387296083770141817593229262650379816980679055800633263380342416,314022468434725911711353571370065085296551100418434184387296083755168732872683023732681836896359144013039324843058833,21073691127130314086313234076987991480314647467031042772997976213061319962566108226969606067762954789313344801323042910348946,172635677713451532995078013558685626206737592049918302396399421132460011656078149104988521161847080427647378935574145912210040467,646477496980450772954347453983236298887696961554074031537675528523371454359347660277405627433194274363824559955748500,172635677713451532995078013558685626206737592049918302396399421137398534491001654741905920640646752712058482144128279820630075029,38332820853848377894452340255134898107489148000297141648839853974019977567486064851696408773562414015329750591127,38332820853848377894452340255134898107489148000300433059762591186806660592598076937351045534492576937911712327320,175401428183083481921464366653289968014589962921625,2572472061417274668739408456663573178749346614627812838500729518245001769723778732014003368648806043228269524062170097306,24957435293893301885103542286693774407238484427671342846221420873702590597939448405315397948380827071302134756149345269163675,2572472061417274668739408456663573178749346614627812838500729518245001769723778732014003368678540785343878118654437598876,79967857157704109531498229248674647754828876284117229980015773644965849747904322396092399695222368064636683658909,5295943655263852732042014343030671760488013509050974466356637929614380174822097832757275290937862960050912377408394995358,2572472061417274668739408456663573178749346614627812838500729518245001768993027913348551909546963626870128014234203825823,2572472061417274668739408456663573178749346614627812838500729518245001769723734119631911460705739750375536306589146392224,636626995431352153151277693958200395436427026736457669870688455166320059054442891594688501013210919893079485271090849,11585384217219849898358203081299989707862788948565448566630842842456984920830601768999210157203815661588042957107458409068137566447969954,172635677713451532995078013558685626206737592049918302396399421132457802067212469908305059781109441578596308360807683048800888483,38332820853848377894452340255134898107489148000302078564319912392848815561780634288024402625467477007493243184804,6110451516540108586559790572261432052511252849270125501304652811466247764309567889023318584164033249136453285,131516961415480665900610036448006096453724278646779887664082878259552773609319865898036188405010278057,200601448510939502514654118261598552933258296927915,7358117004477141868297245796008581642708312686885047085162723055394764897227610129950880811627569427301640134,7358117004477141868297245796075286028844735974320355049474455113714066589104423489623983363825373585686505432,10073617124423338421169532518387847782478565818148122813196821890518608798440485119233023775565651356567742430,2572472061417274668739408456663573178749346614627812838500729518245001766800641576643797235817594123868557735725954607071,2572472061417274668739408456663573178749346614627812838500729518245001766800641620205922376745572284174353258022153856992,281816538773337057115110561193148196833,60277694500676746185091037560902300817066497503999066438449700804052313470745069161349955324884313548973030877171,59181641086106890414068,103121819498609927654999270469749469920659226853932508854342750545937196978252108595005490252294808184079309317922274359193446438818097466784737241704447]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 11224035460978421022992657793510417495333103706598241926427766404590930850020392512357094140570001631289507052705350474863757016031707092093737595809677092790076806110600248449291519458716046592442232996954876455126207858762599751687680670546139887745292636956482251201212052329509441299572301332146558736039708950882738360441842407178680705044237895926672693576923746583012799408463362569559882804097433923470092369825011351786805195561382435466938066302162315884097491820074711663971751840045763882972637236047458541202894218460032807408888057269228175792995205217722131249113562289513616953984527639368281846657484616893329552350930800285078561052436861728332700714290365325503637101571404150855953031109639600033973385929595198420183157106367483916575469727837850819978951323262035600415960273627971537000362802162638861800836175848127144191087839696712728141328657955944232729323867725144512533320724362049922224663955793070928826269663970782987855029808006981145533205391482677350733738134787441485921366460660471098549183113988365777215628256773556585499346790593817103268296225533373709432429301876758839632471620067969745803001142236510516434593617642480249714924771874505141116417855016518703796346587496244554663461926314379985970630108219882652261734248936016792463639164618803881897044687288921038160618647084733765627057373851274575911730195923329041217733142718019581747996568802014642969480463955450503596249044672859959412766318425465529220507568174880310904616786990866133561762823101309003426412870300772512609925455105280212387728502775061234956965420839184803811661297074996061767758907568996355445799172621173713477173508168016450559951288509749635237383685705514034071605086222916548015345823239095949626480965746699526648579068192982474339070955812101917453519465990320828186324313235719854769974898044279576081691959925013080311827628870212995207638005673895922224972876952415639879909902243509099987792353466072088430651697981675642371523425476693330465237831371109717036831689351735481061522983479762176598071570029181284137816315821147631015421476114561174076842276354726676534176340137634103419422864438492718171965329910175027534761712999011084031457769084875983579477582446988313497411251791235155552369004376697257639110310177850651933976272827369379351780432582951119251867979024221394298548102089834782413615198598099297668427556878693814438310182280085653876515923748101190013507645916812009640113876105243234505263497719739759007693345621366985614154005816947535625834500632827516966439044517046938876327885943353400864537314543828052522120432796665386016166452682096952329151901396715485642701518890882003309292946092178567449253426285331243206981597812096951493347573887763676861799780936111114740771209716999902163269847232875971810751474050451894667663359268343820506428985027536995409413969594939560908697648463168837379084766754074284296028720473547321570609269120807950295091625533145163585849966242763074977129680579829733724311093166676460780689190106533202091619297193740007486238832533468100231164248369418866902669399182281)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [41944884762134467978513310139263045,109644454175810627473534302999165167634257438829208469876913743318509069217766875395378599719046588486,329669314667792014031366332639757215816,281816538773324966971344563389404194889,2572472061417274668739408456663573178749346614627812838500729518245001766800641576643797154687955709262002162717285263434,314022468434725911711353571370065085296551100418434184387296083770141817236406442461401079280491479114009547420837965,9926833213000674849626426566427071577797640347760901882344308681479248710856609284982850542210509744339593295,330047522103732358644607057,184820591878378706648292177263631063441007224041789335853433116079605552642190275075251093359412805162922188235078825925352204376,26937743871005939483166649992390745,22561107407028650713902849295074975307323059152770724420927140868257342627705925317904787728632029667708224463611944524425306,1113227785304939818485332030799164209590762176518651202789068820310050173430652063150802961943262509770854,6471170542245556477278925146763990822935513468871272183986123375913063,40891863459698679828946869039147113,2754041431522052089099468908090206946694709369234707570913957625519695144983633461658299283280285521527151421497477802091,30659766805527493872969521013883284958841064142030549872899183510790712103581318031475,9112358712295330999191155669952801705328860601000767964230182261197014273090996599895642906077364,16575283938973751606362121645023745028783818961492457491780468157400921211057537067196,22149282682604647735483952634833086,2572472061417274668739408456663573178749346614627812838500729518122366206032596101364046061505808208870035218086242658496,1674865130926685626718357245235981516342048067022713983764446247300068328884944302703089394513504752103831952905346912927446850447730,336186698183844249157650013198087210007934883429666336736816989215827573915416720167734650749998699964093604613433809,330042799737249488999393747,138079314360639923360570259894025180484284425921336603420115307850263157467358932469848506911230962139,1112348475621973796121137156227354781907329392087418566845664401717594674297464242380203993581,1113227785304939818485332030807306724302284853169712258938384689101647445331984122369249343174634900990448,16575283938973972907113961850124148618520160441760488403116923628530101695471257299447,169496773159288726130318943305263229433,2703754143861522418953701403130,193900766800881151778470487733563884197672766006799109813204682878945140084769167713955939267190656249182298959088549700060591983953851820543]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 847745275407954088715030427812088570309548440801015360564158816264061414335255765160047273918723068943830731864299904453998090643377144102016544877611322754151443518825876698619724879093815407389327359511531394234570658229893513605203398091612386709701345647725237905513175714400713500898810369797329123168070532705509447701108877228164105023315640186807626909952035685105395821211169248046426300301437868870250655874157659805148629003497119052967862851663049954695465784051243015985224455517657098740361839352658174960379947333308492209495513363148265736916687002715013402869534489914872526777273344824228025127608973057619501567450597526851594002687262700512713726759101124043509990735800748257109827912939465768874058892792376362689467915539875660194552405367756993370467962457074380087093303626017323821471249775566681908571317501580689436219210415210102393486503139068334922852623453070661738526645763621362790157620562347435448592545956408990864084530930323241933691723200996377134933264370404808931050390879209379352815486685524991087075111285640633728487082977750294278708529693353394592816904326347328861879448349798867306527075845651330901064402597812743437754280197422719975646969683853412947491756679025763107927324431398453273067231364152418460153186496258997973160616246917493940782534945997676340114503787695465098191004664414071455193679186615924527493534327884624699091620782341968640621885268285960430084176088920212379049560426941469119801007968144544558262936232067117449524206581402829984413679773000930391383157672304320185526458488925871486883153641228904902735875317983279565834602147138728013531622998982784765497771988655482554790296057538263948335367972328860466315994238149832244345908815535254375349680805696602741115326268185746286303362876081650625905609197256406310800566601329959937691238056554851602154028846054432277821114248103305230217208319553206066667895872028829435966989789392625673890628859760614619061534759056798975907127378557306104364029657615251026832546831727655487147365805345006185257601054820820455707567335299576935387336668180401876275316022967586563804039679609385703909679967537301503837121756065604325718050699226661226098479949953917977259644097250973245508757113666910551397219304149121606781753915066219256836992235694521099279683737787562044505412140108428940651389401177711709152627998506574981895433415162138836186770696177788387296353941369619316498361277548037566632535220193460734574756887514135337423657277896550285266963349193037413379263812621495869908123734410405350404680345179156415705120651352925454025392078970792267519876940935061277987075748242886460369247786078554953747974641670211880396332597587491405082986107842829579016300262982336079582441724083898783112359895983367944915220361295113824209090822525134412917228607367983637586988728144171449798959481362440710662502130092533444497258840900)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [42593822820947485648512517830519408,12775562340695495497062671386975384183206979589867017710265,13364980504385576015721542045759506945040971022011119315693,2572472061417274668741869414142879174010285033405308646800872324996734510262738811462000387406169449264689771726552279793,40972864334215018659286595281169195,611520041609481721311840398256400185660266315242840644764478780341860935520885642230189169775061047028707,41038415305645050413257527540658709256130689499433544231577232014752402978934585199518675613456625713453209857014,5009572180864874260986596542516430320928901654469350561910610168560524783787095250498533051538063489696377848,336186698183844249157650013194605340172694014799158639027582717958947161252884944050085361724922225431586684188863483,38332820853848377894452340255134898107489148000297141648839853975847389799366020808246778702666915933671391341564,314022468434725911711353571370065085296551100418434184387296083770141817236406447779286736923371956108605814632197118,13350957986701736861584124851578983160117542844586583891952820524806538517503409560506910523272191]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 9413892625865410548025859340328623867558512950099094845944199267873700645484278181829566351171506812208532384593958415398747525313839964925480433501666394278512541790614329058986910428472559088940429996850951360875150146528505815618169726349952953583452509907972219852371824102315996419194523509152991240222043980826653758780278322014108223584215162735329483825686432377587720212086767651655234765311761400987695618534948748881808505352779895716780359170276626544441608949694845489644761117377613216013794506275363003146798727819079978740142530698782014416496333958718765931554190700806625658600452119970390640780252299043971332270392774875784157531393888208426637361017566095768458292515197065981725671279088756366553092834586248060842412747869636530865047393670405858310051613856249794546513558462823569957862763847935850084572099706233553119846316659347579804067300472007686834000850308735638956590623401799019623057231113913819809009869529827158444694543228279011447395791389728729782242760133346877920984548364872258594478588108610924031403167556494433288140392484989941019057270305517891307062450898349972853235759758137208603889258522636921741389184522470857071088983483350281734565063788283201687835680360879221246435541897628955713576790365205458061212869826823372665694144403942706745992812269789311289179506916430671431793271519506265559455290268679607238460557721951873087914099901177493088159577934064543056704390000959517370394679387822882453346087040456096687898166944816560515106589122002409112137834755392170917523301989501820638317922244301415771154166039397204532947497799187202124853709137700979000304812206985976289716273977629788270201804456250366885519130842668077948620268359855788428403152709768123218761929244698862411658767460436052419645657919972739554313162120773134459936417605121663367976101258841738737405866096721827090850479409788867188087369971991217437191514768799556950583559267055783680723941543533270716179284174653754188403066632931547565181732022976118192160400440480961559829727968036700447295167931515828067045634295540073956696758336094836121949011170790091742016856557532651240276826983873242675015607789743731611855564260193580772113495931343374841974414641393347402978218163864565445533338537341092678774601593001060513253038388660998121401851791840134740972721198026383736783417037994809602311702085480991618047338937701247409859399666028057399506914734834279749810897266853430406724236315509772353637494539547086434328518301022883661910749967104743117196029547801724195785069681538867891811153151080712870442367057085904454338229908960170667803184870686610774269150048141614627634224766273692573738960224500902364157427748948969571021763272985539759176572328459950127219949465065076520361527432205730265480999805092639972201296165413787374489505405473)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [22561107407028650970779182798156993874171087785549777380424669105083077892999161009734870721997008978634088162943946666912833,314022468434757268685658212001411944485594917182899801165496928801210629579653494135903488875003806335627921878789188,184820591878378706648292141425254431394137976551496570041653902568413611584636074854569832448811673069882074427385817011117468924,5009572180864874330246816387805777226216766647765870930718416503926255419442465026060202249357304780822785500,54843014087528890538899262699345366885444605768234105831173608,6694703868106554020861726403708874231283102530814760201705,41038415305645049946002198876294656486359938089173794987063320029373722462664006936365648529921299326916213452271,1158576008737902849748068371413457866743580576500119355998609372833035311915161194620379441860480790013383006515404933282977632021891196490198527]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 705050670713142878046798030578144085083525857658621738084557858257310737401750203905709905120921306268468111431041228666402494877955432619868113849462405200484158491681660024590653981513368351570330486818914685966298673503947627689714044044310880383097445603093396612189160700249357625095986556000300848206853272658534193416702851043279022521159627960163638486428917670496486460435979175637308266447149100451808074827935614326726369005808772313740865084580751058351700095974811722914864038713581671505069523917222251442668392810625118825853550240319171891084040512766742105315387102315458702368795685386579154855755738977383892632789406301186594647475648303313822578615787311699593212660229213920816777601590337484907628173870385733091317095023411243504633863646080162244962156841500799268108704043128887496048432756747418471482811557736549614585575448088677987628398879551528177232547712112178396870967731134564251520131380757658769744783302410518380795894648031213899427094297577776482918144559124006094683075224962848752721100701771689131397536419780776798508177542424323302933303556321092075734505944909162867593784170791177232211618572636877866920779661191743388990556276825913407863792381008749241636964971850024025707707005422667964220392984528105382986466094794487660676235709902597455746960543287451972911840290831485318809362959670361669185520097616656521435798189957295425483605152332441645513685234268050004998341840116639408828814916808729549271391360693722575589367679750071960925596036777584381263029017473234330990317988935549631519724155235563291510101573279615305930675213296973233636003114860677713037514318104258868484919654702276734987280102238994759474188450577074284638896569264142317446996132009582038239056242002972081307688825270025618378480757469453958424790160310593895231902382703795389135089204514538186735895532338202213576969237320302790966515944885130794880697764054508627339544317454120207290857100888863712052812275317717109895612444216013672293073773870717115824314610455172437941840858858389223479026830240450448533313566181893081746940259001713245029401533702124430948076240189789541660002570523484876603204406783888852155421781969021661701727218503060844005635629122456873124514658789573312375642480096329065594495070543927198069951525498747808764477615271186697856130385820305247019411401846413915514092346327231280446546985256241835384702553680206879879298690338335353143828117549944176662014037671201894027335638592691027098050363135613891981781924074092423652311383381334549669348527447436179686977469452934393983968125629093637422904598133625189356920518872806345413354498388703621534037250701749884429069829602988906018607493243706282134719481020927431932593645449823601689949336669689938765592606254890465766052756789593770653)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [271182714410918124272408408377535508277,101247788698507840752954128421044099488370654584069182905397046,22533414684635642353310744233349552504078048767963214822009699203073400427238822098080408185853346372376435149164809055946448006702804794,175401428183083482408301623105602656685133379579707,341208008742675553423990642605953621464162041111148983440366151951571171141501865083666689446243121242419917159173421087060668227,7387815280415060154270841510026186832458262745965438868915103176961867,2572472061417274668739408456663573178749346626388609496279832298031830769688339800487944672517670571194706409146200207181,314022468434725911711887604800667090669842209795004733252274700078472824592438627890290519474326519549493065816321870,38332820853848377894517529882893909722691653080806550037772956567372663773021722172198278755463696554868680535887,314022468434725911711887604800667090669842209795004736544087283743014404040147974051162110741059352313544188931190608,2572472061417274668743783258527064806767347382640678842212375846338419055608375003028321186235349556346557140784304467793,2572472061417274668739408456663573178749346626388609496279832298031830769688339800487944672517664525237370705099201032018,21073691127130314086313234076987991480314647467031042772997976212458252317324563643395761572745552981911140030779261513215827,314022468434725911711353571370065085296551101854078307651346716068338716958358784960492350773208198057442648480919380,38332820853848377894452340255134898107489148175546668414471034676310878534955906367247597785377386710187687128917,314022468434725911711854266674354734571895742679107256256690728271937702346141223770519351306433205025294806671273814,21073691127130314086349072453853714897038109758592441075376808174786426387639622319772188849977157154003475247348480762556247,38332820853848377894452340255134898107489148175546668414471034676310878534955905718042130621852865761397446913880,2572472061417274668743783258527064309444110972854036686826835886909394484918922274600709321745700983416396251172876431193,314022468434725911711353571370065085296551101854078307651346716068338716958358784960492340869687145742494720180989786,2572472061417274668739408456663573178749346626388609496279832298031830769688339800493262963724486039664131540377797767003,4679299420635788317193889191300646741636858908147786671688358725135605289911609584720730847265692236898217820,314022468434725911711353571370065085296551101854078307651346716068338716958358779642201134054218676317363488314994525,314022468434725911711353571370065085296551101854078307651346716068338716958358784960492340869687883774400450361667422,4679299420635788317193889191300646741636858908147786671688358725135605289911609584720730847355784023339282271,314022468434725911711887604800666908448290022038007697829436786159608862151224477480658755283812921168715746644176736,2572472061417531545072912106090364085490213598984529181742611786657761843395525431866772697765519920250206344402465566561,314022468434725911711353571371557844252073207284314809357973451950238787250712192829914068699214590050256264391405410,11585384217219849898377907541966688641971486015277069502265903254531475906830985577803682754007396667675189487249330405898863649258319715,2572472061417274668739408456663573178749346614627812838500729518122345253579658647874794562362648677550747802859223494500,38332820853848377894452340255134898107489148000297141648839853974019620711997438365709035563438858624447253950309,4679299420635788317193889191300646741636858908147786671688358725135605289911609584720730847265707632745361254,4679299420635788317193889191300646741636858908147786671688358725135605289911609663970654026283108551434022760,314022468434725911711353571371060521082364187392343551141453754177994950286199551824256417272042857793300998708637545,4679299420635788317193889191300646741636858886755022173930646237062941981445649015872273027945129199043456874,314022468434725911711353571370065085296551101854078307651346716068338716958358784960492350773207460025541317420494701,314022468434725911711353571370065085296551101854078307651346716068338716958358784960492321057810813897956203142688622,38332820853848377894452340255134898107489148175546668414471034676310878534955905718042130621114833846870367907695,314022468434725911711887604800667090669842209795004733252073832822940450807995882628747874149011244175270216711909232,308697191981920972103089508588841133836376085047373739204838024367869383868242510513720281369036439186476932252025488904577724273,38332820853848377894517529882893931966533472875366787923492674241995539152270468410700422264564191811530792218482,10073617124423338421169532518387847782478565818148122813196821890518603349934524669402730347776290018530799475,55661182876506037038066913362065715705828890944134717128294946990996598644,224758949288810366002571092516200149730984951554188124278596683419683717426076636176721034732387296509689764050274787774638960504,314022468434725911711353571370065085296551100418434184387296083770141817637830753047441112805533236520608974629875578,30173966184553855102798354992788377375280979094298851315775728561142286610251841449851,30173966184555622394717064935110764442138146727033557719388818901500833805712707989375,41070674533155611484556483935900004120259472632281785375216347335131196681039683677533954957727604076464668445965864526786436,172635677713451532995371601541969632436536195142389277289486879977590501996165309666771245933639806078942621625919227076131532682,38332820853848377894452340255134898107489148000297141648839853974019977567486064851696408773562666236702776995724,4922357909327879616542669647759,41070684624994749553203306142862572230998751877397244047536860828796459702079799603498536272853395407962460669359819363299327]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 550844468267703714709171270036754852713776074570191519032362562199898256861219135901501715107543359892494754688509268690405971614855410271735590006157418772615483262686482761102139133670180587923012145969542813097501791581309443372546140409113697544963221126343327326317722747784825723164917907875554613735581797876965038397752568767437534919035581571018125876499570630261115812800668429263845748520379515101613268275416031558064385126014207015491817192552088877516737660734517741771711541991427801939573355472255729048864603827864277115912712008409950977856764823765371930390111361830466549947859913954675213067874698188999124659168592034179962530136435921793574709077876559407419718661615394464257578404458380266474167732097640960867219303298813339287368386437873423746607244208036475146779049014952587061882881446458086700944290426054939305497615710480434770833667150858839229760206015581469062527631880208674271725776456184546533940673188653952646133408094453737163909745145764915109262773476244105709538318237839889254945854450943240791482205565696524666250583104072995436541959231618106083174723096129995031402850010854289311007195396942282203083910194441389941896275187739827889985481746523762541120148130579592167615415965062765227966613044394153826740535506071649542679225758454245109585763711302948887413923628368111945620459300993002014700916448132972718991520002804201078222514436560371455716338608901565045191732986055047082660780886246010262832155435060406259305034025117925931814930233972573589690975382269577691354044778632410792937934842001070846123348702541461786032618071154855095391385087026739914564384635276750587295839617169780967145352446739826611651123013066373765187467639596154067077522583707825440912834580631414065465477550850863765723539306544907613324619324717166204244940557009709015072473236115492158383300880727215266365911044957308470219405669485666023994490863561612443273108690687241616046449446551342474608722695476929008160677977673204634424579055988911400043116634995126389113885172083333832006989785241549864265951393935328644731418631260928098387930059537476804142758252657294059206256117155168000090141569608695517340474857069506845077179206675828434372064669756428304206428593792618775754514222319217666299240229483817101438921463205024785849441679029674691237658877637652466419187026774584102815006665450993911375971181307501362823843144607571493807731390438750050110123110312750972569264977143233101860536381885729532263956781940937182310505254834710468454283853734350060310853846086883944596018022815811462953386095832848823538683671611187903193183135876931231469983459752010965934733402296791527520888427321585209403140147302602424345840034704217194609693211643560295269259108438789219396525679873832624639864156840147538142297342675510599624709925659823494203074953520449217349950274134892731669851918687206892942469918872867858490660298182666858386356644655472482660613728377905331054254911200000223956525216610963008958796893692762243061561276)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [314022468434725911711353571370065085296551100418434184387296083770141817593229262650379816980679055800633260695990459,30659633407610287370528220469543311925757475356996643084486267060097254570885404602558,38332820853848377894452340255134898107489148175546668414471034676310878534955906367247600203819267706609213747402,571203542558136666567694459102829906515908954003228619273124418288324520494433963205539007365404508139767,38332820853848377894452340255134898107489148000297141648839853974019620711997438365709029518514612646122027593976,224758949288810366002571121634795709184370327831151282749590436153682317632593995601060634966248738530752839914988925613510865145,591068576146888289251842438774880341442535973882320010477476763092148821688421463379877512344925634183145949303255296,37971137020589300609477045115302145,315254382392009685904249576863109834204724942693094062913390495779966725586758324013679974080082145931681963551338754,2582563900555343346927065720981400008824013604985378617117683857673293131520745908899714982844040330735800347222761124099,2582563900555343346927612667161785506861986880231014658056029312700049081920650473241417959982573036006640601952147321092,314022468434757271146548978388134494307812156155104287024501132645509503904714270069629563902499299897175250013630725,38332820853852205650104758725940951637893415226228819234128929081473826165958213045079093089016821489108703621382,314022468434757271693495158773632532281087401791145225369956159401459903809278611772606702435204570737429979399827720,315254382392009685904182827268237305646070856150035318133330350355112776437533108450209421495194165866931441115443465,38332820853852205950506467088395205432941986311744789744003121147002265555423558895291456114840740478417192988938,38332820853852205950502393016442536460769780879440498195939250268021098551044781903555654162691697685995488129291,38332820853852205816986905987896464753822463370704206927319532297421096279000469071735552395825887088941291647244,38332820853852205950486095731981943753917828168249678386478620822400404821108702278011604987946380483713493479693,315254382392009685904149432099445599565504003379998916854534689139704757163280360174970275695847303421924679142715662,38332820853852205816986905986925063604228971532652671223809588175109606699418601789122872126656346107278363046159,4679299420636255572522553919729835501224628995505277461775554075093366980561488958070745635187203888411422992,72151907442232793216643189107950073222881250877286758654332653871402053457716558899710024211140834438949965508881,315254382392009685904015932909700542752058700328327538046882771499637781232189964962211359584955900315684476142334226,314022468434757269232537712059218914065954703987732580593223828190797351280716920438739619828295213645758395448406291,315254382392009685903949183314828014245279470095045521343790685590733820966097825024236942596555368370360026447065364,38332820853852205917111298296689124866089105847401962299321306782889194870268044438402102041793412871267639472405,315254382392009685904015932909700542685354314412935378298722999508101372568726262835263643408259828504947856431493398,1414231471828746281706188821411939115166586656354953283503028473582495723486474968485613726675839992796979370557540006875356215750935,38483200975587119861321921791360723003433822814060001008232154754723461757420987202380654231095607930063337664792,360820133009094493633250073035899159361504963371908006278580033246621948664922472916774396460423303346050045521949396774405910812,11585384217219849898358203081299989707862788948565448566630842843009245953270362721836684754218776838446999349769871385861698072168476962,35038538817944593019120250734193540913760996966634063488004428811289364225236803403288780026714780840066543984066789067829540,226112791912892795133224615064590073672848694158470197935381558135369281088970011469879499265231979625872286780463302901252600104,571202994944317723412358425530649189803809860627100053253348338065626688302322679741662639660656900878633,2572472061417274668739408456663573178749346626389934712461547699643544983213208978572967721070033462611111678026430132522,4679299420635788317197868323641669671058515374728259012448782957554896684759178223992531660704902695597748564,38332820853852205816986905986925063602418284507676313949021139232771964433105930512052978035099056103017861460333,4679299420635788317197868323641669671058515374728258938883009588802613391827118182822233593906638851508646313,38332820853848377894484937307272557945311357949773897227329614551471008905847752153679759364899777894442825003463,4679299420635788317197868323641669671058515374731071227586022152099760319621432561761786329643500447872430559,6590889619859061631192667818509784101923094216108702277527568373819173466758858260798859359811964726161207270239710677980964143279307332689487646937627653943797,38332820853848377894484937307272557945311357949773897227329614551471008905847752153679740021791281968016053613046,5178458002888707601136019805044078366129262686573095103715838380975771326775843761839744002150528587134817742934727034638378372979324835047781154821557901474431993635500134265631572891231291554004483018458247679]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 2748292648378584741049880093333344060099703247281742554057354834397656968607918264163718730432856940058776789497264527847104825976631261369436184299698940539628475991786875803427866295495537144882509207006510574961723460312473026870669070070784242787126063862487604125237537413101799179038850479342801946713077710480327054700348259512613937975310603791873645820217937105526461515296823463233433073175747767757148244208090178536898231202128555634581401424399692432363737487217535263139292222444289276638857897337061815713629302583989445926202365207720733791463277115193210484795107640281511062038719525555404407365982894612534403533703091936431122215247914966084385224216842889420733890458002887075293568116333327164022928493239380672692544054095364536835393048577871599509687403990311820403399000116088025093744984811044546196005816674778587594114508689977482282026850719466902981247252624040875637137599309416800242690531655237426370565895149926540440538336867106278965563047175855958967832763211265147774716484090679613324218692225262899654908679976858963772266043132335842322514039263764612175044212375783900701165850771452345465320256316175292686480409645535983224573802689438590139687613498930329985080018894645866984408593201114325927291139881230899590362227588329947847246905049308506107928342880463891478275442679887735422891333901095958878344205210588528643190293329423811044143786438910578461684074991984399015194361731001105439310619346781456920920009796137272940130255472541204097693851380854187194556814341502144757602817926605123276513247132758777158690782920198976369372682656791984092588953187998434240742950527835544826335389364553828200644062261193038675258576352104436582333496963540022230964627213041827886654701345942821170543035719487529032187899715756742719171221419085246249974159331971865820125206168514312909305561334769432869308761730266419357002129385867872621671500600845827206608748884985540512476027083539799073984488773801386577111177980924591580003913060789561790615486788713940082777614428557907549322924823181798155335881764877347046028565439763059735323087545008028990825398986152920819737860859797407508671014325161721134917274844927827022143196078179973640653384680380916048137853239774629076005025639730645865719031329570538050075256479978368672388166357289779334960404335576933139259451023168985206613534761512233349203922195512530412712208696967817952892141175401066561510861748688997883806445839778409925925206620251225663302871315707500351785685875100147170538380022307146103486706665509905479928653479980728069720873712319757731220807404313876732062889754062514342231774215847195181941815167293013818868001680709678800009032845085782076229597415457759146427686962187144051794130445821287627590384402947654200842293403716102566539630022061140895208400463725534065472161209965266385071699218150219303057780561803167794409680949015543860910768611826436577467435565257821758624313531101771192938602014180673706500961608778929248)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [81961393041822683668119705459381733731494770976381456257954358,571203542558079628564192910600789754767885177579133171250367381445631517557021262551542186756179620901495,4679299420635788317193889191300646741636858908147786671688358725135605289911609584718312405330668015690297983,350923655655844257118882007346565788292,251163716875143476789880450042884977870379228654223345522395449766970109623683709856920204,314022468434725911711653981218613241129580254295892446718066284899499771608342564047358070406759691654125017498759822,20716744867737370315180178451591619784450715009450966400276919872651208484708884902652821198090847750609032642275201760512629535158678160,8348906165198804579246080890635404483252977669517631689563143888776677104661636358527544866137207690367513235,38483200975587119861358588438934810457372570228611117974903072722218112073634564678185209790563158727394349658782,58310455945757426944013970358583719408008338852659521965915374314116690779,2572472061417274668739408456663573178749346614627812838500729518245001766800641576643797235817594123868557755517163909984,224758949288810366002571056675362092859863397905564133046757006018034664792688588610861044427956507849828648068136861597131977576,10589748564645666885400878330943299061948899416156281194503536248261230932484439390647516578080037409167434530017199072059086940608044619489421144993,38944752137747086576724577092154274,571203542558079628563707176678776044714527149795299981558330733412046300002142463537465086315660165886892,169711573956504537621956021875438457527556383528028439686560388671575735209770681899583013146506681993182777307290768125811771103144986129326,26936109645076196025618161952797615,502413911788133724143808074335991356155149307950129137407935230161693952833872241616961442761664807096491415148704691,299351711237810101996870310323865316227684427582518196,41650924430523190325045884305612259180312858610248327218728448272253570683587659956150675703090862299557877529174496252113852,65538411529141678513101399382036693810609601615642928175185478372476511971884632313312680358001929501091830019005,251163716875143476458475290826992791594173741341061372199060508936315878241006642726187972,1039012196048898519951348185859296137366996275824159943166817108907352723183901484764956996561,21156363473349372624630086638333686650601894344797984977836638177477526934714732090443055020824350224304973918281657967817692,38332820853848377894452340255134898107489148175546668414471034676310878534955906367247597785377296618402856678366,40891804034951344837423093444785122,27098388731363889594259614822675427,442310488280028452438372481728257314223107266140998731349116994440617307250541760494739281463843339835236599663070995468951003192596563993725108721534627038685015684071,224758949288810366002571056675362092859863397905467788600536479608063454681181563441518508130196803489946845283079632419893130218,291097237868849395058004409831738648573192876298920993022716826098054828732302268647560672140634360825389128594274004806613971951,178648601638898888839775611321568471224725656063699932923457012171374574992552803382717909946713089696748513648476806208112430083313621906423,8807608129782800216253234064408308164962005638825408030185418950690696307022039905477533850729759850391581692,2572472061417274668745424364103270919831762415887666301718033526664724222604883021716292971158215169075436165735624324094,621851243107704223446673135406562109947026017162679125950862200135545715697859775453505456930310958000096339338310655]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 37092935834890237773026292595689253328310262275399247401551926927227426699731537798332173455731180108041365724830922805780085949308684299121524468792839901898823392941613021507231577045316584203950702182552985476885587089780609617237481774478714775806210815211283807477461341281870750361459787101778716837236309666455158557309127808925436932855291629679725427985219426591236666143619689575391388395449469202106976161382354639329849955296414362505834932858840595183844165592543164250110166199663207954214088204978500426715885268954988483334052632827069663394227422928214515295429290507149200756306223278685861226494988988871143678236801364014748916726073189364608141894963415135229907913584544702745820027882409860486933950781119692341340299769125083451189122884188143402341935098938846786528507878685744886168123505118228994301901864270069832847139492606950639134796926157305801200717834428822043936459083721556936356650962484182064098841804594533777535094505769379024681308587878382215725035405923623262447952562481686660253035040454863872374481443237145268629949192167059911057835963459754921189865054997338964143058308052672578455937623900151741341823078943498523078284390526707018486026662956701411694702081325698018765335408208421476523022086748475806458688959262754859317166284846853803544895610566092255659984545780577109269350725415685803409723804980176172802533902553155633337550808808709263637942725057361252683208084186108478710476705344334425158078363123838996308088812187012961904999072298332039986666960569490236691322834278885998719014848328879227568812549942338163219602753771185984019306452623590847227405826554392791368172426056538724898044111353685333975116649553823383962044175076233598726529097451608042752143036159690565856486036735454801292128936554261674484223933836199518961974720018831137664734498529685341847179560174349009637360644489097463187904317526748070305750658454258212786473660068892277891917141539315468682748355888049546388591603843118472944137468205940958313146107616743345921037228524918666038263405774915405649904895308934121181321893023037152519654491845954714563204871728118572239197900186560933457955102766993827710941481229359185145518385485758037729254184015281152364738991271878841827370350188952868964403890599036431754392690797605501825668090218808869372954357192985748690202780776647729726226307309502987198989863426823214694113558526086941602560726771767282309415821467781463399385075158568442257054609616684984657573103783326626953148322795058528917362227146180745533207281988977083354897105799314105789790595914668043008760761277987310060298276307640856744521164438719528049193903942948631539029292797855551024249376641474881823992904546176425344584391938520531491471813361185415360288961597672415221382103008265881711098410139980559777081963559075946730707969710079585357429678393220472604074854109479745101792)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [38332820853852205650104754249485433500677040125143112947038803171720601028373017422580925943868857903029894100199,314022468434757268685658183482908275802789709424660166723403836297714508191600162811315937356954654585294503905703218,571203542558136666567694459102829906394580966075990166712116709598354248371509108994963874495766059922768,324959913319173368639379985697828644220378726617714177442934995665731546270454782759952191077785435013560302288085517314866394452,4679299420635788317193889191300646741636858908147786671688358725135605289911609584721939773157384254004507991,178639515716708550960245566506769183069594876316058168445570272145719254890036139837135143773354221444587737403698875513709897167870187648392,172635677713451532995078013558685626206737592049918302396399421132459409054311551983144576531694616513374879928167550376212542914,764337942757368719314377569069834272677435000656393530160570830911996157186783603892218389651027480133126803798881415965349109863249911322688967464777266634,314022468434725911711820891876918470337025172356342038209632072897054210101613394631176508743859456597666690746136015,314022468434725911711820855205794380008215177609689891097127412455221066142370128095531228001516281235546403147724269,21073691127132268110511993799590889122166557371015940751444982053580521019659977243920290949192434792232577371126361745372671]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 181520217254641738273919694855295668573309475307513079467305304364165632678269879525666250785891134961852993397458142829501484762286616345955500421755046890526860394005309265975582864596726243467871067221103295725891604302750301690901288898928379071567729018619808193249521032223056204036842966711714650028110559536516491995113588396265075613286577061964016365519531926208316546101580226958936355787827324187365332698709976518536484131547279265535288576866330087920215360169351086529646523350950847445042249291312415602946200741581389059903815395808635624548071670291003973941004310930848816065530044360577700625959743583693412138221413589317767390055016206889351018030435175803554273456813743942140924803251123261340967138417970960041235571753753216961020531287945756536969498314706094279716388661003837047709947325406787582778887486311279491732309542156813135169542935583546442013115845220032361999437089982394959581069527518781467797333891050315619697473713059024523690646054775831595590351702343970531093240935715145663881260829112479900076099313251585315497347837174270689684054276316408986282591892873966964208586809190900938689209115173972495116926027872320079507945927956609996296206763736780787370378562523170198756197058909786584268332358280197915467149765945666939149502104799698642635727640220682189186265747088048352029268433631561616976047072686084037529471720924469285204784123186001888770858997816168783143236523035765261038807242743528717570286694737078434224424618135008511864428364794803743446081306064674174713703912488589143605606706380754369068997719620092688791157540532266362482869596622064739236303618970854026902766236937339980950205502542261948373283603805399727765861481598890550475385729177972182938576039339641910612654586420496828153778377002142723342364699443060361096924312476476274343798846791232292078766884345110261311160776531606483660191060218530109670604217851526168946727869967987638656889962667316913306920373558153777591854576119898211534526504233254411287047664331193033354980543815863408330948504302743119675331653840771530535458452909968106593377268883565376090778581297090162686461216738197122676255125957913246227716690369970227738632922144006223446057315747212739539693439693430205609379077291259551570077739749565077649358781853614463932116769003735717301623826206844089776392857057404468872666678517886319929363181963423202568358655764427845983447305033863448990790978352497846807523922191421255749769514348225343005694017806689698173131081639723938397150735179376644569788847718880995467850477801338145621003030020283156052721426621013092216461344629963560895270573483534800536771763020282656989870140161570539393322526320672540475733027070864332783570681069787658903884827885785202304577376200541477368153900806131427548212471306389890732639919485)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [69726994941171829658655661214897733057094497781321736781755778745754688701704142242956043611256501902,3742631031202427657535183162780060681389331346095043592383821816843060712878552719,4679299420636255617338341138312600849387347297205213234817444634399406156819940475965401027108296919127013009,25453227270485988334317478767718377131541503953727588982033168382696425644688332029313610777392644167448917670923426697688724,3107083407041746622841489107387497208440124994351512326908345749840869277924765402232895146913535315591215669100062815893,592299738460408364037463839042626983913221673791730840278003928224241485733762558539992015000365923896330599765489302,21073691127130314086349072453853714897038109758592440523183180538207022113269819307436113392541165095154837444053977446594204,573444380925611667681826448294312303196080419208515033077807444912462842258242488662606786877214021826206,777481973821153364929334473867341952506363634209981682957024170586523612486193439522893389448988209297533328866367341520227082766536120905873062,2572472061417531545072912106090364085490213598984529181742611786657761843395525431872090988972335388719631464639215285930,334986145461862468295807081549009794735,2572472061417274668739408456663573178749346614627812838500729518122342259693019330418794303002316856482222354156000229041,314022468434757268685658216075483897154567089719791159880689915363496318773867850570323607052287035008035759725852343,4679299420636255572522553555412713822764004907379450579444160141646892132146475320926713677946934079241959100,49146720414010925594468,4679299420635788317193889191300646741636858886755022173930646237062941981445567886235070003702444821017900935,4679299420636222197725116744750345170970248374842720778447498262330187580134280468043886973249228401983731689,1436881195557477184608001994369180095704735882089478128,4015730999518229333158799180617194466338105699774218321312775196541647617404135427602391549556774817105717248648626984757368018712986638439709317444525609801879867669723135]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 1741222124943509376089567001495187477377676099975862346715760610708833341422471795984922395658113081828920014492466330603108640011936720686782989620208768635282437963464310932732553815690980184108048412625034683729031649143787757135548982038898213570193897256772386150983341573558803501826596923307127072869994235506639751726273968560057489903433802146537564375119267398302533982995178723224270730825644030898833226186248940133503397179311582988875567640292527076340882725845101696968452534964443858054108874145240283157307309656281306893140163740094527409835840611603193742133569249072057183465186148637630222180018037473778003952161138934318074947850270973656892334105740245843666837848013099803635668282500738856059386046677788754364389672474429543522303613492928859506455270718493052873577000682623419656259266601024367713089010733792157264690374401647725157035066437349501823744463596923155775169525787078078623735079876046627158899672689256325358568802226608135603686406760119370198148252994237838330738290739080329604418712672389202297816843834888805168047197140593731831699369677997255186968815471673584464663326290622410941063822724256747863576047716371215638123005666192663864130844270037265020331219415745109256989050647222769069033297053412158152700950004978303338122771006175946859430665853187700367553603589100523377319173718375965646074194828729130487358494105831702854371044998967825647393189875758880493428748686954649296650267476512102095007317276198442820848352380745863529012169383639695062893206860145087356739812817587212803021659226242059966712675309935844149801836124443028208258568156008389181075538180896138889240954510846530885379074467391105563481474234854550214562350275802711769107716073703186978948064366311601987166180396719675973264798951755482786268911460700034631859654326939916829211901751466272169284964297613450069571968087604054052842915231238089907719790421817615869486576552978210250937270213837697508898631577512832760287717503128710004360092686344258748916830623163893001500160521902577790015502703745743919485715924578819584268200765602173702279460500033607114762450872710208381814298784839101600444131487820733700978904925823825745591982391239801542935555688810771960505526309999342045611331640384699895511168811986358360675781253168288208411194240285528241957808699841858953040385006949077835421171852664892945443478726846289690286200297572744742565408824659450425557573225504468155924297377380930685826167129532987335198329572113825478467273111682077582241904500292257614373398290708128244863070351595413246626902058230705463939670999000080187575230775198316568137287703587179556941335530957778915956707616142615651210368980913677025322453714882146053669363287702776904890062687626114305245506039341681928452439547127437781495001537632701198707414049045441001503309913159037300354019166841768709095566818890722285060850125792855301866828748364823337786004743885811365673285300062564450406370628)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [69726994941171829658655661214897733057094497781321736781755778745754688701712606642154729681272813869,314022468434725911711353571370065085296551101854078307651346716068338716958358784960492350773207460025547914221828462,69726994941171829658655661214897840905109091444454400455956925206211474807986141547802672697899596210,82525878739026990832897161549340502355022371856844496844348644783303631538154837766306650887262013354846628624820,69726994941178792305626765027200916307932246835448018397475184277142852584412733031485660711507573173,571203542558079628564921411435374403169479975794191990840358284010276069877490683739761735245362605701571,69726928154911801647565451975894038574189147355032182194669686041057084806557350365614521340690610647,31166831213522165812570383865763297150775837487766334907876249307893169483994827341516290013916202742337605377534272309350941389844419229513458048482173020713806548451218012671]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 15539853844840287385052567923421627828625055768555443622277264146737075554461042192311183382911602474823666862205362792423470729624898240733155003654463796579388042572794263323853761013666089396222617777339215829919727214942801604956509371284465623695114979960685717454730294034966911647670594553125165269504694251880430939924891217547638653815293779508476165475717546269435049091896700696195036637184246342922599736819569405183516490301996576330607438315036578456078719066532517015536520361765710770426258237071736947250374330741559752604389139529172535155165066457747314543910683462561632904099321980145854638800179671442513757086642091906203447862548763661823909905228040342955289275177946352267319967568191807871309980731502912739937504575746641587375597642691791595810671430596455027634674452245390239346726021411604795187170102445491553100864233340167793573482027200573323465718273519652468352393289059252022820895609339824452911993015406758019946209481828888220125794862609387453139515787113261825068817375342491008132059336765044195105290609716680167645672380025604557330864635933975054448484938198660126801479288608773406394261215316356667021565056945533422993563715319245575282715957589792085854317619041793447901866551732000219493728565652602023319651484237125618538658087015646300408307923874375414843293082545787916981774675346669925226313330135356504520750999454366048359789373099632121023192878860348110486484755329075055853501194107831287247482081932758710005739877299130828250008574674069874808299835797348991324433670261152034129433793048258959793443630987600262669014610850888402198355329792545754717715986641733246644255526629008864244465043950617456368907584159770081241915973771190198804788125623446590780093460183146285252368053902457571565728760033951812320624001566195092397881395480969397919243229613212621156898094870812486424760268723791422232562892121347781481434543962330844165657891727511701648406303250111992567227874553422469210023563438880908691998925069832420369808975305124386195496100366561719634352466807623960219467075792041878210076292259151063908566566457206717690062404464991533097948382093836309500827989334415741354989211736285905805641989927714389823852629484038209617176337540609195518271801179231609367500040050222022001055736536355201281204264127313132803270217851517145831458157998932284456043939579012922496540329444274187039726913607609096956623981326702892388101159638830303023710971238928062738148218640509452745797239826671644920409428002827299988133444154691523670397136706179925771134032677078798275634441069219923186221295363253769950234799611086406338907962292155575697049697616047832209775736620193813172243773632366435127586162836314700403734462172711424491829578900281250474043585589139939317793148331362063761840668)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [8511596062154764362628864894396695929821105686196501071991672210175132898157243800001720766020201]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 106 s21 14848 (Replay.Compact.unpack 106 14848 4822972219492964650966123950618448171154674195041921669113816087853256564967795636612145275413031276512523502192652581974008330888893128087633561625557848696380404780176652060331134450165976184222345906055712558467933443730393017845478796579867298100098565659315076012087801814138282959203051787183367413415327664358805206806699953691041958095257558896882615437409141940730390602032919090665181928577999598394654461882625862062466609308973517062307828539972076821549092398015926323693644334573967766835958186513886565130540042733304695884142755060048841135620096048)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 62419173374090228273314505726769588634624923758775719399835220856899392241672 := by
  have h := step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))))) 14953
  rw [show get s22 14953 = 62419173374090228273314505726769588634624923758775719399835220856899392241672 by decide +kernel] at h
  exact h
end Q7.FiveReach.Reuse27
open Wedge Q7.FiveReach CertFive
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertFive.Valid f (CertFive.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertFive.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
theorem coord27 (q : Word 6) (x : Nat) (b : x < 64) :
    pack q = x ↔ q = (fun i : Fin 6 => x.testBit i.val) := by
  constructor
  · intro e; funext i; rw [← e,pack_bit]
  intro e
  obtain ⟨v,h⟩ := recover x b
  rw [← h] at e ⊢
  simp only [pack_bit] at e
  rw [e]
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 62419173374090228273314505726769588634624923758775719399835220856899392241672)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b32 : f 32 = true)
    (b38 : f 38 = true)
    (b39 : f 39 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b80 : f 80 = false)
    (b86 : f 86 = true)
    (b91 : f 91 = true)
    (b96 : f 96 = false)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b124 : f 124 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 62419173374090228273314505726769588634624923758775719399835220856899392241672 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (62419173374090228273314505726769588634624923758775719399835220856899392241672 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=45 ∨ z.val=65 ∨ z.val=77 ∨ z.val=79 ∨ z.val=99 ∨ z.val=112 ∨ z.val=120 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=160 ∨ z.val=173 ∨ z.val=183 ∨ z.val=192 ∨ z.val=225 ∨ z.val=227 ∨ z.val=249 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b22,b32,b38,b39,b49,b56,b60,b61,b62,b65,b76,b77,b80,b86,b91,b96,b112,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
  let p : Wedge.Path := fun i => (s i,q i)
  have g : Good p := ⟨fun i j eq => inj i j (congrArg Prod.fst eq) (congrArg Prod.snd eq),adj⟩
  obtain ⟨t,u,h⟩ := projection p g
  have cnt : jumps (List.ofFn s) = 5 := by
    rw [sh]
    simp only [List.append_assoc,jumpsRun,stepRun,lastRun]
    decide
  have eq : jumps (List.ofFn s) = changes (p 0).1 (tailSides p 0 51 rfl) := by
    rw [List.ofFn_succ,jumps]
    apply congrArg (changes (s 0))
    unfold tailSides
    apply congrArg List.ofFn
    funext i
    apply congrArg s
    exact Fin.ext (by simp)
  rw [←eq,cnt] at h
  have ne : s 0 ≠ s 51 := by
    have i := congrArg List.head? sh
    have j := congrArg List.getLast? sh
    rw [List.ofFn_succ] at i
    rw [List.ofFn_succ_last,List.replicate_succ' (n:=f)] at j
    simp [List.replicate_succ] at i
    simp [List.getLast?_append] at j
    simp [i,j]
  have incl : ([0, 12, 48, 21, 60] : List Nat) ⊆ u := by
    intro x hx
    have m : x ∈ ([0,12,48,60,21] : List Nat) := (show ([0, 12, 48, 21, 60]:List Nat) ⊆ [0,12,48,60,21] by decide) hx
    have lt : x < 64 := by simp at hx;omega
    exact Carries.port (has x m) lt h
  have full : ∀ x,x ∈ u ↔ x ∈ ([0, 12, 48, 21, 60]:List Nat) := by
    intro x;refine ⟨?_,fun e => incl e⟩
    intro a;by_contra no
    have b := (List.nodup_cons.mpr ⟨no,show ([0, 12, 48, 21, 60]:List Nat).Nodup by decide⟩).length_le_of_subset
      (show x::[0, 12, 48, 21, 60] ⊆ u from fun y hy => by rcases List.mem_cons.mp hy with rfl|m;exact a;exact incl m)
    simp [h.size] at b
  have hp : Physical u t p := ⟨g,h,ne,fun x hx => (h.ports x).mp (incl ((show CertFive.ports ⊆ [0, 12, 48, 21, 60] by decide) hx))⟩
  have result := Reuse27.last (total t p u) (Reuse27.link (t:=t) (p:=p) (d:=u) hp
    (fun x hx => incl ((show ([0, 12, 48, 21]:List Nat) ⊆ [0, 12, 48, 21, 60] by decide) hx))
    ⟨60,by decide,incl (by decide),fun x hx => (full x).mp hx⟩)
  have b1 : total t p u 1 = true := by
    exact unit27 (f:=total t p u) (x:=slot 0 0) (portPin (p:=p) (d:=u) (t:=t) hp 0 0 (incl (by decide)) (by decide))
  have b9 : total t p u 9 = false := by
    have eq : total t p u 9 = true ↔ (∃ i, q i = (fun h : Fin 6 => (8 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 8 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 8 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j7.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b32 : total t p u 32 = true := by
    have eq : total t p u 32 = true ↔ (∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 31 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 31 (by decide)]
    exact eq.mpr (j12.mpr trivial)
  have b38 : total t p u 38 = true := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j4.mpr trivial)
  have b39 : total t p u 39 = true := by
    have eq : total t p u 39 = true ↔ (∃ i, q i = (fun h : Fin 6 => (38 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 38 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 38 (by decide)]
    exact eq.mpr (j11.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = false := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j13.mp (eq.mp z))
  have b60 : total t p u 60 = false := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b62 : total t p u 62 = true := by
    have eq : total t p u 62 = true ↔ (∃ i, q i = (fun h : Fin 6 => (61 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 61 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 61 (by decide)]
    exact eq.mpr (j2.mpr trivial)
  have b65 : total t p u 65 = true := by
    exact unit27 (f:=total t p u) (x:=slot 0 1) (portPin (p:=p) (d:=u) (t:=t) hp 0 1 (incl (by decide)) (by decide))
  have b76 : total t p u 76 = true := by
    have eq : total t p u 76 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact eq.mpr (j1.mpr trivial)
  have b77 : total t p u 77 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 1) (portPin (p:=p) (d:=u) (t:=t) hp 12 1 (incl (by decide)) (by decide))
  have b80 : total t p u 80 = false := by
    have eq : total t p u 80 = true ↔ (∃ i, q i = (fun h : Fin 6 => (15 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 15 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 15 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b91 : total t p u 91 = true := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact eq.mpr (j8.mpr trivial)
  have b96 : total t p u 96 = false := by
    have eq : total t p u 96 = true ↔ (∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 31 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 31 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j10.mp (eq.mp z))
  have b112 : total t p u 112 = true := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j3.mpr trivial)
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b124 : total t p u 124 = true := by
    have eq : total t p u 124 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = true := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j0.mpr trivial)
  exact block27 (total t p u) result b1 b9 b13 b22 b32 b38 b39 b49 b56 b60 b61 b62 b65 b76 b77 b80 b86 b91 b96 b112 b113 b124 b125 b127

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 11545476112387) (leaf 643768717489364360317315907589)) (.fork (leaf 4243717) (leaf 4342021))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 8246941245443) (.fork (leaf 21441080778755) (leaf 21441483431939))) (.fork (.fork (leaf 39033669476355) (leaf 39035280089091)) (.fork (leaf 13745036271623) (leaf 22541129293831)))) (.fork (.fork (.fork (leaf 22541666164743) (leaf 13745036271621)) (.fork (leaf 22541129293829) (leaf 22541666164741))) (.fork (.fork (leaf 22541666230281) (leaf 14844279480323)) (.fork (leaf 14844413698051) (leaf 41233498071043))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 25839664226311))) (.fork (.fork (leaf 43431850270727) (leaf 43432789811215)) (.fork (leaf 43433863553039) (leaf 668530539777937239348428750854)))) (.fork (.fork (.fork (leaf 44535522664463) (leaf 4210959)) (.fork (leaf 79720028971023) (leaf 673482905652448238364382035976))) (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53331750035473) (.fork (leaf 4227345) (leaf 4260113))) (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (leaf 4374801)))) (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801187861) (leaf 46732801122309))) (.fork (.fork (leaf 683387635040034771392100712452) (leaf 64327134912533)) (.fork (leaf 4227349) (leaf 47832447049751))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 688339998553290462583100424198) (.fork (leaf 4210967) (leaf 13745439023113))) (.fork (.fork (leaf 18143619768329) (leaf 693273020434023940974270644232)) (.fork (leaf 4227353) (leaf 4325657)))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4292891) (leaf 4325659))) (.fork (.fork (leaf 34636696870935) (leaf 708149458509379421723259224078)) (.fork (leaf 53328528793617) (leaf 53330676293663))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53328528777233) (.fork (leaf 53330676293661) (leaf 35736342700049))) (.fork (.fork (leaf 53328528744465) (leaf 53330676293657)) (.fork (leaf 53330676293649) (leaf 70925010083873)))) (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 30239321546759) (leaf 56628540153895))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 727958917284696619459446849542) (.fork (leaf 31339772715047) (leaf 4210983))) (.fork (.fork (leaf 4260135) (leaf 57728185999399)) (.fork (leaf 57727112241161) (leaf 57728186064937)))) (.fork (.fork (.fork (leaf 57728185999369) (leaf 732911281978543932467369508872)) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064))) (.fork (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)) (.fork (leaf 732911280207620468745741565960) (leaf 4227369))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 52] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [24, 28, 52] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [28, 4, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4276521) (leaf 4358441)) (.fork (leaf 4374825) (leaf 95111044505643))) (.fork (.fork (leaf 95111849812011) (leaf 95110776053773)) (.fork (leaf 95115071037483) (leaf 95111044505637)))) (.fork (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (leaf 95111849812005))) (.fork (.fork (leaf 95110776004621) (leaf 95115071037477)) (.fork (leaf 95111849811981) (leaf 95115071168557))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95115071037453) (.fork (leaf 96214716899367) (leaf 747768376060085867642511212558))) (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)))) (.fork (.fork (.fork (leaf 747768374289135386171611070478) (leaf 69826437963823)) (.fork (leaf 4210991) (leaf 4358447))) (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 26941189365777) (leaf 62125695688749))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35737416605737) (.fork (leaf 26941055115281) (leaf 62125695672361))) (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 62125695672337) (leaf 32439284441139)))) (.fork (.fork (.fork (leaf 63225610018867) (leaf 757673105447744466510940487698)) (.fork (leaf 4325683) (leaf 762625470141591779518863147028))) (.fork (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4325685))) (.fork (.fork (leaf 4358453) (leaf 34638307680279)) (.fork (leaf 30239992635415) (leaf 65424633258007)))) (.fork (.fork (.fork (leaf 35738356228151) (leaf 35737953558581)) (.fork (leaf 31339772813353) (leaf 35737953558569))) (.fork (.fork (leaf 31339772715033) (leaf 35737953542185)) (.fork (leaf 31339638497305) (leaf 35737953443865))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 67623924949019) (leaf 33539064504365)) (.fork (leaf 35738221977645) (leaf 35738221912093))) (.fork (.fork (leaf 68723839311917) (leaf 33538661785629)) (.fork (leaf 68723570810925) (leaf 35738356211759)))) (.fork (.fork (.fork (leaf 69823350956087) (leaf 69823350956079)) (.fork (leaf 69823350956063) (leaf 69823216705583))) (.fork (.fork (leaf 69823216672815) (leaf 69823216672799)) (.fork (leaf 69823216607263) (leaf 70927023349823))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 23, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 15, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35738356228129) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432))) (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)))) (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (leaf 4325697))) (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (leaf 54430590853123))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 807196751205662003570263212038))) (.fork (.fork (leaf 4260167) (leaf 817101480593356629586108497930)) (.fork (leaf 4211019) (leaf 4292939)))) (.fork (.fork (.fork (leaf 4309323) (leaf 4342091)) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590))) (.fork (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438)) (.fork (leaf 827006209981051255601953849414) (leaf 53332689952847))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 62128917192783))) (.fork (.fork (leaf 53331750412305) (leaf 62127843434513)) (.fork (leaf 62128917192721) (leaf 63227757764691)))) (.fork (.fork (.fork (leaf 836910939368709853920291733522) (leaf 4276563)) (.fork (leaf 841863304062557165278745624596) (leaf 53332555800661))) (.fork (.fork (leaf 846815668756404478836625424406) (leaf 846815667870933741150711365654)) (.fork (leaf 53332690018391) (leaf 4211031))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332287348821) (leaf 53332287348761)) (.fork (leaf 53332287332377) (leaf 851768033450220264447797690392))) (.fork (.fork (leaf 4342105) (leaf 51133398212635)) (.fork (leaf 52232909840411) (leaf 67626072629275)))) (.fork (.fork (.fork (leaf 53332555817045) (leaf 68725987057749)) (.fork (leaf 53332555767837) (leaf 53332690034775))) (.fork (.fork (leaf 69825498701915) (leaf 53332690001999)) (.fork (leaf 69825498701911) (leaf 69825498701903))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69825498701855) (.fork (leaf 69825364418639) (leaf 70927023611999))) (.fork (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)))) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)) (.fork (leaf 4227425) (leaf 4260193))) (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4366867) (leaf 4391265))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4243811))) (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (leaf 4391267)))) (.fork (.fork (.fork (leaf 59930430972003) (leaf 64328745918563)) (.fork (leaf 57731273482279) (leaf 61029808365607))) (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 62129454243881) (leaf 62129454227497))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 59930565173323) (.fork (leaf 67627146567755) (leaf 62129722712109))) (.fork (.fork (leaf 68726792478765) (leaf 62129722662957)) (.fork (leaf 68727060930605) (leaf 68726792429613)))) (.fork (.fork (.fork (leaf 69826572574827) (leaf 69826572574823)) (.fork (leaf 69826572574799) (leaf 69826572574767))) (.fork (.fork (leaf 62129856700463) (leaf 69826438094895)) (.fork (leaf 70927023743087) (leaf 62129856913489))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 911196409186092209084383756336) (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568))) (.fork (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)) (.fork (leaf 911196409186092210184164016208) (leaf 4227441)))) (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (leaf 4334095))) (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 64329148555315) (leaf 68727329415221))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 64329148440629) (.fork (leaf 68727329300565) (leaf 68727329169461))) (.fork (.fork (leaf 69826975162423) (leaf 4301323)) (.fork (leaf 69827377979507) (leaf 69827377979499)))) (.fork (.fork (.fork (leaf 69827377979483) (leaf 69827377979451)) (.fork (leaf 137997233135739) (leaf 137997233119347))) (.fork (.fork (leaf 137997233119339) (leaf 137997233119323)) (.fork (leaf 137997233119291) (leaf 70927023841403))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 42, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4243837) (leaf 4268551))) (.fork (.fork (leaf 69826438225983) (leaf 945862961526514563876414799934)) (.fork (leaf 4211071) (leaf 4235779)))) (.fork (.fork (.fork (leaf 70927023841377) (leaf 70927023841345)) (.fork (leaf 70927023743073) (leaf 70927023743041))) (.fork (.fork (leaf 70927023611969) (leaf 70926889525345)) (.fork (leaf 70926889525313) (leaf 70926889394241))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [55, 47, 31] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70926084087873) (.fork (leaf 74225961426947) (leaf 80823031193603))) (.fork (.fork (leaf 80823165411331) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4497955) (leaf 4505987))) (.fork (.fork (leaf 4538755) (leaf 4571523)) (.fork (leaf 960700713901814876047806603268) (leaf 4473221))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 73, 1] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 965653078595662189055595044870) (leaf 4407687))) (.fork (.fork (leaf 4473223) (leaf 84122371432583)) (.fork (leaf 110510650499207) (leaf 110511187370119)))) (.fork (.fork (.fork (leaf 84122371432581) (leaf 110510650499205)) (.fork (leaf 110511187370117) (leaf 110511187435657))) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 88520954880137)) (.fork (leaf 4424073) (leaf 85221748859011))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 111610833232003) (.fork (leaf 112711552868493) (leaf 112711552835717))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)))) (.fork (.fork (.fork (leaf 4456847) (leaf 88520417992721)) (.fork (leaf 114909770817673) (leaf 990414902064831194602836918288))) (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (leaf 4506001))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4538769) (.fork (leaf 4571537) (leaf 85222151577731))) (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 99516071190661) (leaf 1000319631452557347465475424276)))) (.fork (.fork (.fork (leaf 4473237) (leaf 100615582834823)) (.fork (leaf 118209782161559) (leaf 119307817394201))) (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 106115288539289)) (.fork (leaf 4473241) (leaf 120409073868827))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 108, 12] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 92, 96] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4407707) (leaf 4489627))) (.fork (.fork (leaf 4522395) (leaf 4571547)) (.fork (leaf 121506840682651) (leaf 105014166282395)))) (.fork (.fork (.fork (leaf 88521357598865) (leaf 106113677910169)) (.fork (leaf 88521223381137) (leaf 106113677893785))) (.fork (.fork (leaf 106113677861009) (leaf 124805644050563)) (.fork (leaf 124805778268291) (leaf 124806583574659))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 1039938548413022026771641434148) (leaf 4424101))) (.fork (.fork (leaf 100617059360903) (leaf 127005875298439)) (.fork (leaf 1044890912811712427400822308902) (leaf 4555175)))) (.fork (.fork (.fork (leaf 130303739125805) (leaf 97318390243373)) (.fork (leaf 103915728511021) (leaf 130304007577645))) (.fork (.fork (leaf 103915460010029) (leaf 130303739076653)) (.fork (leaf 1059748007188411278803332268172) (leaf 4489645))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 82 [81, 84, 90, 66, 114, 18] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131404458746027) (.fork (leaf 131403384971407) (leaf 131403384938639))) (.fork (.fork (leaf 96218475782191) (leaf 131403384741935)) (.fork (leaf 1064700371882249584611865772078) (leaf 106114751783085)))) (.fork (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 106114751766673) (leaf 132504104607917))) (.fork (.fork (leaf 132503030833297) (leaf 102816619602099)) (.fork (leaf 101717107974323) (leaf 134702322573461))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 122] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1079557465668652625654730358836) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756))) (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (leaf 136905640845493)))) (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174))) (.fork (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)) (.fork (leaf 1084492905179650891422031331382) (leaf 4407735))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136901614297269) (.fork (leaf 136902151184567) (leaf 136901614297241))) (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 136901614280857) (leaf 136902151184537)))) (.fork (.fork (.fork (leaf 138001528610971) (leaf 106115557138605)) (.fork (leaf 139101174472877) (leaf 139100905971885))) (.fork (.fork (leaf 139100905906333) (leaf 1099366924296454412649131900988)) (.fork (leaf 4489661) (leaf 106115691405487))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 90, 78, 126, 30] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 29 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691307167)) (.fork (leaf 1104319288916514748262167855166) (leaf 4407743))) (.fork (.fork (leaf 106115691323553) (leaf 1109271653573455062324326301760)) (.fork (leaf 4424129) (leaf 4456897)))) (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (leaf 4571585))) (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (leaf 124808194449539))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 88, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124808731320451) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (.fork (leaf 114912724066501) (leaf 118211393167559)) (.fork (leaf 113812943986823) (leaf 127008023060679)))) (.fork (.fork (.fork (leaf 118210990497927) (leaf 127007083520135)) (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231))) (.fork (.fork (leaf 119311441666247) (leaf 4407751)) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1129071441495703231432567619656) (.fork (leaf 1129071441200555326253214793800) (leaf 1129071441495734758279361364040))) (.fork (.fork (leaf 132506789224649) (leaf 136904835801289)) (.fork (leaf 4424137) (leaf 4456905)))) (.fork (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4587977) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 114912858317003) (leaf 4407755)) (.fork (leaf 4440523) (leaf 4489675))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4538827) (.fork (leaf 4587979) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (leaf 4424141)))) (.fork (.fork (.fork (leaf 4440525) (leaf 4489677)) (.fork (leaf 4506061) (leaf 4538829))) (.fork (.fork (leaf 4587981) (leaf 131405532717255)) (.fork (leaf 131405532717199) (leaf 131405532684431))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 119, 71] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132505178595533) (.fork (leaf 132505178595529) (leaf 114912858284177))) (.fork (.fork (leaf 132505178595473) (leaf 132505178579145)) (.fork (leaf 114912724066449) (leaf 132505178579089)))) (.fork (.fork (.fork (leaf 132505178546321) (leaf 1153833264669796396540917596242)) (.fork (leaf 4587987) (leaf 1163737994057491022556762914902))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 136905775325399)) (.fork (leaf 4587991) (leaf 136903762043081))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 136903761928345))) (.fork (.fork (leaf 121510733373595) (leaf 138003542139035)) (.fork (leaf 138003407790235) (leaf 139103053766861)))) (.fork (.fork (.fork (leaf 139103053652125) (leaf 1178595087991454503742496538716)) (.fork (leaf 4489693) (leaf 122610245099727))) (.fork (.fork (leaf 4563499) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (leaf 4440547))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103] (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235))) (.fork (.fork (leaf 4588003) (leaf 1198399711211152762293703704676)) (.fork (leaf 4440549) (leaf 4588005)))) (.fork (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 135805190037703) (leaf 136905372803303))) (.fork (.fork (leaf 136904835915977) (leaf 136905372803301)) (.fork (leaf 136904835899593) (leaf 136905372803273))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141303956250857) (.fork (leaf 138004750229731) (leaf 131407411962059))) (.fork (.fork (leaf 138004481728715) (leaf 139104127639725)) (.fork (leaf 139104396091565) (leaf 132507057627309)))) (.fork (.fork (.fork (leaf 139104127590573) (leaf 130307497500845)) (.fork (leaf 139104127393965) (leaf 132507192090831))) (.fork (.fork (leaf 132507192090799) (leaf 132507192058063)) (.fork (leaf 132507192058031) (leaf 132507191861423))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 126, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1223161534422098876556561989742) (leaf 4456943)) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064))) (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)))) (.fork (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (leaf 4506097))) (.fork (.fork (leaf 4530727) (leaf 4555249)) (.fork (leaf 4588017) (leaf 138005287166179))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139104933028083) (.fork (leaf 136905641320629) (leaf 139104933028069))) (.fork (.fork (leaf 139104933028021) (leaf 136905641205941)) (.fork (leaf 141304224751861) (leaf 136905775538391)))) (.fork (.fork (.fork (leaf 136905775538359) (leaf 136905775440055)) (.fork (leaf 136905775308983) (leaf 141303956300021))) (.fork (.fork (leaf 141303956283609) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1247920940039705221737177612408) (leaf 4424185))) (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4497955) (leaf 4522489)))) (.fork (.fork (.fork (leaf 4588025) (leaf 139105067229403)) (.fork (leaf 139105067229371) (leaf 139105067229307))) (.fork (.fork (leaf 139105067163835) (leaf 139105067163771)) (.fork (leaf 139105067032699) (leaf 139105066770555))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139105067245789) (.fork (leaf 1257824460501553204927940493436) (leaf 4440573))) (.fork (.fork (leaf 4465183) (leaf 4522493)) (.fork (leaf 4432411) (leaf 141304224751857)))) (.fork (.fork (.fork (leaf 141304224751809) (leaf 141304224686273)) (.fork (leaf 141303956250817) (leaf 1089541))) (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (leaf 1171471))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1302559) (leaf 1318945))) (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1384489) (leaf 1450033)))) (.fork (.fork (.fork (leaf 1515577) (leaf 1548349)) (.fork (leaf 1564735) (leaf 1581121))) (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1663051) (leaf 1695823))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 19 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753))) (.fork (.fork (leaf 1810525) (leaf 1876069)) (.fork (leaf 1908841) (leaf 1941613)))) (.fork (.fork (.fork (leaf 1957999) (leaf 1974385)) (.fork (leaf 2007157) (leaf 2023543))) (.fork (.fork (leaf 2072701) (leaf 2105473)) (.fork (leaf 84122370514961) (leaf 96216998600721))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 39 (by decide)),⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 11 (by decide)),(uniqueC h sub rfl (by decide) 7 22 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 137998441078801) (.fork (leaf 138000856997941) (leaf 138000991215671))) (.fork (.fork (leaf 9664815120) (leaf 1204235)) (.fork (leaf 12885426187) (leaf 13422362635)))) (.fork (.fork (.fork (leaf 13422911560) (leaf 13691347020)) (.fork (leaf 16107044875) (leaf 16107266160))) (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 9866182672) (leaf 10939924496))))) :=
  ⟨⟨⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 25 60 (by decide)),(uniqueC h sub rfl (by decide) 26 60 (by decide))⟩⟩,⟨⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 8 1 (by decide))⟩,⟨(jointC h 4 0 31 0 (by decide)),(jointC h 4 0 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 4 1 35 0 (by decide)),(jointC h 4 1 37 0 (by decide))⟩,⟨(jointC h 4 0 55 0 (by decide)),(jointC h 4 1 55 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 61 0 (by decide)),(jointC h 4 1 61 0 (by decide))⟩,⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 16 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 105562780467216))) (.fork (.fork (leaf 13087408144) (leaf 109960827043856)) (.fork (leaf 112159850332176) (leaf 116557896908816)))) (.fork (.fork (.fork (leaf 131951059927056) (leaf 138548129792016)) (.fork (leaf 1204259) (leaf 1335443))) (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 12215017526) (leaf 12886106176))))) :=
  ⟨⟨⟨(jointC h 7 0 22 0 (by decide)),⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 31 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 32 1 (by decide)),(jointC h 7 0 35 0 (by decide))⟩,⟨(jointC h 7 0 37 0 (by decide)),(jointC h 7 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 7 0 55 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩,⟨(jointC h 8 1 16 0 (by decide)),(jointC h 8 1 16 1 (by decide))⟩⟩,⟨⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩,⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 1 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13422977096) (leaf 13691412556))) (.fork (.fork (leaf 14228283476) (leaf 16107331696)) (.fork (leaf 16912638076) (leaf 12080930868)))) (.fork (.fork (.fork (leaf 12885426211) (leaf 12886237248)) (.fork (leaf 13422362659) (leaf 13423108168))) (.fork (.fork (leaf 13691543628) (leaf 14227767331)) (.fork (leaf 16107044899) (leaf 16107462768))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 32 0 (by decide)),(jointC h 8 1 32 1 (by decide))⟩,⟨(jointC h 8 1 35 0 (by decide)),(jointC h 8 1 37 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 55 0 (by decide))⟩,⟨(jointC h 8 1 61 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 16 0 31 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩,⟨(jointC h 16 0 35 0 (by decide)),(jointC h 16 1 35 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 37 0 (by decide)),(jointC h 16 0 41 0 (by decide))⟩,⟨(jointC h 16 0 55 0 (by decide)),(jointC h 16 1 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16912449571) (.fork (leaf 16912769148) (leaf 98967723868206))) (.fork (.fork (leaf 105564793733166) (leaf 11677491246)) (.fork (leaf 109962840309806) (leaf 116559910174766)))) (.fork (.fork (.fork (leaf 131953073193006) (leaf 138550143057966)) (.fork (leaf 105565196386356) (leaf 109963242962996))) (.fork (.fork (leaf 112162266251316) (leaf 116560312827956)) (.fork (leaf 131953475846196) (leaf 138550545711156))))) :=
  ⟨⟨⟨(jointC h 16 0 61 0 (by decide)),⟨(jointC h 16 1 61 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩,⟨(jointC h 22 0 35 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 22 0 55 0 (by decide)),(jointC h 22 0 61 0 (by decide))⟩,⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 37 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩,⟨(jointC h 25 0 55 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 105565330604086) (.fork (leaf 109963377180726) (leaf 112162400469046))) (.fork (.fork (leaf 116560447045686) (leaf 131953610063926)) (.fork (leaf 138550679928886) (leaf 13087801408)))) (.fork (.fork (.fork (leaf 109964048269376) (leaf 112163071557696)) (.fork (leaf 116561118134336) (leaf 131954281152576))) (.fork (.fork (leaf 138551351017536) (leaf 13422362691)) (.fork (leaf 13423370312) (leaf 13691805772))))) :=
  ⟨⟨⟨(jointC h 26 0 31 0 (by decide)),⟨(jointC h 26 0 35 0 (by decide)),(jointC h 26 0 37 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 41 0 (by decide)),(jointC h 26 0 55 0 (by decide))⟩,⟨(jointC h 26 0 61 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 31 0 35 0 (by decide)),(jointC h 31 0 37 0 (by decide))⟩,⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 61 0 (by decide)),(jointC h 32 0 35 0 (by decide))⟩,⟨(jointC h 32 1 35 0 (by decide)),(jointC h 32 1 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 16912449603))) (.fork (.fork (leaf 16913031292) (leaf 112163608428616)) (.fork (leaf 116561655005256) (leaf 117661166649416)))) (.fork (.fork (.fork (leaf 131954818023496) (leaf 138551887888456)) (.fork (leaf 116561923440716) (leaf 117661435084876))) (.fork (.fork (leaf 131955086458956) (leaf 138552156323916)) (.fork (leaf 131955623329876) (leaf 138552693194836))))) :=
  ⟨⟨⟨(jointC h 32 0 55 0 (by decide)),⟨(jointC h 32 1 55 0 (by decide)),(jointC h 32 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 32 1 61 0 (by decide)),(jointC h 35 0 37 0 (by decide))⟩,⟨(jointC h 35 0 41 0 (by decide)),(jointC h 35 0 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 35 0 55 0 (by decide)),(jointC h 35 0 61 0 (by decide))⟩,⟨(jointC h 37 0 41 0 (by decide)),(jointC h 37 0 42 0 (by decide))⟩⟩,⟨⟨(jointC h 37 0 55 0 (by decide)),(jointC h 37 0 61 0 (by decide))⟩,⟨(jointC h 41 0 55 0 (by decide)),(jointC h 41 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131955757547606) (.fork (leaf 138552827412566) (leaf 138554572243056))) (.fork (.fork (leaf 2236427) (leaf 2236555)) (.fork (leaf 2301963) (leaf 2433035)))) (.fork (.fork (.fork (leaf 2433163) (leaf 2482187)) (.fork (leaf 2531339) (leaf 2629643))) (.fork (.fork (leaf 2629771) (leaf 2744331)) (.fork (leaf 2891787) (leaf 3022859))))) :=
  ⟨⟨⟨(jointC h 42 0 55 0 (by decide)),⟨(jointC h 42 0 61 0 (by decide)),(jointC h 55 0 61 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 1 7 0 (by decide))⟩,⟨(endpointC h 4 0 11 0 (by decide)),(endpointC h 4 0 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 19 0 (by decide)),(endpointC h 4 0 22 0 (by decide))⟩,⟨(endpointC h 4 0 25 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 0 38 0 (by decide))⟩,⟨(endpointC h 4 0 47 0 (by decide)),(endpointC h 4 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3285003) (.fork (leaf 3285131) (leaf 3678219))) (.fork (.fork (leaf 3678347) (leaf 3776523)) (.fork (leaf 3776651) (leaf 4071435)))) (.fork (.fork (.fork (leaf 4071563) (leaf 4137099)) (.fork (leaf 18858770448) (leaf 19932512272))) (.fork (.fork (leaf 21543125008) (leaf 23690608656)) (.fork (leaf 24764350480) (leaf 30133059600))))) :=
  ⟨⟨⟨(endpointC h 4 0 7 1 (by decide)),⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 0 37 1 (by decide))⟩,⟨(endpointC h 4 1 37 1 (by decide)),(endpointC h 4 0 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 4 1 59 1 (by decide))⟩,⟨(endpointC h 7 0 11 0 (by decide)),(endpointC h 7 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 47 0 (by decide))⟩,⟨(endpointC h 7 0 55 0 (by decide)),(endpointC h 7 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30938365968) (.fork (leaf 33354285072) (leaf 33891155984))) (.fork (.fork (leaf 2236563) (leaf 2302099)) (.fork (leaf 2433171) (leaf 2531475)))) (.fork (.fork (.fork (leaf 2629779) (leaf 2891923)) (.fork (leaf 3022995) (leaf 3121299))) (.fork (.fork (leaf 3137683) (leaf 3350675)) (.fork (leaf 3514515) (leaf 3580051))))) :=
  ⟨⟨⟨(endpointC h 7 0 37 1 (by decide)),⟨(endpointC h 7 0 55 1 (by decide)),(endpointC h 7 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 7 0 (by decide)),(endpointC h 8 1 11 0 (by decide))⟩,⟨(endpointC h 8 1 19 0 (by decide)),(endpointC h 8 1 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 31 0 (by decide)),(endpointC h 8 1 47 0 (by decide))⟩,⟨(endpointC h 8 1 55 0 (by decide)),(endpointC h 8 1 61 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 62 0 (by decide)),(endpointC h 8 1 11 1 (by decide))⟩,⟨(endpointC h 8 1 21 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3596435) (.fork (leaf 3678355) (leaf 4071571))) (.fork (.fork (leaf 4137107) (leaf 2236451)) (.fork (leaf 2236579) (leaf 2301987)))) (.fork (.fork (.fork (leaf 2433059) (leaf 2433187)) (.fork (leaf 2482211) (leaf 2531363))) (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 2744355) (leaf 2891811))))) :=
  ⟨⟨⟨(endpointC h 8 1 26 1 (by decide)),⟨(endpointC h 8 1 31 1 (by decide)),(endpointC h 8 1 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 59 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩,⟨(endpointC h 16 1 7 0 (by decide)),(endpointC h 16 0 11 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩,⟨(endpointC h 16 0 22 0 (by decide)),(endpointC h 16 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩,⟨(endpointC h 16 0 38 0 (by decide)),(endpointC h 16 0 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3022883) (leaf 3285027)) (.fork (leaf 3285155) (leaf 3580067))) (.fork (.fork (leaf 3678243) (leaf 3678371)) (.fork (leaf 3776547) (leaf 3776675)))) (.fork (.fork (.fork (leaf 4071459) (leaf 4071587)) (.fork (leaf 18322145326) (leaf 21543370798))) (.fork (.fork (leaf 23690854446) (leaf 24764596270)) (.fork (leaf 26912079918) (leaf 30133305390))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 55 0 (by decide)),(endpointC h 16 0 7 1 (by decide))⟩,⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 31 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩,⟨(endpointC h 16 0 37 1 (by decide)),(endpointC h 16 1 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 55 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩,⟨(endpointC h 22 0 7 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 47 0 (by decide)),(endpointC h 22 0 55 0 (by decide))⟩,⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30938611758) (.fork (leaf 33354530862) (leaf 33891401774))) (.fork (.fork (leaf 34159837230) (leaf 18322194484)) (.fork (leaf 19932807220) (leaf 20335460404)))) (.fork (.fork (.fork (leaf 21543419956) (leaf 23690903604)) (.fork (leaf 26912129076) (leaf 30133354548))) (.fork (.fork (leaf 30938660916) (leaf 33354580020)) (.fork (leaf 19932823606) (leaf 21543436342))))) :=
  ⟨⟨⟨(endpointC h 22 0 37 1 (by decide)),⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 22 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 61 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩,⟨(endpointC h 25 0 19 0 (by decide)),(endpointC h 25 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 47 0 (by decide))⟩,⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 37 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩,⟨(endpointC h 26 0 19 0 (by decide)),(endpointC h 26 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 23690919990) (.fork (leaf 24764661814) (leaf 26912145462))) (.fork (.fork (leaf 30133370934) (leaf 30938677302)) (.fork (leaf 33354596406) (leaf 18322292800)))) (.fork (.fork (.fork (leaf 19932905536) (leaf 20335558720)) (.fork (leaf 21543518272) (leaf 22483042368))) (.fork (.fork (leaf 22885695552) (leaf 23691001920)) (.fork (leaf 24764743744) (leaf 25570050112))))) :=
  ⟨⟨⟨(endpointC h 26 0 47 0 (by decide)),⟨(endpointC h 26 0 55 0 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 31 1 (by decide)),(endpointC h 26 0 37 1 (by decide))⟩,⟨(endpointC h 26 0 55 1 (by decide)),(endpointC h 31 0 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 19 0 (by decide)),(endpointC h 31 0 22 0 (by decide))⟩,⟨(endpointC h 31 0 31 0 (by decide)),(endpointC h 31 0 38 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 41 0 (by decide)),(endpointC h 31 0 47 0 (by decide))⟩,⟨(endpointC h 31 0 55 0 (by decide)),(endpointC h 31 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25704267840) (.fork (leaf 26912227392) (leaf 30133452864))) (.fork (.fork (leaf 30670323776) (leaf 30938759232)) (.fork (leaf 33354678336) (leaf 33891549248)))) (.fork (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2302019) (leaf 2433091))) (.fork (.fork (leaf 2433219) (leaf 2482243)) (.fork (leaf 2531395) (leaf 2629699))))) :=
  ⟨⟨⟨(endpointC h 31 0 62 0 (by decide)),⟨(endpointC h 31 0 7 1 (by decide)),(endpointC h 31 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 35 1 (by decide)),(endpointC h 31 0 37 1 (by decide))⟩,⟨(endpointC h 31 0 55 1 (by decide)),(endpointC h 31 0 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩,⟨(endpointC h 32 0 11 0 (by decide)),(endpointC h 32 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 19 0 (by decide)),(endpointC h 32 0 22 0 (by decide))⟩,⟨(endpointC h 32 0 25 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2629827) (leaf 2744387)) (.fork (leaf 2891843) (leaf 3022915))) (.fork (.fork (leaf 3285059) (leaf 3285187)) (.fork (leaf 3678275) (leaf 3678403)))) (.fork (.fork (.fork (leaf 3743939) (leaf 3776579)) (.fork (leaf 3776707) (leaf 4071491))) (.fork (.fork (leaf 4071619) (leaf 4137155)) (.fork (leaf 18322358344) (leaf 19261882440))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 38 0 (by decide))⟩,⟨(endpointC h 32 0 47 0 (by decide)),(endpointC h 32 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 7 1 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩,⟨(endpointC h 32 0 31 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 0 37 1 (by decide))⟩,⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩,⟨(endpointC h 35 0 7 0 (by decide)),(endpointC h 35 0 14 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 19932971080) (.fork (leaf 20335624264) (leaf 20738277448))) (.fork (.fork (leaf 21543583816) (leaf 23691067464)) (.fork (leaf 24764809288) (leaf 26912292936)))) (.fork (.fork (.fork (leaf 30133518408) (leaf 30938824776)) (.fork (leaf 33354743880) (leaf 33891614792))) (.fork (.fork (leaf 34160050248) (leaf 21543616588)) (.fork (leaf 23691100236) (leaf 24764842060))))) :=
  ⟨⟨⟨(endpointC h 35 0 19 0 (by decide)),⟨(endpointC h 35 0 22 0 (by decide)),(endpointC h 35 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 31 0 (by decide)),(endpointC h 35 0 47 0 (by decide))⟩,⟨(endpointC h 35 0 55 0 (by decide)),(endpointC h 35 0 7 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 31 1 (by decide)),(endpointC h 35 0 37 1 (by decide))⟩,⟨(endpointC h 35 0 55 1 (by decide)),(endpointC h 35 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 61 1 (by decide)),(endpointC h 37 0 31 0 (by decide))⟩,⟨(endpointC h 37 0 47 0 (by decide)),(endpointC h 37 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33354776652) (.fork (leaf 33891647564) (leaf 34160083020))) (.fork (.fork (leaf 18322456660) (leaf 19933069396)) (.fork (leaf 20738375764) (leaf 21543682132)))) (.fork (.fork (.fork (leaf 22483206228) (leaf 23691165780)) (.fork (leaf 24764907604) (leaf 26912391252))) (.fork (.fork (leaf 30133616724) (leaf 30670487636)) (.fork (leaf 30938923092) (leaf 33354842196))))) :=
  ⟨⟨⟨(endpointC h 37 0 55 1 (by decide)),⟨(endpointC h 37 0 59 1 (by decide)),(endpointC h 37 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 7 0 (by decide)),(endpointC h 41 0 19 0 (by decide))⟩,⟨(endpointC h 41 0 25 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 38 0 (by decide)),(endpointC h 41 0 47 0 (by decide))⟩,⟨(endpointC h 41 0 55 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 41 0 35 1 (by decide))⟩,⟨(endpointC h 41 0 37 1 (by decide)),(endpointC h 41 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33891713108) (.fork (leaf 19933085782) (leaf 21543698518))) (.fork (.fork (leaf 26912407638) (leaf 30133633110)) (.fork (leaf 30938939478) (leaf 18322686064)))) (.fork (.fork (.fork (leaf 19933298800) (leaf 21543911536)) (.fork (leaf 23691395184) (leaf 26912620656))) (.fork (.fork (leaf 30133846128) (leaf 30670717040)) (.fork (leaf 30939152496) (leaf 33355071600))))) :=
  ⟨⟨⟨(endpointC h 41 0 59 1 (by decide)),⟨(endpointC h 42 0 19 0 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 7 1 (by decide)),(endpointC h 42 0 31 1 (by decide))⟩,⟨(endpointC h 42 0 37 1 (by decide)),(endpointC h 55 0 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 19 0 (by decide)),(endpointC h 55 0 31 0 (by decide))⟩,⟨(endpointC h 55 0 47 0 (by decide)),(endpointC h 55 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 31 1 (by decide)),(endpointC h 55 0 35 1 (by decide))⟩,⟨(endpointC h 55 0 37 1 (by decide)),(endpointC h 55 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33891942512) (leaf 18322784380)) (.fork (leaf 19933397116) (leaf 20336050300))) (.fork (.fork (leaf 21544009852) (leaf 22483533948)) (.fork (leaf 23691493500) (leaf 24765235324)))) (.fork (.fork (.fork (leaf 26912718972) (leaf 27449589884)) (.fork (leaf 28925984892) (leaf 29462855804))) (.fork (.fork (leaf 30670815356) (leaf 30939250812)) (.fork (leaf 33355169916) (leaf 33892040828))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 59 1 (by decide)),(endpointC h 61 0 7 0 (by decide))⟩,⟨(endpointC h 61 0 19 0 (by decide)),(endpointC h 61 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 31 0 (by decide)),(endpointC h 61 0 38 0 (by decide))⟩,⟨(endpointC h 61 0 47 0 (by decide)),(endpointC h 61 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 7 1 (by decide)),(endpointC h 61 0 11 1 (by decide))⟩,⟨(endpointC h 61 0 22 1 (by decide)),(endpointC h 61 0 26 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 35 1 (by decide)),(endpointC h 61 0 37 1 (by decide))⟩,⟨(endpointC h 61 0 55 1 (by decide)),(endpointC h 61 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 11545476112387) (leaf 643768717489364360317315907589)) (.fork (leaf 4243717) (leaf 4342021))))) (.fork (.fork (.fork (leaf 8246941245443) (.fork (leaf 21441080778755) (leaf 21441483431939))) (.fork (.fork (leaf 39033669476355) (leaf 39035280089091)) (.fork (leaf 13745036271623) (leaf 22541129293831)))) (.fork (.fork (.fork (leaf 22541666164743) (leaf 13745036271621)) (.fork (leaf 22541129293829) (leaf 22541666164741))) (.fork (.fork (leaf 22541666230281) (leaf 14844279480323)) (.fork (leaf 14844413698051) (leaf 41233498071043)))))) (.fork (.fork (.fork (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 25839664226311))) (.fork (.fork (leaf 43431850270727) (leaf 43432789811215)) (.fork (leaf 43433863553039) (leaf 668530539777937239348428750854)))) (.fork (.fork (.fork (leaf 44535522664463) (leaf 4210959)) (.fork (leaf 79720028971023) (leaf 673482905652448238364382035976))) (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704))))) (.fork (.fork (.fork (leaf 53331750035473) (.fork (leaf 4227345) (leaf 4260113))) (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (leaf 4374801)))) (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801187861) (leaf 46732801122309))) (.fork (.fork (leaf 683387635040034771392100712452) (leaf 64327134912533)) (.fork (leaf 4227349) (leaf 47832447049751))))))) (.fork (.fork (.fork (.fork (.fork (leaf 688339998553290462583100424198) (.fork (leaf 4210967) (leaf 13745439023113))) (.fork (.fork (leaf 18143619768329) (leaf 693273020434023940974270644232)) (.fork (leaf 4227353) (leaf 4325657)))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4292891) (leaf 4325659))) (.fork (.fork (leaf 34636696870935) (leaf 708149458509379421723259224078)) (.fork (leaf 53328528793617) (leaf 53330676293663))))) (.fork (.fork (.fork (leaf 53328528777233) (.fork (leaf 53330676293661) (leaf 35736342700049))) (.fork (.fork (leaf 53328528744465) (leaf 53330676293657)) (.fork (leaf 53330676293649) (leaf 70925010083873)))) (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 30239321546759) (leaf 56628540153895)))))) (.fork (.fork (.fork (.fork (leaf 727958917284696619459446849542) (.fork (leaf 31339772715047) (leaf 4210983))) (.fork (.fork (leaf 4260135) (leaf 57728185999399)) (.fork (leaf 57727112241161) (leaf 57728186064937)))) (.fork (.fork (.fork (leaf 57728185999369) (leaf 732911281978543932467369508872)) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064))) (.fork (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)) (.fork (leaf 732911280207620468745741565960) (leaf 4227369))))) (.fork (.fork (.fork (.fork (leaf 4276521) (leaf 4358441)) (.fork (leaf 4374825) (leaf 95111044505643))) (.fork (.fork (leaf 95111849812011) (leaf 95110776053773)) (.fork (leaf 95115071037483) (leaf 95111044505637)))) (.fork (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (leaf 95111849812005))) (.fork (.fork (leaf 95110776004621) (leaf 95115071037477)) (.fork (leaf 95111849811981) (leaf 95115071168557)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95115071037453) (.fork (leaf 96214716899367) (leaf 747768376060085867642511212558))) (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)))) (.fork (.fork (.fork (leaf 747768374289135386171611070478) (leaf 69826437963823)) (.fork (leaf 4210991) (leaf 4358447))) (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 26941189365777) (leaf 62125695688749))))) (.fork (.fork (.fork (leaf 35737416605737) (.fork (leaf 26941055115281) (leaf 62125695672361))) (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 62125695672337) (leaf 32439284441139)))) (.fork (.fork (.fork (leaf 63225610018867) (leaf 757673105447744466510940487698)) (.fork (leaf 4325683) (leaf 762625470141591779518863147028))) (.fork (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)))))) (.fork (.fork (.fork (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4325685))) (.fork (.fork (leaf 4358453) (leaf 34638307680279)) (.fork (leaf 30239992635415) (leaf 65424633258007)))) (.fork (.fork (.fork (leaf 35738356228151) (leaf 35737953558581)) (.fork (leaf 31339772813353) (leaf 35737953558569))) (.fork (.fork (leaf 31339772715033) (leaf 35737953542185)) (.fork (leaf 31339638497305) (leaf 35737953443865))))) (.fork (.fork (.fork (.fork (leaf 67623924949019) (leaf 33539064504365)) (.fork (leaf 35738221977645) (leaf 35738221912093))) (.fork (.fork (leaf 68723839311917) (leaf 33538661785629)) (.fork (leaf 68723570810925) (leaf 35738356211759)))) (.fork (.fork (.fork (leaf 69823350956087) (leaf 69823350956079)) (.fork (leaf 69823350956063) (leaf 69823216705583))) (.fork (.fork (leaf 69823216672815) (leaf 69823216672799)) (.fork (leaf 69823216607263) (leaf 70927023349823))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738356228129) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432))) (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)))) (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (leaf 4325697))) (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (leaf 54430590853123))))) (.fork (.fork (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 807196751205662003570263212038))) (.fork (.fork (leaf 4260167) (leaf 817101480593356629586108497930)) (.fork (leaf 4211019) (leaf 4292939)))) (.fork (.fork (.fork (leaf 4309323) (leaf 4342091)) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590))) (.fork (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438)) (.fork (leaf 827006209981051255601953849414) (leaf 53332689952847)))))) (.fork (.fork (.fork (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 62128917192783))) (.fork (.fork (leaf 53331750412305) (leaf 62127843434513)) (.fork (leaf 62128917192721) (leaf 63227757764691)))) (.fork (.fork (.fork (leaf 836910939368709853920291733522) (leaf 4276563)) (.fork (leaf 841863304062557165278745624596) (leaf 53332555800661))) (.fork (.fork (leaf 846815668756404478836625424406) (leaf 846815667870933741150711365654)) (.fork (leaf 53332690018391) (leaf 4211031))))) (.fork (.fork (.fork (.fork (leaf 53332287348821) (leaf 53332287348761)) (.fork (leaf 53332287332377) (leaf 851768033450220264447797690392))) (.fork (.fork (leaf 4342105) (leaf 51133398212635)) (.fork (leaf 52232909840411) (leaf 67626072629275)))) (.fork (.fork (.fork (leaf 53332555817045) (leaf 68725987057749)) (.fork (leaf 53332555767837) (leaf 53332690034775))) (.fork (.fork (leaf 69825498701915) (leaf 53332690001999)) (.fork (leaf 69825498701911) (leaf 69825498701903))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69825498701855) (.fork (leaf 69825364418639) (leaf 70927023611999))) (.fork (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)))) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)) (.fork (leaf 4227425) (leaf 4260193))) (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4366867) (leaf 4391265))))) (.fork (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4243811))) (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (leaf 4391267)))) (.fork (.fork (.fork (leaf 59930430972003) (leaf 64328745918563)) (.fork (leaf 57731273482279) (leaf 61029808365607))) (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 62129454243881) (leaf 62129454227497)))))) (.fork (.fork (.fork (.fork (leaf 59930565173323) (.fork (leaf 67627146567755) (leaf 62129722712109))) (.fork (.fork (leaf 68726792478765) (leaf 62129722662957)) (.fork (leaf 68727060930605) (leaf 68726792429613)))) (.fork (.fork (.fork (leaf 69826572574827) (leaf 69826572574823)) (.fork (leaf 69826572574799) (leaf 69826572574767))) (.fork (.fork (leaf 62129856700463) (leaf 69826438094895)) (.fork (leaf 70927023743087) (leaf 62129856913489))))) (.fork (.fork (.fork (leaf 911196409186092209084383756336) (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568))) (.fork (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)) (.fork (leaf 911196409186092210184164016208) (leaf 4227441)))) (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (leaf 4334095))) (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 64329148555315) (leaf 68727329415221))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64329148440629) (.fork (leaf 68727329300565) (leaf 68727329169461))) (.fork (.fork (leaf 69826975162423) (leaf 4301323)) (.fork (leaf 69827377979507) (leaf 69827377979499)))) (.fork (.fork (.fork (leaf 69827377979483) (leaf 69827377979451)) (.fork (leaf 137997233135739) (leaf 137997233119347))) (.fork (.fork (leaf 137997233119339) (leaf 137997233119323)) (.fork (leaf 137997233119291) (leaf 70927023841403))))) (.fork (.fork (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4243837) (leaf 4268551))) (.fork (.fork (leaf 69826438225983) (leaf 945862961526514563876414799934)) (.fork (leaf 4211071) (leaf 4235779)))) (.fork (.fork (.fork (leaf 70927023841377) (leaf 70927023841345)) (.fork (leaf 70927023743073) (leaf 70927023743041))) (.fork (.fork (leaf 70927023611969) (leaf 70926889525345)) (.fork (leaf 70926889525313) (leaf 70926889394241)))))) (.fork (.fork (.fork (.fork (leaf 70926084087873) (.fork (leaf 74225961426947) (leaf 80823031193603))) (.fork (.fork (leaf 80823165411331) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4497955) (leaf 4505987))) (.fork (.fork (leaf 4538755) (leaf 4571523)) (.fork (leaf 960700713901814876047806603268) (leaf 4473221))))) (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 965653078595662189055595044870) (leaf 4407687))) (.fork (.fork (leaf 4473223) (leaf 84122371432583)) (.fork (leaf 110510650499207) (leaf 110511187370119)))) (.fork (.fork (.fork (leaf 84122371432581) (leaf 110510650499205)) (.fork (leaf 110511187370117) (leaf 110511187435657))) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 88520954880137)) (.fork (leaf 4424073) (leaf 85221748859011)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 111610833232003) (.fork (leaf 112711552868493) (leaf 112711552835717))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)))) (.fork (.fork (.fork (leaf 4456847) (leaf 88520417992721)) (.fork (leaf 114909770817673) (leaf 990414902064831194602836918288))) (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (leaf 4506001))))) (.fork (.fork (.fork (leaf 4538769) (.fork (leaf 4571537) (leaf 85222151577731))) (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 99516071190661) (leaf 1000319631452557347465475424276)))) (.fork (.fork (.fork (leaf 4473237) (leaf 100615582834823)) (.fork (leaf 118209782161559) (leaf 119307817394201))) (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 106115288539289)) (.fork (leaf 4473241) (leaf 120409073868827)))))) (.fork (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4407707) (leaf 4489627))) (.fork (.fork (leaf 4522395) (leaf 4571547)) (.fork (leaf 121506840682651) (leaf 105014166282395)))) (.fork (.fork (.fork (leaf 88521357598865) (leaf 106113677910169)) (.fork (leaf 88521223381137) (leaf 106113677893785))) (.fork (.fork (leaf 106113677861009) (leaf 124805644050563)) (.fork (leaf 124805778268291) (leaf 124806583574659))))) (.fork (.fork (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 1039938548413022026771641434148) (leaf 4424101))) (.fork (.fork (leaf 100617059360903) (leaf 127005875298439)) (.fork (leaf 1044890912811712427400822308902) (leaf 4555175)))) (.fork (.fork (.fork (leaf 130303739125805) (leaf 97318390243373)) (.fork (leaf 103915728511021) (leaf 130304007577645))) (.fork (.fork (leaf 103915460010029) (leaf 130303739076653)) (.fork (leaf 1059748007188411278803332268172) (leaf 4489645))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131404458746027) (.fork (leaf 131403384971407) (leaf 131403384938639))) (.fork (.fork (leaf 96218475782191) (leaf 131403384741935)) (.fork (leaf 1064700371882249584611865772078) (leaf 106114751783085)))) (.fork (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 106114751766673) (leaf 132504104607917))) (.fork (.fork (leaf 132503030833297) (leaf 102816619602099)) (.fork (leaf 101717107974323) (leaf 134702322573461))))) (.fork (.fork (.fork (leaf 1079557465668652625654730358836) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756))) (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (leaf 136905640845493)))) (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174))) (.fork (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)) (.fork (leaf 1084492905179650891422031331382) (leaf 4407735)))))) (.fork (.fork (.fork (.fork (leaf 136901614297269) (.fork (leaf 136902151184567) (leaf 136901614297241))) (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 136901614280857) (leaf 136902151184537)))) (.fork (.fork (.fork (leaf 138001528610971) (leaf 106115557138605)) (.fork (leaf 139101174472877) (leaf 139100905971885))) (.fork (.fork (leaf 139100905906333) (leaf 1099366924296454412649131900988)) (.fork (leaf 4489661) (leaf 106115691405487))))) (.fork (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691307167)) (.fork (leaf 1104319288916514748262167855166) (leaf 4407743))) (.fork (.fork (leaf 106115691323553) (leaf 1109271653573455062324326301760)) (.fork (leaf 4424129) (leaf 4456897)))) (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (leaf 4571585))) (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (leaf 124808194449539)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124808731320451) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (.fork (leaf 114912724066501) (leaf 118211393167559)) (.fork (leaf 113812943986823) (leaf 127008023060679)))) (.fork (.fork (.fork (leaf 118210990497927) (leaf 127007083520135)) (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231))) (.fork (.fork (leaf 119311441666247) (leaf 4407751)) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520))))) (.fork (.fork (.fork (leaf 1129071441495703231432567619656) (.fork (leaf 1129071441200555326253214793800) (leaf 1129071441495734758279361364040))) (.fork (.fork (leaf 132506789224649) (leaf 136904835801289)) (.fork (leaf 4424137) (leaf 4456905)))) (.fork (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4587977) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 114912858317003) (leaf 4407755)) (.fork (leaf 4440523) (leaf 4489675)))))) (.fork (.fork (.fork (.fork (leaf 4538827) (.fork (leaf 4587979) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (leaf 4424141)))) (.fork (.fork (.fork (leaf 4440525) (leaf 4489677)) (.fork (leaf 4506061) (leaf 4538829))) (.fork (.fork (leaf 4587981) (leaf 131405532717255)) (.fork (leaf 131405532717199) (leaf 131405532684431))))) (.fork (.fork (.fork (leaf 132505178595533) (.fork (leaf 132505178595529) (leaf 114912858284177))) (.fork (.fork (leaf 132505178595473) (leaf 132505178579145)) (.fork (leaf 114912724066449) (leaf 132505178579089)))) (.fork (.fork (.fork (leaf 132505178546321) (leaf 1153833264669796396540917596242)) (.fork (leaf 4587987) (leaf 1163737994057491022556762914902))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 136905775325399)) (.fork (leaf 4587991) (leaf 136903762043081))))))) (.fork (.fork (.fork (.fork (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 136903761928345))) (.fork (.fork (leaf 121510733373595) (leaf 138003542139035)) (.fork (leaf 138003407790235) (leaf 139103053766861)))) (.fork (.fork (.fork (leaf 139103053652125) (leaf 1178595087991454503742496538716)) (.fork (leaf 4489693) (leaf 122610245099727))) (.fork (.fork (leaf 4563499) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (leaf 4440547))))) (.fork (.fork (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235))) (.fork (.fork (leaf 4588003) (leaf 1198399711211152762293703704676)) (.fork (leaf 4440549) (leaf 4588005)))) (.fork (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 135805190037703) (leaf 136905372803303))) (.fork (.fork (leaf 136904835915977) (leaf 136905372803301)) (.fork (leaf 136904835899593) (leaf 136905372803273)))))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (.fork (leaf 138004750229731) (leaf 131407411962059))) (.fork (.fork (leaf 138004481728715) (leaf 139104127639725)) (.fork (leaf 139104396091565) (leaf 132507057627309)))) (.fork (.fork (.fork (leaf 139104127590573) (leaf 130307497500845)) (.fork (leaf 139104127393965) (leaf 132507192090831))) (.fork (.fork (leaf 132507192090799) (leaf 132507192058063)) (.fork (leaf 132507192058031) (leaf 132507191861423))))) (.fork (.fork (.fork (.fork (leaf 1223161534422098876556561989742) (leaf 4456943)) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064))) (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)))) (.fork (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (leaf 4506097))) (.fork (.fork (leaf 4530727) (leaf 4555249)) (.fork (leaf 4588017) (leaf 138005287166179)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139104933028083) (.fork (leaf 136905641320629) (leaf 139104933028069))) (.fork (.fork (leaf 139104933028021) (leaf 136905641205941)) (.fork (leaf 141304224751861) (leaf 136905775538391)))) (.fork (.fork (.fork (leaf 136905775538359) (leaf 136905775440055)) (.fork (leaf 136905775308983) (leaf 141303956300021))) (.fork (.fork (leaf 141303956283609) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432))))) (.fork (.fork (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1247920940039705221737177612408) (leaf 4424185))) (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4497955) (leaf 4522489)))) (.fork (.fork (.fork (leaf 4588025) (leaf 139105067229403)) (.fork (leaf 139105067229371) (leaf 139105067229307))) (.fork (.fork (leaf 139105067163835) (leaf 139105067163771)) (.fork (leaf 139105067032699) (leaf 139105066770555)))))) (.fork (.fork (.fork (.fork (leaf 139105067245789) (.fork (leaf 1257824460501553204927940493436) (leaf 4440573))) (.fork (.fork (leaf 4465183) (leaf 4522493)) (.fork (leaf 4432411) (leaf 141304224751857)))) (.fork (.fork (.fork (leaf 141304224751809) (leaf 141304224686273)) (.fork (leaf 141303956250817) (leaf 1089541))) (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (leaf 1171471))))) (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1302559) (leaf 1318945))) (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1384489) (leaf 1450033)))) (.fork (.fork (.fork (leaf 1515577) (leaf 1548349)) (.fork (leaf 1564735) (leaf 1581121))) (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1663051) (leaf 1695823))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753))) (.fork (.fork (leaf 1810525) (leaf 1876069)) (.fork (leaf 1908841) (leaf 1941613)))) (.fork (.fork (.fork (leaf 1957999) (leaf 1974385)) (.fork (leaf 2007157) (leaf 2023543))) (.fork (.fork (leaf 2072701) (leaf 2105473)) (.fork (leaf 84122370514961) (leaf 96216998600721))))) (.fork (.fork (.fork (leaf 137998441078801) (.fork (leaf 138000856997941) (leaf 138000991215671))) (.fork (.fork (leaf 9664815120) (leaf 1204235)) (.fork (leaf 12885426187) (leaf 13422362635)))) (.fork (.fork (.fork (leaf 13422911560) (leaf 13691347020)) (.fork (leaf 16107044875) (leaf 16107266160))) (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 9866182672) (leaf 10939924496)))))) (.fork (.fork (.fork (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 105562780467216))) (.fork (.fork (leaf 13087408144) (leaf 109960827043856)) (.fork (leaf 112159850332176) (leaf 116557896908816)))) (.fork (.fork (.fork (leaf 131951059927056) (leaf 138548129792016)) (.fork (leaf 1204259) (leaf 1335443))) (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 12215017526) (leaf 12886106176))))) (.fork (.fork (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13422977096) (leaf 13691412556))) (.fork (.fork (leaf 14228283476) (leaf 16107331696)) (.fork (leaf 16912638076) (leaf 12080930868)))) (.fork (.fork (.fork (leaf 12885426211) (leaf 12886237248)) (.fork (leaf 13422362659) (leaf 13423108168))) (.fork (.fork (leaf 13691543628) (leaf 14227767331)) (.fork (leaf 16107044899) (leaf 16107462768))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16912449571) (.fork (leaf 16912769148) (leaf 98967723868206))) (.fork (.fork (leaf 105564793733166) (leaf 11677491246)) (.fork (leaf 109962840309806) (leaf 116559910174766)))) (.fork (.fork (.fork (leaf 131953073193006) (leaf 138550143057966)) (.fork (leaf 105565196386356) (leaf 109963242962996))) (.fork (.fork (leaf 112162266251316) (leaf 116560312827956)) (.fork (leaf 131953475846196) (leaf 138550545711156))))) (.fork (.fork (.fork (leaf 105565330604086) (.fork (leaf 109963377180726) (leaf 112162400469046))) (.fork (.fork (leaf 116560447045686) (leaf 131953610063926)) (.fork (leaf 138550679928886) (leaf 13087801408)))) (.fork (.fork (.fork (leaf 109964048269376) (leaf 112163071557696)) (.fork (leaf 116561118134336) (leaf 131954281152576))) (.fork (.fork (leaf 138551351017536) (leaf 13422362691)) (.fork (leaf 13423370312) (leaf 13691805772)))))) (.fork (.fork (.fork (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 16912449603))) (.fork (.fork (leaf 16913031292) (leaf 112163608428616)) (.fork (leaf 116561655005256) (leaf 117661166649416)))) (.fork (.fork (.fork (leaf 131954818023496) (leaf 138551887888456)) (.fork (leaf 116561923440716) (leaf 117661435084876))) (.fork (.fork (leaf 131955086458956) (leaf 138552156323916)) (.fork (leaf 131955623329876) (leaf 138552693194836))))) (.fork (.fork (.fork (leaf 131955757547606) (.fork (leaf 138552827412566) (leaf 138554572243056))) (.fork (.fork (leaf 2236427) (leaf 2236555)) (.fork (leaf 2301963) (leaf 2433035)))) (.fork (.fork (.fork (leaf 2433163) (leaf 2482187)) (.fork (leaf 2531339) (leaf 2629643))) (.fork (.fork (leaf 2629771) (leaf 2744331)) (.fork (leaf 2891787) (leaf 3022859))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3285003) (.fork (leaf 3285131) (leaf 3678219))) (.fork (.fork (leaf 3678347) (leaf 3776523)) (.fork (leaf 3776651) (leaf 4071435)))) (.fork (.fork (.fork (leaf 4071563) (leaf 4137099)) (.fork (leaf 18858770448) (leaf 19932512272))) (.fork (.fork (leaf 21543125008) (leaf 23690608656)) (.fork (leaf 24764350480) (leaf 30133059600))))) (.fork (.fork (.fork (leaf 30938365968) (.fork (leaf 33354285072) (leaf 33891155984))) (.fork (.fork (leaf 2236563) (leaf 2302099)) (.fork (leaf 2433171) (leaf 2531475)))) (.fork (.fork (.fork (leaf 2629779) (leaf 2891923)) (.fork (leaf 3022995) (leaf 3121299))) (.fork (.fork (leaf 3137683) (leaf 3350675)) (.fork (leaf 3514515) (leaf 3580051)))))) (.fork (.fork (.fork (.fork (leaf 3596435) (.fork (leaf 3678355) (leaf 4071571))) (.fork (.fork (leaf 4137107) (leaf 2236451)) (.fork (leaf 2236579) (leaf 2301987)))) (.fork (.fork (.fork (leaf 2433059) (leaf 2433187)) (.fork (leaf 2482211) (leaf 2531363))) (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 2744355) (leaf 2891811))))) (.fork (.fork (.fork (.fork (leaf 3022883) (leaf 3285027)) (.fork (leaf 3285155) (leaf 3580067))) (.fork (.fork (leaf 3678243) (leaf 3678371)) (.fork (leaf 3776547) (leaf 3776675)))) (.fork (.fork (.fork (leaf 4071459) (leaf 4071587)) (.fork (leaf 18322145326) (leaf 21543370798))) (.fork (.fork (leaf 23690854446) (leaf 24764596270)) (.fork (leaf 26912079918) (leaf 30133305390)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30938611758) (.fork (leaf 33354530862) (leaf 33891401774))) (.fork (.fork (leaf 34159837230) (leaf 18322194484)) (.fork (leaf 19932807220) (leaf 20335460404)))) (.fork (.fork (.fork (leaf 21543419956) (leaf 23690903604)) (.fork (leaf 26912129076) (leaf 30133354548))) (.fork (.fork (leaf 30938660916) (leaf 33354580020)) (.fork (leaf 19932823606) (leaf 21543436342))))) (.fork (.fork (.fork (leaf 23690919990) (.fork (leaf 24764661814) (leaf 26912145462))) (.fork (.fork (leaf 30133370934) (leaf 30938677302)) (.fork (leaf 33354596406) (leaf 18322292800)))) (.fork (.fork (.fork (leaf 19932905536) (leaf 20335558720)) (.fork (leaf 21543518272) (leaf 22483042368))) (.fork (.fork (leaf 22885695552) (leaf 23691001920)) (.fork (leaf 24764743744) (leaf 25570050112)))))) (.fork (.fork (.fork (.fork (leaf 25704267840) (.fork (leaf 26912227392) (leaf 30133452864))) (.fork (.fork (leaf 30670323776) (leaf 30938759232)) (.fork (leaf 33354678336) (leaf 33891549248)))) (.fork (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2302019) (leaf 2433091))) (.fork (.fork (leaf 2433219) (leaf 2482243)) (.fork (leaf 2531395) (leaf 2629699))))) (.fork (.fork (.fork (.fork (leaf 2629827) (leaf 2744387)) (.fork (leaf 2891843) (leaf 3022915))) (.fork (.fork (leaf 3285059) (leaf 3285187)) (.fork (leaf 3678275) (leaf 3678403)))) (.fork (.fork (.fork (leaf 3743939) (leaf 3776579)) (.fork (leaf 3776707) (leaf 4071491))) (.fork (.fork (leaf 4071619) (leaf 4137155)) (.fork (leaf 18322358344) (leaf 19261882440))))))) (.fork (.fork (.fork (.fork (.fork (leaf 19932971080) (.fork (leaf 20335624264) (leaf 20738277448))) (.fork (.fork (leaf 21543583816) (leaf 23691067464)) (.fork (leaf 24764809288) (leaf 26912292936)))) (.fork (.fork (.fork (leaf 30133518408) (leaf 30938824776)) (.fork (leaf 33354743880) (leaf 33891614792))) (.fork (.fork (leaf 34160050248) (leaf 21543616588)) (.fork (leaf 23691100236) (leaf 24764842060))))) (.fork (.fork (.fork (leaf 33354776652) (.fork (leaf 33891647564) (leaf 34160083020))) (.fork (.fork (leaf 18322456660) (leaf 19933069396)) (.fork (leaf 20738375764) (leaf 21543682132)))) (.fork (.fork (.fork (leaf 22483206228) (leaf 23691165780)) (.fork (leaf 24764907604) (leaf 26912391252))) (.fork (.fork (leaf 30133616724) (leaf 30670487636)) (.fork (leaf 30938923092) (leaf 33354842196)))))) (.fork (.fork (.fork (.fork (leaf 33891713108) (.fork (leaf 19933085782) (leaf 21543698518))) (.fork (.fork (leaf 26912407638) (leaf 30133633110)) (.fork (leaf 30938939478) (leaf 18322686064)))) (.fork (.fork (.fork (leaf 19933298800) (leaf 21543911536)) (.fork (leaf 23691395184) (leaf 26912620656))) (.fork (.fork (leaf 30133846128) (leaf 30670717040)) (.fork (leaf 30939152496) (leaf 33355071600))))) (.fork (.fork (.fork (.fork (leaf 33891942512) (leaf 18322784380)) (.fork (leaf 19933397116) (leaf 20336050300))) (.fork (.fork (leaf 21544009852) (leaf 22483533948)) (.fork (leaf 23691493500) (leaf 24765235324)))) (.fork (.fork (.fork (leaf 26912718972) (leaf 27449589884)) (.fork (leaf 28925984892) (leaf 29462855804))) (.fork (.fork (leaf 30670815356) (leaf 30939250812)) (.fork (leaf 33355169916) (leaf 33892040828)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [290172303541414093430067200,43893531317140859200334999466348546,29856945013238511299420266272559113,2436488464164506157716462047245,244597423605448176702958263867608043539,20771693305280312827445610525757463,2535586541190792238241093783576,22068717640356341833933166460801055,1393950779636204861231138975652322934689833,2070030404437952951942418763824,204715715923834479875035254791665913910,42512821916204311943080085215842365,3763488851832612090560235606083,180786690887057399296261375476134842437,4536095224758256227553485590598,32886730854116157514563312765433374896712696565834,40161567950068951842328705229721677,204715716399240931661029344854877540432,43567269502090665129625028923592787,252573765581478272060221599536183152731,27499577308527672204118863030860523628365962723393122745929623675430277277,20771485298711682736296312020930721,28383337859998468175792570459080450501742188360498637464382246093648597174,17525824332698954829484502415052985,196739373710084838569004015051107209402,244597423595527730689204753130610757820,180786691055417244786286724495748370622,2099724037172268210778203918528,233962301555033768375663631139632320706,3169205089899514502266808701123,334986226631124635566015735788138664132,3644650234838908657026756776133,3644650234838908665822849798342,41216362200273177183272971102195913,147387617482,42269670743487100654289191162679500,149531234509,129667010766,146314006735,139865002192,29856826167367962444069992996016337,3347527697054309484932488564946,129667797204,146311647445,3644632100508856551023087980760,26854801702185222375792807223038171,233962301564917945434128989302559871196,37930991825220477128926,303083537579696611855188474320744878303,212692057929625910616795628322530791649,329668097554835392535778668967513034978,6154882267793533346930356730734165266135311712500276596965,3169281252668872079474821173483,20771574467875786934626448950464756,25962752021863400093065534578921719,212692057335377215059369014069516308729,20528096378630978767029331365859582,24016036828635119678110564402598144,36749823655796004884737,20528264717921630841987060077302023,1677052416958728821389690702792685037326626,745360362124555006494303909304711027249035682002538864,3169205088866370713557492830577,165503815042186733374693632004379283828,209004190203027195483829063202642501465242642108880671530757198197,90986193858357802539151526713162211401121517048196,11927483071150050250929978864832903,1911574080295048211058429301131,43162096766047774152942870219264417,15361071409023029862233839076105969623951319812783399079499147868552924569148437139923,566723505994064816253846585027345637053629189821721151638653213867134962790744572862043898915927665775095,2204319614262384646723385664264143882528978953298964924822766465925642504264061853472155767295]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 585472510888709368274981596587048884412210605056933087262313826428996470690370282508492577151037876017588577478270950369605200953505666682885320370741229026115742754198105604651172675836127415329252640738387941467274264198376608557424739556659772485708889850347699544019706723647130866608242942917942477188752109557902614640589538336503241783690464617643187255470138466613979721681785032709695471918257723894280896841686757469099917401611094850272711083239167233037339082961571595623861055173640055684428729571941096904338174286286970278402730201008054186715370641873521558458285126495037840891245725336399114398535046463456971595486524662736283456026155542590189546754231719096838572549682054097655098794510560421968457225195356724998093699848018517315877530644593276617436302567463379857786983348347111689280806688876355067786055175252361393875046935932178326275827858442983690033642043982539170581049045974918841468302917858779251785538579962411844517907045330757400666050893742326694528589302909786410323519210074725757768344055726822834358911679909299072597347133992267893039724292163139166387718690834391819411946616980496224897323844137434641311795330549453497808995157137589764729590494748735013649460588844811726811196604451408302997341312164299459344663191736793648013606348049841020354326394895248648972226095440333428276865558873732325300290514989671654721945516845753699198135716976455349184501417767100783710444278685372555513218180467291627284753953984763226703689215818832193265035052083457052692452121912159566909380349349646320607945961892289777381914828350833891287405357353793603148294775409981855985832009179860881241079965670168101692176296980220759321410220834491077764508626631383069990836193071776020133221500548767521702430932817694463751691032133864067479885773246782001416509299023865412379755724379285314141831404982511441142722544467930045323217565104220146682422889920873874554374091635365485403823820746364947484658743859277344549044599679929009977655590853791274728986552838623879729540441182114634141228801255807237637358482809208993201042454733902020112570705147726276758441935761885120252706236635438439227537396942480484355518929194824054772282566368397775361015269191902220736609328666503529560770796096213964586641403310518691712490630407210212079513471219217722824654919446035249839932500842771075791081496293839538880508771443544922372177314532392343191502636585057245672661097597994675899387893624745716761642800852670163748559227178005664393022368358762548000437566844429625456376252793931969016307930483541579736567956172180769228055772479911315955802346278461194700062822591247607428265032343913892305040184937613336636463975199370905585531307212573510884693479992180466768096176894823437382226057393586608389202585787593599574231098296168165725894824186545817778378674238716561399372185423241161799110920702912152879598999236294177016142684637806824291358937445405896835131181214099562819122792601603801670322869661785354084154917848413420316191176496315959751571601807458977894059171824731078987420830886002771354718298255078663914710631000815227020772174)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [24989711368122979023220606944547492,751328401830199965595201289394025873053751355124290227,43242750948432238402841872903017233,29858083935000943687662457752916838,4075425880011643706634710674311748682770495181202913743793021499749287812782653741088090301481556809861784295936821924711,4700814522360816914288995351122488276931977839815463311904502788784992891588308216666638296768587573332900473783367865194,297767842154862020708585894520412967789,29856945013238511299349896722158446,212690516010896621932307325074059301745,25962722349988821341376621411570548,2911758290802637286683556647800,1408686132440504643367843137582360347268087659443935220276670276594550542242334784650190857495123653577226901869990758905784937059194,25962603507745050016945417319125884,2341300881777161219535163002771723456516989,149533594494,244597424051106590845695162835050861440,244597423605431251003163465779297948546,122047429718497046194311240301905140033911867413383,42594189297145527381072347183256457,24015016763624158979734246875468684,212692057483966287548203083734434747278,4912455596463820795857493037967,329669314529129430118844100839923422097,5618723658712022668421256117011210755685969475714630664531036112371133866237795135840810764414554653934724157440341939090,329669314529127012267078770800868201363,196739374274643526250824648695112405910,41945152189828673927506035142103959,94535416946571769040725922489343438375232672700367845268681103356531723349642759814937145304297357289242836828348848601572349445891229324184,2733473160643470340087429075865,204715715923870748239973569215937516443,3268289863133308068728265839516,40242687689799242288995239051301791,291121134486348403863161126539186869152,5538028350021806774994508642886116634613166169688717429755078007479238628049768848508634347124550346702352183316193579938,204715715824799277322554708348766393251,1481023850745307100354381416260042962178980,380176407275923842260080016913644009504578146004177832,11539956796951374457636586468342770267546775080650595398500422262233635020817291551642360018948234653675539930966659832551564998785209260,1644360053834124834132871930343372253205421,42837340469862738669863241236419507,43486615319706200879726026239841205,5527941436435529788316165408942604248082293241717578266199179281185475679608515614734416331149133316869631253826288849849,5568289090780637735029539146005151308618694894730534883587158333631423298702528758400504539794135470485817240888363029434,43812262964150707576747827131454396,44461537770465313090048810666562493,45110475893359959425771834543510463,45434994447018386152554990564086720,138791064513,138792375234,138790015939,138790278084,138790802373,138791982022,138792113095,138793685960,41944676733798531495709248820712393,41944914447302065171209562179834826,139867362251,42269195287456958222492404841288653,145238496206,145237971920,145238234065,145238627282,5457333041331590881567761168761022513540362863662804194979119902587343389861742561176457929834546039469980209192045220819,5457333041331590881567761369083146892143590348944904185770215939405067346193992613318761966020379548041305776467659035604,146312369109,146312434646,146313221079,140938351576,140939727833,42593713841115384949275560861864922,142011306971,142014452700,42918232394773811676058716882441181,42918707850803954107855503203832798,143087670239,143085048800,143086949346,143087408099,144158790628,144159577061,144160363494,147384472551,147385390056,147386045417,147384341484,148457952237,148461097966,148459787247,148459918320,5578376004366914721707882379948663695149567822701674047143057059925186247143781992174722555769552500318538170378267759601,44867086978116139380684467528078322,149531694067,149533660148,150607008757,150605435894,5659071313057130615134629854073757816222371128727587281919015164817081485331808279506898973059556807550910144502416118775,5659071313057130615134630054395882194825598614009687272710111201634805441664058331649203009245390316122235711778029933560,42269848960903835281478738002482169,43243404621879115461828206064210938,132935618992379056497868450203435471867,44542112777886345611356556604085244,43893095480028267547037878207058941,44542132587345121000604190248211454,44461379309302662587322272380752895]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 144067596638133934583171243179818857023199482396784398540965675221364142410921333686849288942046111954018705973851009134786858111154901651126471072938046095339852232832965035485602416645649634966341967962470150250901417363354561230461017476321859368044531826157851351548257532124958393725490081014655940639726553995192867844870546879584847905666884704535899922954948183431819745303234315040186480211261935702101222297316686480059967363264582186069841129280224973423087566299648414065049996446273765728882790680265527063066603995695884736835671851360354840307166956373034651343299973633413013299134327658200835241730535853233562431204245482676683832321247621876217976780389507051301577802035511042084165047981701332830763150169820115542019624889066461213101472337420355144735276341672509922989474311437582582220574071433136961224374575876557785010751599980277241904849528586332954049955693673185859046983244529770482649693645769005320230887655865693420978502457018313183259117120555490530158659755472508052817210246933845696662686339083735181072987680371924969947635956022196316818880060874860283075970330138664912437195934404054977511926463346374469900876662194190237236377218380054846793001191510566428248640127719230480177891419803208666237412320516350199343397711614210042498883146396919362255537431280881992179881819374231752817945066374154119286344323599189060887821144530092498792390596005811489983260474411065949446520614257527542522320551980313579445964660072647408864855765000295028715134941056413403797379971305698259888314489930600409895135172638964721273834349667166909754239617364190060265101351304471366045493845521647824976520968310037794723461465049076438083303894858422225458101262825319914939759883840763827556445373580888622241230468882830267086219891535312196411953356892247986669526454277113570371843872649821073551791833119710904979706867956191942899817292090404703732669685006476169878070758772169000865504053888457164197802060164367618709374428598593015719678938710470214930290974621784483930706679887715805939799483269996638898758099794423619829823224571969631987094479423170677763078846068433162502931541241111726572464339377684766553061960754638612928998414183641693529335769170316807403105462168944714702962157276170415328954747569044598729368106448215034010225911307277275863353671968044980759643960373585226786435016394233905383216562584678151684334326269179640469972581581191127555667566935714504820795051668939565009168404488691296741206678477042328902696044330622480004646789955128675558943522992317291867741991895896724228677875957731435111454395611585412138740304098611713225578760535330274409008332450640580135634932944531636928331417331913832382886793232896817548760743330033589164620454741654931080500047855421588199255483029672655220634530071364176346638311580084184321774215417156888809680023459324609519223402761328647434725458026841671131486440779340659269935983599058299341018522754699083354369138739455866215038192419720668878334956419412125736279007240934234869030863554863314706114482416086669545725866711722956556427655361891243413674789171394934434348944303638717439110750950369020615933022346954629177591061659505463508356521453900726350933734273521195564081100239110614944419736611649848883340564248364942477621167713517292527887497141936988035761087557767032072359754448572360073005567886350566965301)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [45435014256477161523720047385777152,44218069680258061298283212308616193,25963197756440607443559670334100482,40242836246231619887554211526120451,497488510743608850907557455360320884127257712549183806615359069793614234958820036753917273130072852766331090275243012,5031294213900534324130001359879,30830976061325863755319075576124424,2931508511770125558515583161353,3644646608061341711345616720906,2931520601028285667213412930571,3169281252668908119266956416013,3169281252668872081673844429838,4417277155666058993048671425551,3763492480381300689683561190416,4912455596463784758257938600978,29856974740725743914825768683082771,3307908780684068547398021354516,3307908778618033211142551573525,3307908780684086572792720856086,2931567749578026538715247285272,2931509719957967308410813944857,2753243933792595895187973280794,4714380351965818014969986159643,5031297842006212819711761978396,4912455596463820795851050587165,4912437462133768681051288769566,4437086614293820249297305211938,3169281252668908119269104423971,3644650234838908665829292250149,3307908780684086572792722691111,2931567749578026538715785073705,2931567748397308810611199841323,4496476307207549781085215986732,29856826167367962444069992995918893,24014927634359034497631122274653230,28559851265248772635984480359683119,25962603507745050016945417319617584,3644649025913053013600563106865,40242687689799242252902669551703090,40242836246231324739633639013782580,24015492193046716318264766279849013,29858083935000943687647064321692726,25962752096817538851015082238055479,4549711394572603867728902718383357571207631933,354244615838900883189965544579389297727,28559851372847745428279746837877825,28559851377683448706738262461387842,27098557114181036642074973939635268,29856974723800339718400574065513545,3308016377443467720003592459338,212690516020836410021178806148493481036,212690516020761455292052988652118086733,5527941436736179984164276650438914416926343299986946557582990038836412418785685628431079259340755765245296643894797243470,45367528243378641100755014802756776613786529204144060251218642875329009881167671929926816316696333294723092468585770478834768,372204367015233805325378681560091399254,204715715923870747649659740058528388185,36997412994932088985341109347816539,334986226631124635566015755579347965020,41216391921715633288841700593538142,37159860451945310204367207345001568,11280538137644487117459915507465246349910508161107757503585,334985658634516796935778865867843703906,46408252841299297150888702960072397245341115946085,212690516010896621932289288684243522662,372204042546194121397460360335843202153,40891843652660117640549271938536559,4728248039213607473803321072649480717419746416,1481023850745019875295676635358312045745265,253903155390880393044860577660962051186,180786690887019922300633359198328099956,29856974740725743986881163159966839,7405832655303098032860191660972618321080153553078332101756,27098388731364037204309181976843389,7405832655303098032860191661111268814701209764465127920766,233962301257902770619444682618173396095,353595011675925481313622101479824364672,40891873363221060705815666282468482,233962301564954213651421275947709502595,41216391921715633288755936536466564,305741587804222453913786439643521488005,2931567749430452586125570872455,882052314252975424582828020148779294509646996584400318874365531276,29856826164950110480508988338771087,233962301564917944548577176378059789456,2901980534962489597410538748409165874566289,134470283546630348015702813886870229444198434116757,2853011777545171869053897302618575758234774,337644682622688423272516633379289797784,2931567750906282192812317611161,200727545178486508242608070025156170910,40242806545342526317202417183528098,334985658634503496390561780943600489635,204715715527663444600999124053932512420,41945340308347576014570147870250149,11330096293040006539402480719477573655202960550,26449272401930183902095358774318247,88431287059663199562113333663126607758584455468200,99064255657,2703965711783543760327469995180,446096283949101959950210223,52093929536524157818035,5457514044748512489852279344004837388038209300375438868316942377237774338109532655349753772203310620050027437777225880756,5538028350021806774994508642886116634613166169688717524121474365072040395421863743533878820101113345433761300877745951926,171958756401418937919807378218062225121513121479298866339906579396131045514934594848798224226694056140937033391594443881750566071,5457333041331590881567761168761022513540362863662804289345516260180145157233837456201702402811109038201389326753597592761,19148843016445345784024781799429308,690804603644669264542801520311997338235546705480405122382989454840230240884248333761471071792834533164316249588602046,334986226591504507170451836862151267519,28559851264039846780347651235779777,289791500574969112473386983034631886020,343615741612568149783125404800753407174,9024387452232821558911250618473614195940164889310489744587,128983942544662694295178733459481759675131256476880,3971604240612295381216374363346,34238985495088146722386423364818131,337644682622696886934710375181049500884,303083537579696609788990885333387449557,334986226591504509679803576414528869590,334986226631124635565997741180838483161,40242836260739172444772137492321498,5659071313057130615134629854102286764346818387279111582037506666039518113116721880061338884734593523843197469191540151516,200727545634048443732645679314963469534,25962752096817538850997489246409952,40242687689799242252957645939315938,3169205089899388377286107469028,4437078158896686718790319641835,1673766365524791304398323472735697396262083445552669320704255246828169628599970250986803694746203002662541600692859665979320330092253501833975021,291121134486348403863161152928271242479,24014927634359181999515119844037877,25962752021862366931282223063635192,212690516020836410021160769758677701881,679722789401933317264348040283832371908038077605228674528250867075299430521227580760190574660986765005458575705871612,27098388727737259745465289083917566,196739779833647096794409754901029819648,353584951580955029456525739244800513282,24015016763624011405781651561878789,40242836246231619959664587495085320,200727545178490136053102600837240395017,32453885800303577860326058170488077,70047594940078510556951095925606612517413827842345198963493402649744607136679764704808663278609964045885130249486,350936555684355638941192705867319153936,40242836260739172552926703639762193,25962742176372263093350481607529746,22554663466326436531393935880426771,40891843652658051298895665718629654,3169280052597579692217973642521,29856974740725743986942745207379226,36348613611995264102518327780742427,24015403004542750683297541253535005,24014927634358739277657348667315486,24014927634359919941346655232824607,180789044280397931634582743388680099105,24502874167286566609022247913329955,24014897915335315691232747059418405,212690516020836410021178788556307436838,204721639615668693855384491907104249128,35537247862103076625400500556862762,22124680539817591831485038769703506774580434219,25962752096817538760938691644265773,37321971167507476194809173950993711,271182714549567412066571908728794912049,303082807254493345260005092149665469746,11280538133259982205459231384879482356524236259778277807411,351586159847331051444157930458828608820,25962742176372263003291684005385525,353583896776796470836774495817057768759,1408687486448463336240141428848258232500989470365669256031099376677751150112725260012885701262781996502968374801671609209121354650936,212686864563100137711684613937781183801,180786691055417244786286724494137726266,41468604950067456087359,290171713245603732843435328,2703702151933648721566110946625,162184233775764140360870569237741704515,3039017943678098689530286861477004680017098508110349646948445765870016780838927867570821155883815108424434832208157310798814479750473,29856964820279730161315023364265291,233962301555033768375591571344690517324,50825521806419272311473159798975916916041957005400540793804113,29856964820279139865504664390112625,29856964820280025435358374872520050,128627488217473129243536694396812028085829345482101,334986226591504511303098972332470572416,2931567749135250637747737105793,40891843652660117082052339804411271,253903155390880393044860584262595712393,233962301564954213651295159763369727370,29857420400348812579478538015905163,22068687851210498055109441380160909,233962301555048275485498989095393695118,334986226591490000208748862462601467279,4912455596463820795849171539345,23853846944154740722340333189535124,219332924006678526883104638174404875669,233962301555033768375663628940072195478,36348613544294975482225928046417303,171958756401410318279811538284164224081438408503690293408936593857286815241422060045222992971615983064033657077959603282543482264,2901971893439053865579837921443282954589593,252563623901301424001135972225541379482,28559851264043978941089957041673627,568963797815901823857040821682390107979959468553694796964763332204457608081353663913305921632025041802653,2079974648880942740413629626335090896770462,180786691055417244786412825285314876831,171958756401410318279811538285531923284456058809823973248054566150209746099826931031039255801387160980693782032727220955700630945,568963797815901823857040821664296268820447093800770367887387783701788387058296978827915129015035282691558,334986226631124635566015729183552706023,568963797815901823857040821664296268820447093800819419718413968030210074599437303498635065768509945517545,116933333969600480352173641170382078465030152787434,780531672995944629614605267097310818825567902886280367907911056009073015266476102022242294424720994103645963390482900143490131596131570626434559]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 970121489535244476878519094202077686044534090071226195878806293408563017995651866169761262795467321391319082434673364360819942497273762364486394938901559167037278351491930093698069250378195101137735431858911304068189859193766232435314001457884031400706204376553329532694427646371215332049446161493764489776063399801039308487519350079317153613898344367488121758343142490981833588727761389672972886800524501957846470896028567972263678387289409178950411322079821017216657633481611984925997105861170546667610877284225236717956821647209557383542772184054495645976822074694599164103972472712309753487818172539762070227114495720142679879051189170205987847680827003504007812093809915859977422149689778976664333092299781629578421347157610155629738300814783445257235615143955335275301661530324363322625371536721272242900167159238808302622391012449900777117741720916701492951695027453838956743074081851436199320690518453407947038836782737772461959266434352266503545045170221231100424495267333924342942408923420488399582224982934304183234264735789384286960167129553056650807092589773400385072491596414675749064016271809694387194796117361285749882589971076059255667753865883251102039006593568556490297648165664432019219699213892844959237562323590420883427819525891210384972627564909964714412049135298538107895519248524703309930208871456220413220026394548714680670995718694256831939651336334469416508030025249884776248735832705361993032801286315333797740419209301714128594747667199976842643294115491315176548810593597230139884085580367201455522137990935696322441884851524523120454622677822926038786710545070010990858942780035661149933839125865475954399671252559506238808005304570292918109507736139733461071897395080898751775435924416199551907478955756798530836663030222751535885613345457704499381683366659282516245657050777322600199417030690322249762443855504074171009982203088599089828774523035251619344396910840479069540189768742833994395634795642629026797225877246880753912618165585509291854296131218812154240880873711258033238037259591009002381237861893377537611182397772279294782652703371977729305727322127831781514889919804612851433050574382011919054100015480426997010220405258710675825542010335946827382646627087456037595600574306828081626805972134760073384236860464619491542805187542453641574935413737359246258993440916907396500290187119489913204781023505696651454698161892245178604977526763621375740184745131721723693048271873989819213636438198889388432652410441340424915938970902493935008788830440868389072484755296846757852599081645496296686499278335260019785517427555315442074378114845364400770072131505622358920743715955166621949129027409324629615749977976323591128726289773899462638372972955622147739303236544666887866875732873824592906325930965246375410298514187230889020245576658496928533968094833575325107175214157992568095419417357888544510211869380350091178726959128689374658443848315448385471129491780866870263956582865211590401536929767338253659507289748536311603147450651248986709923540761509245188237492983309825903211212923003296295165538203675875101946481831916435167636293905407678515459990962275255350768285968722290074253707892472619034893773020071870616174057990484508878203617539546091127387781338231930724672439896803234668326624134045307073542418864732343431715902498913507723452963860640188377120972243065263081473900346313813314346586794711545181422414164671519960265892025334879428697326880001097967487960462458495822709803817196010390347342840499140722963135869862918637467506776159649378608850182621011169052467395129690750653195438769475384279709715118941546673439791391646505004800914777800004729535682550082043248019692874070880478327941043893125136767387180532836656893364662862982366506769201682060285772231299288041050118210376998127813836487472709069747017746007827759163553741234375334)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [69453588600573953107548928425817415627495983129976851548753391565159715217077267923329483522342753834,25962603507745050016945417319388715,3169243775968373949579543352880,25962742190879372838667234101859889,334986226591506928859320080425771865651,334986226631124636893911086512998192695,4912451970867007538901256017466,30830530399281401352353118770599484,3169277630613869768457377846847,30994037522090575153807239197201985,4912447133983083493446827644483,94535326080635814781655844469867675377638970491696094104046294874659953527100686108195826198223166775681226560359053947750229639370786313796,334985658634503496242735626774791329350,25962762000337853134059480454010439,35537218121317955232211248051066441,28559851265248772599962280142050891,25962128094038380849515685307487820,366235420873428111374770991061872912745632157825404424890832345956180076014582700029454199127003306416931445311898037206330218073,850780496270947030184693008998123726528879874283497432058440029794,305741587804222453913786512211288921701,3049095516132774056459739129932759820211817,303084186616802718602122595749840819818,233962301564954213651421278147269629547,36997412994931793837440328041502319,199140794345482287699605245233434311203093951682162,4640293040843154980780466292437396001227401400152508822579673465187554130255740522655388715506906394319788443174508271233,4536115777825355249546074101378,54455112777958980425347,27422946905149826026989546490664580,484814970777868088527394437,36835133924361464179372770690438790,4912437462133696564074226685576,24016086405474351366305971874010761,3169281252668745956693143197322,2931508511770089520916028692107,4912451969686361943163406816908,23853846944154740722340325673244301,3169280050826692261144004302478,3644649025913052998207131883151,25962752096817538851015081432749712,5427433809871254039312598963857,5546266388730122256313482352275,5397713584015876623325587445398,5159816296010221388152397010583,5278658539781617894542712936088,22068687852418981315028874801878681,40891843652658051298917663467378330,20991059131032585195288986598884548965028457211828474895008120785271789689168136318698839988757546289333842371590782923675291,29856974740725743968868964479964828,2931508511032147689380639905437,29856964820279730161315023095764638,16226858700882688118967313617065631,22068687872975737888951016173573792,1742442458415038590910637794005344580048545,16414829489969284127477428128339126327112668834,1377018815095212671564847581162046185396555404418619043,370973870077892906436802595395142172853649720228306753382973647277764308786681010694770432373045070693090830999990886325630899876,14274088619335996136739946431877354068587583141,373681720600139338772940790959426958051517587025072758665048565783397024595046076620180161110790431994721260345073004898177619623,904032306555553959089378864881746533872071292051986090,904032306555553959089378864863612351303845885512193707,107672401642208914133645998553317784974322143137744179550033580,330041766593454182076880557,26773830569670458128924066040616622,43812263020971992040116267060926127,15745110173908939150254142969809128699843417776,4728297049179121278206568344148675895746467505,46408252841299297150888686034963186487985784854194,1796775313462710492229787414868481536005811,2482865657495024521249879846918316976510645,233962301564937288689874613543615076081,43893095500583696027472894103885659,364889718409660825759134713597160232798,3169280043742926342063968491459,24989711405600417246976269611571142,665273642082166178446395099435957099473286856056112471256954847918647459285847228620700589150482339043271,388070205934956382462777290,28559851264042208053654481267595213,27098557094836009810795287969994704,23730502933619548032018248650152694586293917659,2950432636260477317830686066292671717831570669126493724660770436610107917330688522183137350179994353700359763454221508675205937076223]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 10227514348771059089739164455399267413412565566662053675657449501513569145568703279717804926810204167123961087844340522153382353420031468062805466128684306692160867463638023363306741595805557436821304036168394857840578899318326110189376619089193268717357875532179428158003772844863971152552402223778339911341053136880560159826193970418393965991074810319154553327219701075849644943923975322915623256597024245346147481233524006407505718603500832444732005030173298311135053199226486527426868770231745323229292639792372825588843871435478332439018975382097993694921470191846740895514129088647845612712086924715147572869388988923597840028573843018032670751221548299217480806743482136421513382453249365344746075664535848148993540527698603321711588327416986513824938715046393206886055824275794060277136003135676574882207728257618073345405368328579568818159812340264373957003682754160615771795095696400499055053146914096009186087106700692522622739834642969162658547821941016453163292816107053818840176638220693362565437239528226651380533499369631988051123388239881821626398298062045701752068918064414184126454622110921362856290788203063020210147786434393067359987224870004893184850917280895396850144817659150108366879978953647981166558696064632939559328375055295269998420864708956078980497988684181423850130947063253321316827584990567463731914861744191301411661598351704979814653508022288074171216489397964223433645016433654044113676153795269713203959019087801299865509348138474436311147504389435180191021878285200719462895470756536750041554858656393516257888495261381189294074717026418758567069193530502385946710970351141154142157509700462503565336201869192896196706497705940133642923302648047000082354743480628546234540087395692220322203632572199165887014786669887874077669133721425321169748982363140549169808341635802496025915599566115952899022049073801936190825961901574281239208717255850334529113772631368774901852651943126512383107846438293238675012484871794490015354840758997152775246379295039286798219202286320979686554805885148808300998736792735728460686148044163686908241074117168552706827185724498006212175817929247820035050386035448325377963735496161353829007572087235209815273566622212167951828974554446138802968362368169276704175740242390380615296629109426722047519407874306035818063052436562450497925574642387858404510511456244541542232445895245167824890325989463189750907507654199715573385187145330393183249440254714649419248822393052164788425855627335967086818177308537547840271273724299736663947409686138587221108985557787041336327342977925426876872962447568875475534400832203423436250936034550923846347185039524369826006266879229352210951599834471333186918830720925627145033406917609310678895693324394266701345291707609469641141139372790123773496308329890667460755832247533642707469952551518259257236907250141330115920736273398296647949859743945840608518185343106453422436079431203327067511490774438573763201253788168137999673293723521033011781655340180618080345178715609063132878364899263260027950945975290920549083055408078967771542991891235461462814362733808657416693295883877142505023737816942997929363262505513594778480560291778126368642663967029661451075795073413830674455834207010798934050169684500)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [15700944276849499767464787981228489605051357207,244591987919674398055284643804702349350,25962752021863399894898354881599541,1481023850745346749501718801246537436633231,23059569502703561583224357057891538744301951121,8458991859569199636644564502466018572708756174631343329496736663336417898962814729035683466223978319515326614,205442420519380721139090284486208670100936050252797533818528655485426359228925329523511792812703204098882006808942798407776525007221172574359,265862475865004571503547563730488793453,568963797815901823857040591921935051024494579526014174638518815217312994653338174716143850726183919524233,212690516020814649356227553649929001356,40242806545342526425350395924060557,212690516020814654078954333288272796046,568963797815958867330491034894324894992091919748745813080953730498351572509282064998152382861402544642448,568964344695422250531621919872106397846246311673014876202006890981858403489165901373574419315213299980689,4660951431708335000429170332932291788697870787332993568937387216135956867329027883410307789399736924508363154,4660951431708335000429170332932317119542607631967148226883886067803730043107849498941667195315829136838203795,4660951431707867741036878714823439724531501189617471301903760155990829882264300422850671865700920503581120916,568963797815901823857040591921935051024487995900846845555359919798620672910155641250478322623937689786773,4640293040843154980780466292469990566505993698133963905339657861835391157531065630052824490763790046292293472724703091094,568963797815942567064094467727341610183526659548890680530155196629564743861975414802478300067486073198999,4660951431707867741036878229126573893254480513721150016795420905565370060016504381599684984978149251838220696,4660951431707934502859935162232578884780406282757684888868214465091370325970554062687254809151148061785954713,610769278558242982471015792687428682546475937650717733352198446465002668858372975407469637987070611196382017235294618,5003421929949126512402561373695415767420982858392233339964564830828671423215990667099010739450867525797980168181602425243,5003421929949126512402561373695415767420938394229966210545522179570428087059375011424899133474276374085721129539820689820,38182514128553313291812773984868056162356772044836258515795399587384152293712514438506990166632762206718395521437,4035078225666535759921336937232905334423410226995963379554505923210208898374750138798650188169436556633729933686983465374,311421651555557089613818066422104170408232531352691079460196478038247040116753085906720309592932792284978454674388050746852612511,45284896249742786430273754320696066016205612834565544561849598878695944383664206447638573319750555271618149744079785403980192,5497680695676698848439658205049115602175968704524954117347357642908634025079121494080497796031867954701144539319450573217,4640293040843154980780466292469990566505986287440252717103149347221561874888471921556975091250414314079297406340675246498,37682752606192001394817566853367138475590616257162198424093682551285912466695677012402297635136854741856004222349568500668835,676028851321021334838196855824540907902286704698755768263887589611566942376926076035992258881964148894707843787233700,4599945386498047025108113586679930375504158571207859622748160265403604537260193888386703578963779733881102589380488436133,1032591779732568315020088440242433907801361834911165851838884509377868571648334589785690604690533743958441,337644682622688423272246417401647569322,1481004571746467187767210688394810408147371,13202983128245516506623520665225158532456880557,297767842749079285079984109965093411246,24015403004543193477223899436587440,265862475865004574750264601492279761330,371650791369757827897385081264183514052737293478053295465797943403060594199693838679676249903576596448697185721746001779362994611,116933333969616434252208668891460359412122296523188,5120677323338031513768032311737,2809677626527435083402098341508849154431421,5003424393025470676846722118478615388045671417185595728457342000858574364241296522716873319073792133814133419887206439365,4565765888343873782737929738695,36997412993723310739679069849524681,213346448285699800662161996189672774091,4599945386498047025108113586675856303915762248408780496878261942240033063546621126044763261288081373963749988764989102542,2836646320513669412425570823782266377968079,20563209102843509092641636679467527154507553234,180786690877116401986188154424785017299,5239113378660911505415688722900,68035411471228784777685,204326359647132106887512751852037678374657173803433641210210381817425270342230541241046225638492449022203758545195731902941439241180302907862,42269215107798427315652513748916695,1530005232583052626827539876662878144666074,3179077174009660196687355943387,567673334280936517004429495535219705017386028186369075056638872978780320825738437658210931395694247298775712545216990,37682752606192001229685666502081989639114188559002152044585621083424585228553571994631993362410775234552059649853683902028270,1032591779732568315020088440242433907801361834911165851838884063352063601999011125001157295848747333425651,74556796699004270321124101234813587621346514356953354041641617475134431908219715429239279217172302486165635832310,37682752606192001229685666502081989639114188559002152044585621083022850717488824425746502839325484583921508901407985693202935,2814904139241617774875387894919342241978872,940333225294720750061796696940234442257419475759264312225725498632738933903463899273181895681226868931184060399892319883683413818206872353378795142646962687]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 78659083980142267866052090316064534353096841309407144962318557162199909434964125047284462977416908190800871050770575295076011865301450751514001748919391640491188747414278116383336240298507403872451138835697348172772643818559232906794885782283742795536926623062863205376009103863507429282004471540894695581004816698658673212011743401002911564371771611226488883596926802155457719818047518395481387809207561634106996280870313968606498518849963494456480086542511919259869249992592411955733265929323111419521428456403123728380833465478298585804691010748326871637889318097765144239394770652240149077649881848581172245608861819499484239929845570332835547183637334751588208512184331416572294265584702705997664167094724875413716192938164092314628420958690626330871702256132862850224359699661683671222155349867553610816478239939152131224381690936682863940120293104240712709747214324085771953303366881922384761264844949269881534494003153483965031821559390073450908812258965606585725477078976139255364580615035674067642755784758745288978550534353509439863265184795857459616718797902953693360762337618666042231884545486193974563254381676480599014625453468199263711633845035929640767764616972783746729729331522679115305615239084231409901892297074914165465906589608535076384164214376801681772945292618031441754611762911258055609335592511229353154776129995433706069152808514989520068988353794721063947813617005674981036690522769345678835417402054136526758528216440334601591127419679163512528113550792379399717524123452249544842165495032633144953649273241283037709835168378128451940287113223597537442603198647623470652245942282065738652125658407566663974064818286302726659470777695246511236147022160104966946726031159829862538841161012582782595578229574964037171655516702138911091982443100613628472629537001180792385229366890440040938304869351260860058877677564469549676014848768773440476539301728434134725659104357847372993848399006831470780830315804488197059902697808763598414898189100914030601509257087144029775230493458256698210222524367086761059487601540131707478177631062529064826137443304201657926531099128071588438685076396429056274122290409901791072577419828764348516743706178550276839876382802764228408177782396763539252118581090398910081147805426725795959240990066923540897952046305971865916512891638949875138468972538789963068017014511847305479090731326161884542205415656116529045391569824365786358789223998657710306481565197621860463938079933472370021626722726489004513651225445394239349121027025989897476490830475825247304913989382037290030381853426961818517334497686702078033391626345138344214062146300402495299919265298715312188547232014206866488197327980257960896261044582147683469097347329841977551938503633452223604085243974946619507927202855656811550699573875917507889989518913591554065589942036290710104973929301711694213483180973125661606353897552725022302089690470920814382561695680436117987151361982132878138575409330137649781994292168003633897972071313452377668750532303767666262662700331354370616874963250972540202071763575485024360637748462138600194586854973225410778583802941408632)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [116933333969617100732574493059120497116948065426047,3169280052597579674625787304577,171958921685603432795909237474978275588275754934682697234045750062533697511273288773308498775749059067389111460900770158135581314,312791155741108742486530277078604819803601643952905722066830551414961719554108452680496588542380430904960586172439175,37848016598389563507879726347699807460789489196053928355509512190936212800989569223183907409304510369090162121048051215866504,612000591251880306118243440111710110625387227270798510071099237833345107569514668198950955370964854338367181818010251,334986226631124637189058998297473850010,3111107355559955693847525909247973366036307373738308065449887311595809220511124588547726320398678111957986900347927143089182230026908,40288013329350044785309,625545331550394435723434538452712694013237620077249799108468620054219106743739225351576367480359215401771924904319658,44715231907040337173163,5538028350021806774994508642914645582737613428240241729873569508701675255834682449063074258799587062994639508005317614253,252563623901301424001135972223662070446,334986226591490000060922708293792307887,11330145295695090796410666288185233365271648944,45600675622578395650740,27098557114181036642074975015213755,40891843652658051316932061976861372,674797538664084470723178302055530755736785510777033047125268523594276850303008591546702307857525043129123212865149629,4599945386498047025108113586679930375868431220581317388255080497694880467960168555800773999541464821287902439328251484864,291121134486352030492901902649764027073,45367528243378641100755014802756776617765782895270177669164788012667112107567522111831080494814773131545557076247530287766215,5486560503535783591158812091441884316251036360,3179183572912907672899575454413,3111244093912904197321054299588524970914806022005616508366008267378996736194496750931887427801007790650288702555289179386973574503118,25962742176372263093368073793870543,26043871829302538359198280382487260,665273642015408424488667906229209046189411973364683331109538266917888426118296609556513530578035105962717,47371563053654512605918,84176427118045890822061844524092071625555231804492417423091803508093474348774789084596588851987063463737194289888,3044700021254004640691172359169090962132476298346840529223726957699767043280637550612353882085759055150633079167927517212588644604658,26449272401930183902095367632689910,304686056654878271126117117,233962301564917944400967194991364414214,233962301564917944400967192779724200711,877118411683607419385992169095189061104055598009443464970898610955,1372167394161502943310816401213818531257102,348268039251119611297962568813996481295,180786690877116401986188172019386981137,42918846508552015471422603893709586,233962301257901561250885191423413459731,253903155390880393044806541060623801116,3496096222969965023273751255842,45037000258983517113221751329357691078956825872984902805763972976873963608074355245694630805063202591494308510580122851580707,5003421930249776676894246024453682370875476315386466506661842436625743813166863190855744970215933706684510425204096342822,3307929332865723853856846682919,2416733410593332912086616513326,446099678294150901181553455,82523053139773112162865827127019153796665857507172334390499522100243619928022601157984551287666187195937154243376,610769579226742025982265883603346604986041158965855859756716545934716861628978140672536062805135502225701068385393457,186768216868048416360783676347496110898,2009142084206316353665429595411869469874995,1922010519275993548615007686744275989666612,16458891953818143886143477998843836195359791925,561516770812749880994642771811017615179602578227096199319019998389321687629932532995769599894394750273942225783200566,25962128094038233131441308874840887,20991059131031532993141056919620514622122533075735242590440076563396159186491782840088128247203529543958485769970277228321592,40891804031323239267053499924093753,14318020414761881342623731065165554527955426106,5665069926916418109239341557002271729960196923,4599945386498047045265816266280168270520953818124907459294685964629195975075257718038978765659806996283677257422338104124,265862475855098636584342330034737355581,171958756401428789473613662015093860336643607156342866060766845200421917605089920426724873047993320145984717584130217423340149567,4549891071638355204385110300131858758770989888,371650791369757828648973778599632510792636139396076446918384429647090025041818749400261983069735936687660768173036936888219441985,371650791369757828648973778599632510792636139396076446918384429655317949562935844358605714473045774503225078051953281903171312450,107066489577462889866352630024235140246282740528980237018569539,21353471828328141263058691466276669593575364704543146835661864743390733433749349188922530481431466358781077981531475400121921023055600452,1673766365524791304398323482822610982539094764916323437406462361115662635853465559153513569290902618650572518617859545321804633490241695497952069,26773860280231843699908432648837959,234620424716309014562779574406723246920,2009142084206554078047524597867788462299977,14317862480538446400941813670589425821788773194,20446570511142031293219598322637645,212690516020836410021016654571138718543,371667483063232988365621625875133140701415406297703134154327595040009648929984010804223234392709430810979808858041788301704272720,312791155741108742486530244484037780408229518893089397788392872515744911285506284970866843584227989226336424042797906,3496247336926187136262909500244,1377617227971309225479466512352579915651927,612000591251880306118243415658325787058006812947394088555492511798326547063561369397005939359270404980718755840629592,27098557114181479363932744042617690,348932491227475346269392866984326142812,372204042496676520563914927684375878493,24015393153007870083274670648597343,14318058513757038759248835857827861892312439654,11196291815866810011968004041531986138970037095,25962722369331634527283676212894568,1742442458415266419026415990804232861686642,40891843652659379212262995627088778,568963797815901823857040599343484933173351880544479151206604705423417829028414024278870201468185133292463,3169243775968500065764688534449,204715715527662235232439632857025092530,28559851264043978941089957041183669,25962742157029449853411226125114294,3169243775968500050368572726201,674797538627384010917195736880448091608325977328407727983859777680126688111583135909735602432413571607398645596527548,27098557094836157474870455781858238,204715715834702797046487874998929103808,1023760714721786984253413973165685942459725090321013697,290370052970161854091564477485846026588871671232437187,25962742157029449853411226125376452,167500902607605339316412889600709630918,291121378212013562399457456577247386567,25962742157029449979516414812232648,334985658654321415137498723206645423051,28559851264042208053669874430385102,11240517566067110147721510766249848491224112083,171958839053607333563840767034816395994863016801644963059162124642515298869193556368296835860980298991955587597847578201032858620,11240517577365791609747262963090760061745404926,212697331356121651125178133796424260607]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 94894523232900525848838849703799280091493476536608160608853564227278140828403023707753850966805255651963690722813343508287012593006918629879679202640355427708403171053454745772355640000202039985610241783587159224970925613834967134353580931189117855203627565816301548369805623230959067303927775028090520881292447311921833014246694861590691662065039971080726946038349156532617612089045929012995214026505001417636528890583781339347010946851467142214140962473095164803191720205283164014525157818093580839397973047478876084710127908497215551665650665897959884633337322351668323507599236458053599906505804493749531143977232406947037697596357803067782479134960078646776670843093969125024315772268566082251477054368844147530843492348663039291843183158848767411732344659617087388212835236278457694764226903295246195996348650823482942532636943589854827971707603171390501909968666320877428744403905736768056629479343080889087867428330643224789452840398737359531845411987096981293786418481843772785922051371514698459057514814668610844924527621608863386587784133402885857729380374250427706968220888625784642730341539601249203462021157547278409713805380588955582574019566596695158266474561187067392938202204510641718655453910680085022431805845055601645729503359832815210106386184373098949000440733279957025215891548739879453957851417456002327326861595335158125714382714079794977934286174079611370857693120455245240121919825384132767015599953062366660026313268883109442941931755932241540621053057363960642294362597745207095236158274804870533205302381252954337051184596070131976515172705068550045977087954222811986959701655737902287518643913027436909590367144537020956397975856289270025853073965163690525792237496042856209206684279825555202523117102600302516960846465708347510411231688228941192469436354621698416523202062708211728851597271690857211996251273477493058034310660036812333864806057371169451226054949181622056039950321752586340407258796485145403380178691806011021021959321788120172777676666870820937710675365228936745236095157898081188749624074167222171717375368944526072464017235170683611186123605928221441151217733051810417394011309677867661563389290972554664761195356180044231818980965817565250390179734944879909230342512771333459495399003409514166017895237623536368714531809254823883562565290390854901214567306091686060610611356429901377565359857495132921511296136775848906214220273899140079923705364406511617220532402295377871013055568886710962190083010042420042375988257600356076018155827347598125148393356985877525425081090764055901817534920451432620020379676176373569606950320521834966983159470831309333455881512104224185058479639629814260847685582678178066842542579614282492960709383485839680736249244103463961295062541069439274837690947211084699692915092965110376710626022632429582932736938831123222019323638502842643505515727289044483318571512637905187512439410530917471298437519285266603432103696284787014982236635573259195472369702061960819605750258335140243567219605984380170704190257933910977562010395360224177015929378493794564358432867316931011270784628111208901281778355154732985448264843043443278067713548358576253581353608994622863046596034890830037818177254130631062493879717591639449532239933456542525938071834190904867167608486633915918887119451892295589195055540223036421348619663990825527026398317075489156822570932243832)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [25963197756447100751516811624717325,265862475864987647722754664827483331899,334986226591490000060616461312054795647,244591987919674398055284683396248673665,3307929335227231365466130161027,233962301564954213651421275933482196356,322235535600838544147163935506564526344897157072329690868720445588953383725121756714356662543956926296696309524189750810374151614,568964071289081647681716795039209162824839878691235677805729629133793773169299889061154992489061744221638,334985658634516796935760783291291803079,60277657795739363828296666912530569962507509500407266603987413736614912274381318616769220994891524778611324329417,30830530399281401442425111318011338,334986226631124635123293915403310079436,202841655270497524387394822939247700520253205491936982163568361018222821239684470733737587724975126516289788978106988729836503301214005468622,180786690887019920381739585985157635535,43242770768774445365753935076433360,40242766921589124326005875112582610,5003421929949126512400920768765613142751863276523754479605874871298263643758835003504607969131617935788388048490314440148,38633489352895717267326606026323829146964545423447261678034144243245809407051985839824968618206340071592267193813,271180036964453118732646767208907840983,11738558129443604536651658830513498875818910143039492915356291463223514482558610413439876341021338367191267026175628000502071023281440714191165038043,312791155741088583963230965971096682135833159485308899398045241405494062988206815793151898383780694797681216079371742,312791155741088583963230965971096682135833159485308899398045241405494062988206815793151898383780990107735775911189983,312791155741088583963230965971096682135833159485308899398045241405494062988206810475996486711165348546352923646467552,38182514128550852534574092525768637956034321226233996508427838871349730675568444614076404882848549711732717755873,312791155741088583963230965971096682135833159485308899399853144790992930062780085394479434925518429722671263137242594,38182514128550852534574092525768637956034321226233996508550444507506599485865090548716250928707742669136602439139,312791155741088583963230965971096682135833159485308899397040856034096993694262144125450340703671506542426663992532452,312791155741088583963230965971096682135833159485308899398045241405494062988206815128537900491322758345777685939199461,38182514128550852534574092525768637956034321226233996508550444507506599485865089737340633782357311550083551043046,312791155741088583963230965971096682135833159485308899397040856034096993694245805919540150412637561163277475344653799,38182514128550852534574092525768637956034321226233996508427838871349730675568444614056593004450507700776286133736,312791155741088583963230965971096682135833159485308899397040856034096993694256694955281620441050537511486033309572585,38182514128550852534574092525768637956034321226233996508550444507506599485865089575081356953143948158508225109482,312791155741088583963230965971096682135833159485308899398045241405494062988206815793151898383779366596079111167385067,394058244478073342975324975093961906688753427025880700675991484486964724314457971204691299566777580536574256189906412,216635810912319692437556749184074357286143951370769674152666886750574042901274239625907496651648795309873552597287939075528039917,312791155741088583963230965971096682135833159485308899397844374149961689203764070531609253058465419423458366974959086,312791155741088583963230965971096682135833159485308899397040856034096993694311144786449254739366660407235452235521519,3228125138764376825653862195969735939594268074196014699937722240917215021584039700108831126051047984679988388022808845808,2562385147830997679826788073235224020056745242503650503883597162995069615448078902296836262219168018282122287952827620849,5003421929949126512401741154673622137949343170057064231952557392292086468552331003121607007076167759826771350740218781170,29856964834787577866451322819485171,40242806545342526425341584798555636,3061330624213527457998548216912280944598923472399383727631026779433563561388760847665000431246879587269257832872437989604319454928375,4660951431707867741036877743400065287132706891798403133991487207097252571846077631975753122019510860657040888,26444801136757774955756439109384076817156244063813752421889835408139226719067901911909871236188177313714024042691238928948730,233962302485981605241017513900029517307,148890736605895349043268017938657451518,674797538627384007362813135807485155072181366989224318463806860413265801698831813019023388346166956636575694525144575]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 75078343506938736547910825248270571680191644509242555537354004441043694466598293755310759465897601015201438892262177118029192293327642153093306997055990992209125346129358453670946845443634662911028036916313678728009980475521716014511035549022210112405595354027784200372694925463058729059447879510190527766525110743495101124762763653388261516068497989467928569876912156369389136819106616841367483353492187415565286269527245124235662290407245211761489407951431332799119646959142517957244742482232169235996836616607656760659712438113510407105971849917731922406326199666134578265055651902605154200479058682351699915436843535724381325034002412454435388490567686251355486638150246040065976816481700286449142008584957741091386652138897298620674020096559930926183956597223080537673367124000357032700807705678282441002230142640371401991360343159189801683803806653509227924019772774082579683339106627966070968165025178068740817837318244953434219886198708136821363343986084137523066766076486020041628998409048085346032302239839731664826771078201488061001501296203376726947923141541348022411137519157125515279967443681886396944131073159429678362022306773892357609675956058594923999763481431785566365011679889256544731053691008771964137000606778154463575976908931854488614871838192924615052684565984307935411504170734427196829800324069867356518453624112596664916100946524426057385402190764182281109459475634584453690384029067147528607173101635543329978945079727207926222365953720355182130234652063530385299034610920595581520901063713950043688084801502023141182912377143945503070353528724011618863599106761322250720083249068290888507010004399858013236458392422676980389667683313764165600938329048025542612192335014371423990593448519366648885320908646180053184170251092542201749364043065144877396024376027810076195835813105487035184909672230971364885924190211690128587533173017914561442347747329338445395707085200862125032128763550424404130472590543465193759515774278303345198961780260270031148776928543352831234593707863171087411557704461082662560785660781061025075670038160254116236030633638482861947198352838768359213684033490977352994240228149031755197850149396305624547240103117153283267170868284886724609454961081726715000479577899634921934292747408940553898856662178524095462915234827226705157943800682076297725564318241797726144377921745222821258251234314666088685083983071591253400464857321322710149394129271742796289823001284057812393446849638748253867050537838234045670926151273124682056174276008191124024796177988711851784741406528970888502630372683524638428682799652633487709463089364162452390060130316098188364685257329460760172984409972930874133144962237154462617715001306647949862702614350700766919212640571609823107164126194622994496449573019174653426835936963886987301425857855717370458192323302538420712317618372882216819393348479676257299640899738688937211211520124872249228634909181450144897862779851340274184660171032218531032255709104444869191340473711321840978801240399801957611257822284747275032271140523628421992657)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [4660951431708335041171382557854309539775217006581725700762167212658619968687031508367432321664945164390604290,36348583891762914732481499831770628,5003421929949126512402561373695415767420753124171984196951526917763009549750040162429323916752418136052240563108843724293,252563623901301424001226044216209481222,3169277632975053031883506982410,4716002118273402929695704801481237415723487463245592787329248006850637039111364937189575922446198118815997451,297767599320549960002806853801306005005,25962603507745050016921226989837843,11539956796951374457636581507615309253970355951508408840728464679117622475842492513863943252365568482435866949887494236692556962492161557,568963797815901823857040591921935051024492932012686206420404923048788667230370804262928738512444988694068,25442106010641565418995825588656517049883171512601750612823520361851131211767756336810407301290337955330481922529275257962299708116409913,334986307721145343909444280301251206714,40891873363220765035453339414568507,40242836246231619959596417774165564,568963797815942566069265780735515902107848880887857064589081694381607654309946117557325252280748649586237,303966758131517258601159123433572860030244488487519537033239686302110066321554039072588327261395866920431282266884518345265225286,13712088541096495875416027497589575837096065993326006341973524044659868553587726285495267207678671452221460516166073493937475549631440818032410205769,552897581957288588666956731789111199659741385261681882862414981762466673836844970789949182404291428719744266954448463,1344043685027425828068081483323439721341029977859038803,4660951431708468499618915389604942053641235762138304793168318461602172308783438669598050639180743274567671380,8238815992434152783754131758473608638551049947772573611585291298800551679030292651064077764887912532234313308,552897581957288591127780683383872885020349707059780830745176677775366882188399055022076979310543147022239966083260001,670519418897289239574988980171868136772216545452596845,7358112523893965311071370472721016841126404961729013923291765687803820184001773239725403661890625247612345966,4660951431707867741036876529024491937992646099047925402995962244960708405550845268240248086821303764662722159,2743953286623081465093377351219171213157448249801111120137927367203999307582488748190221086218882218066449823856362364528,334955235183481624156906414943746485981133819555799697282461836816894446726378021019314097438828395760064673347640945,29857420399139886651762124353085042,22478465324016283362044947261187450578185816062370702296169900992135162327715747825174293132471684499161378922617704038899315,33055360824660260945275592190879966245741132729828317589777592552853215743420849889670245665897435280142174711400142943133300,22478465324016283362044947261187450578185816062370702296169900992135162327715747825174293132471684499161378922622103159152245,2743953286623081465093377351219171213157448249801111120137927367203999307582488748190221248517784009607353817224777408118,2743953286623081465093377351219171213157448249801111120137927367203999307216979512592281954039631143446922614018767167095,334955235183481624156906414943746485981133819555799697282461836816894446681760194408237543217727673159506423913225848,2743953286623081465093377351219171213157448249801111120137927367547314233543622517217758816894152029841538170550185205369,395289557171710670450708695097091394620162170313699912492757661092145708144365298156965638420520938140283318155976314,2743953286623081465093377351219171213157448249801111120137927367203999307216979512592281954039631143447048728001667767931,3307929335227231365467203903100,669741501052793603087434263608826733371005,1366734840804053956537292051786639048023678,40891873363218994148022263297613439,4035078225666535759921336937363277129607071866434120799533396523990095462226487979432175051152109376622872791820152184448,30994037522090575153813840025558657,492563259969059541006022575358246902580369758450483710922955918597701808970481302896166116148187286055035516238274179,40891804031323239249034695851908740,30411318517638058633253197546858687003319772864606737198227469065944791733895687403791290109202020454994295025685462102679173,26444801136757774955756439109384076817156244063814657489339219574044682971346953079334411212359442368326824517785917568687750,44045416305798143902851184185756605752587518844080377075331567937962651263806153824800774409314203255095757912989002350304904,13720589425351938183812415811013726030050157398185953671816880390781529584547752932364674504500189413573367332365339904572165255854136969,13720589425351938183812415811013726030050157398185953671816880390781529584547752932364674504500189403603995065083933609839208041445170826,45615424234137910729787792283437562054530336268383313164762897338518823195269868485239242639052849073168224387715327447899787,41216391921714895419078755432701580,40891873363220765341768491141439117,625545331550389955686403243880735148345210173708600195923657358899871883247003504845573304307001969306214640446971534,23222153288905313035865851982724317997992771330705518667865130886818868842856598089227635646757777982026621785179517612040155,1005714842826434664493399132893706415623414463697274486497459742643167320567905855771796437836793903161314,3228125138764376825653862195969735939594268074196014699937724048845120449104968495106185453636248486122474574904576548835,67494472287478144223064120543094750084556369837229130874146916735215379811743424473838861952373294649892696858605,4529336991394108118359709546804174742461648872399518688746164669668184718003340241066924755929717192876917324427028439024,2490029344076893160376710357459572787492250176820666811596359456666939800927977325101054176348445151449777346515888313297237918719999]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 407085195982459257820738929175543053903243460716232095155327188442958397994516100025914535945510901785789250372530107947587277599234817119310509847002806296499514692689372041643714983320237441665520332569541451925601125092336871756607780933325511006171284926169206425707977093574959900254943899868669397373170564250502390987926109047309696417453974966712162227850256285767265226582165511430316467647199267768077264996432434913621576967710649267344977317000784681463520095745249291785587293931373554071169156038793882195162551934819725720735298185345265110005213965024259608885744201230518827862580032140344251699818838869433140092958155208679084804903814160062241305006178639674024121866666421914317482350469851890612857251067851982325665417677033215395241394016404801118884863055805117050150567422654116733359403913749981565017619510612990139770875209653120441751069087488223192379550354636870963132994855239549953584324788755946235549874519253595011250299361830768711565091651582682508439643530783384278336849418171100768691125966689221509198136756141644142130764283876251032225617145192972522812589864364732685314511002706424079120812003538366499528789637970943040445236978512813208100499607006082957599187125708879316919996904178730555659603748312777533735459007531005487691414899596347354226486744049641507872683162200273672610930498299391077460239700606360952632189861838749606023736693337739518227658530533738491808736794505271897284639423854896963134391890937310226590757599974125714752713670575146912063495889929944411467817434893759830530989188883952008623027613628160678670026218945918033522892820452503175905386155732909800814124325130704839478318071517889943710711468777836348150678257594955371527704518922217444826648666035768737812344958826949396642409407709676219853842750970833132675599524739728281054537929396832651361882869757989992385109160263072336650326297847853629649599707969053361084416580613903818180637608949864777197421431496109725781319152834584560508319025395235606734524804737100409368268571270160539538338878962591564296713617182673277825533512851486371745487154075661597316582168896235283537103560745822700928402378042069483193462113854498722653550606380047955497489039541718677102618892018183996507116437496107713871380681979649143664108585506629424506783608157699597369811228725937807104510288672920239513289233111583082016719724239411522499147181196208217840501674872455543921561525925494090554109776105267148925271400330789477439957428768546605763428142247842349037139522944395855864793050549219601556048045290939578212727568947872036796558882357819633727721196257099055533833247236982936381676846213263681565686642549157605493068498806609100614291430130912019985829660944456630283387250980295607231576952213017310593637751701205110086484225300425684102379654409243507634906164425790098665180366872589820751268005473621897399427438624563594414327748073305868474109161846275616587702077725141692271711274633693260239117693136734136863727721977857410400165782976583776999172899498440775308573746240635454285010099122890362574375778174)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [122767925149711262755541886337355050837878672966839606618662621355041271917095846031055376613745205530,48253119771937337701502526256969164382344014930871571349213581676287317888716467060176469533754997331577553395999,48253119771937338168761918550773012896645030649667796736844581347624326652688567380529490020592037148692867817792,4716002118273402986734204837197714956327410973885899135880818884801385045981358306344565868553392809673072961,5013591341936834089810965327658240204594721036120606562258247761003170344852420472231330593442203101244394504957880017237,74708332746279747632309277767810824575566570504768815473426358333033198780015908104048731925846095965170062958941,5890273409660319600678945135592387089843257096190384049287421407711386682320609547788427825076057646563434868,395289557171710674278497636767932886107253615698395667879523979130269631706398828865350864101629095043854077071040975,3238212052350653843689452640402903217351197418144387816389254986137370475892538977538079518166884798335363953583737381333,28198088885868895376998282606991507539744018099652146712881021556069131550343257896780859360270706352053278589028317407186172888043166274926809908155595528716121480551500718591]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 37353042849144189035216595904388728598525637392416114626844815134724902333461845006005027974697920041362820925142771355328232823704303029737604257027010704167382899731335742993309246885567389135087607339633772896881260747607816723749435360586769568936822262482016031843324108515284591478485854246181616571057346033252348439603945089711391874305220061559783245035794177691365615341792979092626968652086475914582549651303558305553073788322676062797489228189783848259607189321981351434757391641771655325235380867127688270966340451666423495453499512043544017163532332894033843139800394265182597628008854405850360232703448199287704067449174571829503113453755477903759427876178889537146064432630270929333989504008264461992978248876397060096564517482123442064440722537049705110653216017113757555049315001291059061870668131355775460134330855022804877392967290418456987692029606305169732229641217768315873683868623591036768950190869191811501734912494209370425269798970250106041474889673503998583383334007593443356404583373136712374187562654925002049056762575580621763761395782050824398330102002061828915235472959339157832608650184618944674609287895250346858276043789722037667990652161388894566067629852547231036046575186406594094541956489112484245093616165390364441126116697112495403606705803493007742003790968441142971162287640370833328059845470171940215109341494415503242718880803999883925261733239462518661716576708845432647410291574289528107493102663436272751927052906174827125307190289846423625567029193958931769948011495743581147122805432640444796733033800119669846047310148292098480638454085448271101456457308261683134967729748838512015236790323345990874590469536561659644082402182103821745834224401305346372229116851761699690983781560990270195657356867413643708423680100041364919290337251997190572647603576312189236630607892957505989188865388707950589428591731875317326831056041873788449226153682079088842482311556554119673391393005932941800847402561483053116599723605393975041021644246775687438025393995402472420164337512028834987913637022625516207796605893516142787417108335506005702527341020172578594155462172675487543178907924919814598315009637207235943413698705916840921690566752029886696752173627945701952945486036224226017262409480756228056491575986398371367331212772748254934379798034423054170626717916722039284975486683931299695602353984217811647689919443249998310324530337572789126340261354730278770684902691368973098622829610208865732437296913227577328712896626108002265549457869696225702728252315152067851815428790474698386696447435205563454355184361346962956708855024752380981234487653635233640780823468566816358433228663014120829527815270731299875807324529976845578824889744451962914412785779608266689640452513921635936757674796908153892)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [620619780107341599813061331961233035753829700331406112192185096654858223825792343068249310970009290989074976711221876,5084117238639342385668598431430495101455185202513816563653421568383040431333606683144639619053318972017864569224211571317,38182514128554680323515763366410125886787684908527550559212238330650881532969388684400029887710322691784034067064,315254232085284384550766894903622783141186827104001243318518370088895450522187026530936144667486608605305322961216121,315254232085284384550766894903622904595046964393706524853207008409927626559940966054416403715295202431730411592852090,5003421929949126512400920768765613143176696114905042513848886318184218952143117141803947272471776970567372751393905549949,45615424231674984582240550549626814344482343020220085505539216202437810154010819199599473208778098215329089028643683626492544,41731720415032274118442014898695980393790403650194157236902573594439583297697264492799512341769060941668545785951791209357957,5124467356060794516985476131077051820262216808983150171247653797007691564167857784909117035667500504610950795148033892998,5084117238639342385668598431426421029502516230341279672276602812060937494546274810643367338154610209418337895811844776589,289791906777763158809924283651164086926,312791155741088583963230965971096682135833159485308899397040856034096993694311148110249440662785186889455053083615888,4660951431707867741036877500507168209227067134808796436727175667975523458179829506710999621644423687630332561,53062934981458148152220182519193726614409412791035810444422113585985281972151185152390125082446913558996362306199,568963797815901823857040740146665445749845515606796921771100654999719182447339895049775987444192016179926,334985658634514376574805911455626175193,171958756401414012819394611610937830989734420401190978667705040414786638623194103706764787671567467860452420708472605765391196890,4660951431708468564805559330748292263853200864501426302412435227447976666421205789352869208859362073721807580,4660951431708468499618915936210299497174372289957330921540247763959983441774309900724574724919273137738195677,41979636580850028683162940884477869626731153292076949849326577259388050647862483707154559578441553792099660278566257258767070,568963797815901823857465839770020336560602782961232340090677047195949882379371503562829790714461541212895,4660951431708468507768551993382681848336721589038837792971320204801761648609273207430192815485934300586681056,4660951431708401750024043286353418888637987558987380410553992453410495155965345378119868471220567094847447777,4660951431708401750024042861209331371480047382677374716895330972818767137844800201822771706422593698784191202,4660951431708134751644552747449031993766776188663049378830036391222523757643822424357049126353840828523324131,568963797815934417925360442791170828325095243375212858715507030636605109748148700032126198933923915997924,5124464892984450359262736863552051823701997852269196101357321040987115397539354459032371889873332191816929390121803948773,2562385147830997679826788073235224020056745243408717953267762064065950497429952431169129612225475575370221975306638566119,312791155741088583963230965971096682135833159485308899399853046705285427048191529129535351948274779674853755962106600,5215247115260943201287518746300178671012049485084128106295692582724345059729686840086934709949730358247267191156340007657,5406898473400205948176043997347277208559957336895672038888593081842596250426249272500853701013490587924150629701192360682,661253098997373405133592215773060787804450408953724510893015726528869868208613127370296068641587549507820547991511788,646477346673725475428987575735506932627545506727299968392535116502277722544301673391015718796005706142518062495146733,656327848222824095232057335760542836078815441544916330059522189853339152987175976043869285359726935052719719492723438,636626845124626855625917815710471029176275571909683606725548043151216292101427370738162152232284477232316405497570031,641552095899176165527452695722988980901910539318491787559041579826747007322864522064588935514145091687417233996358384,46276480200465233199562853873940727378262168435194496859287359972630889941184754444464921589649809126117117794277966701765361,2562385147830997679826788073235224020056745242503650503865495809395514219489236470300348157518354071323795414870889964274,79967838809715181610922072236012371600025231896083286724993759674466456329235722903550382111277185309168791298803,5084117238639342417026391953779730306572549359997651400519054103229986578194813852459619055643758330842495329182618329845,5124467356060794516985476131077055800730127873025822918294758348191685575266527588037787263490055263638736986868002431734,568963797815901823857040695682503178620426472955538681429196455467931761834195206466064992741065477956343,4660951431707867741036876529024491937992470852811767151907695174725308920358287465368016896211721438279869176,40988052627664655784728347594576817258871657959656451558359201500648147069004767910563522404846315041218490759024330399654649,41979636580850028683162940884477869626233830055667163207171195011241229807762027556357211861001089815206500781553723883234042,656327848222824095232057335760542836078815441544916330059522189853339152987175976043869285359726935178829306494296827,312791155741088583963230965971096682135833159595790765779756111336175597830804740132625873560081829302982313351684860,208512755167825120359211740088807460932675194518665604493500613063087770947114801245550765080357244565223702314920473661412582141,312791155741088583963230965971096682135833159485308899399853046705285427048191529129535262816591951217565747250307838,38182514128550852534574092525768637956034321239720552463349134684591747782080656754441209180273173204754558460671,5366550819055098001462670260284730148023555683882715421500614029568309084727439275460587186536927299864774721600584000258,651402597448274785330522455748024884353180474136108149226028653177808437765738824717442502077866320723728477995508483,38182514128550852534574092525768637956034321226233996508771123865391287481468692520645712163774512135894556844804,38182514128550852534574092525768637956034321226233996508427838871349730675575090916374029831754317652797369197317,312791155741088583963230965971096682135833159485335864284439940097424837019285313262653343419105236516904467584623366,5084119701715686570271008768652115244938594329752738868695110123746930948129698369677624316489545849422951193083914593031,610769278558242982470648637315592909645845915217436525371038576965150865031278047529454543141592521615652523738243848,568963797815934417925360442791170828325095243375212858715507030636605109748148700032126198933923915997961,45284896247279860025886027850276864317894692187956874700538438674915351456428354437102325426141792171634275588446362871636748,5124467356060794516987663682187239944183373971311407681756181704491071339145349974236443179694127452179414963580116771597,41649108596454904383684741024962067631094912537350785933078375833989354594386411500907613780961049445180429455724984894857998,4660951431707867741036876529024491937992470852811767151907695174725308920358287445560976267645637039893881615,38182514128550852534574092525768637956034321239720552463349134684591747782080656754461016220901739289152944448272,171958756401410318279811464363564688771521388761824501167109708285914381477950558661568073230595419426972409236262317237072929553,20991059131031532993141047895942955172304857026591714510586942193282994329396528904513005270593305891372718351978959242109714,20991059131032284581838389907392784978654842169744629895212136405622152227958822286635551901954757043256475207823856498746131,312791155741088583963230965971096682135833159485308899397040856034096993694311149439802034233149368701166695743595284,38182514128550852534574092525768637956034321226233996508550444507506599485865090548637017928424128507976286839573,620619780107341602273718397340628813156412255895519399890812687223684635819822749916962620631061307623128780851225366,4660951431707867741036876529024491937992470852811767151907695174725308920358287534702331093207873811319464727,312791155741088583963230965971096682135833159595790765779756356541455023970723698799939268073437622015735827542418200,171958756401410318279811464363564688771521388761824501167109708290852100427019134729550889023789424081483370538115387279422890777,4660951431707867741036876529024491937992470852811767151907695174725308920358287445560976267555545255868736283,41649108596454904383653384598571594673906506672078859554216547272914930188725158520997476143454886896688208914058654557250332,38182514128554680323515763366410125879549354115013569127247592092092240515430919716579050249019942911051374371613,38182514128550852534574102473994065478010493416432106769913284652882387034912829698501098806553719294680553857822,4660951431707867741036876529024491937992470852811767151907695174725308920358287445560976267555560649299960607,312791155741088583963230965971096682135833159485335864284440283382418878576091206864257615090556333876915956908925730,312791155741088583963230965971096682135833159485308899399853169310921583917001819128762036076196827595609938642182947,5568289090780637735029538945678956837498696289670301212931054381224920295387248000038445224087226269642550888686390715173,171958756401410318279811464363564688771521388761824501168766248748654392429067824022160231850900911665675691862204690387978789670,23487484783074155775568954479508784717401394660505823473823630214630981660842438997029006243468782134526079444336565509633387265259578152,60277657795739363828296666912530569962507509406035933129924701369022001858351919058298918824293388508654397924281,493794572662696868481406295357398108162514617435610011210724004105428081040433220507365856422999748230772655306941378,4045165139252812746599680371486313915456401547708386215529211114218151906489052426352521957550213165750496409188888060893,60277657795739363828296666912530569962507509406035933129924701363906656826709648882083547370970345933973946999780,493794572662696868481406295347450429132861518600291470711478356079893628030394960369939724315595317985027584168141807,493794572662696868481406295357397622406357808493747994970026748033118409684581698639927798945886467858977069702685695]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 361000789639747070110096872741674915220459753258412052867901403699279618447014391459172020807799898840225814055581411620835912097835204380112596450559113306650062557466684494474017049147035397101159907023948456792055879698319512365991514688096321867360645643650891014758942594223287633158319252718559686011852404191317107400687006112380550480196207766040116477390424714488956180033799057312200181520293460822088650683255895958418504578335507445071337742096431222616620412879704199100221760055170998795821155594421573202935911598651903844423833026885558413325082191933506428140499221417006586310645176853821799931755167917173236130839937099761959874771876456437035548330583233558214974890203097651478398502530717883721443966707529724452975758065784172180448035413105585705166219942496044647061831474602877429817526602475580421121148407082671738936709392960456316246921412964395442715935439232292626172034820738821613860150547903131973920246945013205579351021735077195762441058202230592325204468211204555188456644731286633941666935254800322748806353957180134591484617755288276344932485550784181770494474925928989044578835347100251936112889131461320841130873418857055709411808131316585630286700922314388721374954193801753002946770164974897775101884791684378918618078382502863892101464494839692314515851750589364895707928581161973699742871318936884092475783186727381602045833547763838361783958586220028779707556398073896240923473720510408541490007858343705582513359282097036866865280455177243265736082448111925509675900715502820698383272957490823535247816894000896470602139101252276662333777757488808450653561038671130262844548080489625025197954962211423144248655164554049486555372372385012861057259134688444221804054061681303406272407357700971580693822835371750375808825682963459499679663769283658876933925591647724539089194922227120737833263216095696114748767720054611738696754609541864627256454512900161264889484092881676997990199952986140506722622248112015866426609131551802788056072254430852260727252316526589050175448707220687607429024447535724045557112553029290565211363054092842964898535411965657244480478887159732889019922155342609557538508292556775114701336822736893881748165880633481641478474801915249421709835466755842193419164778764017500702961820061863391675563014131745640935571624010096522696559905037561864208469986008571325687127665099906092841588009050580242095225448545587124199913699281853803651847881583705408955965073292960927922379129222607889051163462935149679660370578495017481508327441898462326804972178466494403627898592804342982974977224311726814353060614404613205242455711813866101931059061921557402420632504963440963115688858074864727577912567085125532695990789005553039267666299695755326126644821404678350279249623010365775665194655830519045737506992446915713495927921943050764411674822393305973495704842651052429013140046440765301616827103160838713905682447260204808376970859752879797290802730926567031834916822728796522216987106577800963509894180549017647502371715475219668951824522739302514861365442304944937556526709979893056227059680153709274186219020117409782349028391916227851423900150828422463147335263980498667631200040971419573789015438245132497479268)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1219686991570862150468904776200124986565813,454392566466302389269127255247306815327781779219398082494680101198514290846228940685163611835825956396467773862159718,109644420801013191209306872974649322645759656381480332000107997716581553921899590491714297551606883687,5568289090780637766386785955764991985228257758158437089514820323964908514119140656877916042489162751142822481034454607208,233962301564954213651421260540050711915,233962301555014425119827921705714099572,74648409204485000419346837340767380800108945487188933017295668014022305934709575720138086719238022642,349989309384438961806928720442909193608648372045019665504356518686014174694013196624451262120111173975608719172451526641436435956,568963797815901823857040591921935051024492932012686206420404923048789996701795151145466497202386358085109,2562385147830997679826788073235224020056841585140840491841952805365425681162067117859977521364814343277713766909856556534,312791155741088583963230965971096682135844920061137755351800879561209189594978896222898358735772165802703635318154743,2562385147830997679826788073235224020056841585140840491841952805365425681162067117859977521364814343277713771308976809464,312791155741088583963230965971096682135844920061137755351800879561209189594978896223060657637563706706697003733198329,3712296990905672186214347040720300666031087922112069950935980580828079883621811280572545982597403691887736223877400995322,38182514128550852534574092525768637956035756843400604901342880805811668651730822292834272306612813208335430034939,1674864454005373585503641978689029147382901437347832998263110021799898685835467120200820742268361988660580519723480291009388563506684,1674864454005373585503641978689029147382901437347832998263110021799898685835467120200820742268352019288313238317185558052174154540541,312791155741088583963230978199280783244925700301640756600678615446988973435772189829323669221195015131227479565510142,312791155741088583963230965971096682135844920061137755351800879561208824085743298283766179484697546275493797722957311]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 970035186113927114458698824267115739884044145329937632119949392765818978475945448809563889562736563410290581836995786686211287622093451998145673256350593029030404669401174356782119300668328779648036127687624097705983846334872598288780451483982966517347954135562716364532146273684906168726497889234074219552045389364396416955632140751603743430249894988266678466961793147453744268510967734452218061263115786467113430336245766838435950582748909726971820580751142092384627345635636147662346898202743452238444195849870407416540702419228672735103222192809255047736522673511239306558992238233848951304442350699154481991067217684062860600909771134576925987868370389485206161759838923150858557057066669015773472796227679876479047818398222617343861995093795097925784120169441998145554186798785017138471661028311925115406611082818005349748409903419647347165343505175814264040510604670083812406712574719424069054317171207623250908663170453922563763156652574048359561976156744735438590622081094958597364997975117049077853132777808834393328069262426235068441269053949591002607127724359633832346353543529201828119377258433144027841895131353928922369357907444261256538807096102980970819079060346611792990646008510914830377098143468193702253763942523556118745132722067152416402760729262203440806677696614553215241550945341111837108390534378825414538452478056587772166169962683421649365193041858656509278865501386737224163829736010529135614972940077254721338447140212430127481541697744386284514277131502426802901736434405676246891150557608833624575964968793660950897132550397760911941081147583192595720686832433324427518416812708248526335558850870364544135573218622499183915258412343374463450760455854261146921661223761340543146568423206797765032808799669732942791929874919341236813257726183580780400224358526714344698186520181006791142744019957823833679849267298681469822715377400122420238687755611163657870214754787896807248884994686084353536858039494812043137455592745223709881738347236886911789856593407189165182467304123044312300945570888819698517149229447990197412514071637413193437999434795785454909540533471336626026358972977462987538641272392289056321472596403839074748485037712789660062989364254154150197425772308821783084467770421505252448260587183831444892005360653481659999882012557906373272614714086875424177660311935671213867595855030218814617799332242830660417840868784269013784585115208286449550517651087463843356919621033887349558087855879600853823011008451434982187931041330021567471864744098586960289677112719748092589761289817244966292652743191299094604530375354944925417545374842400762864747193815594754511545769197622913585787839392129566642730275739904973327986064758725760841056667635587581303234077474800933502710762236102415004589521747028821551489924748610838451719994258137439519058414282686833142954897859103441481966390012076676504495484035993401062852106)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [38182514128550852534574106451730016873017569665627573602251044630286826766170253487787962125840544952666359440897,1408686132440383593016480658316805993345280284821354392256469771469617444726446418698394279070559172638667161062063962180739081020934,641552095899176169081835296795951917460287233110253620968769695632879887950889922984622258875290408368906185738397192,312791155741088583963230965971096682135844920061137755351800879561209189594978896222898358735772165928813222051292833,20991059131031983986742506300163309446989064990379758138147587941258134597557508478314045872177304080633526941797884551603874,315254232085284388378922991936351579008409556346843893706178130417901269859877797302970658825139057643049952387114662,2562385147831254583034769073290104222925141595246101983966867648735250018166964742894480251755521728739175331603933144743,4660951431708335000429170332873024332847524407648065909372874815988614981584999927618212446204777119891957418,312791155741119942577373009777636238058302917133923496472368000758876101205188909670097151350887381325652793116173995,38182514128554680323515763366895667109956525222102017840029199342177573071283052533416190876329183149789888489132,312791155741119942577373009777636662891141298421957739483814886714184485487327209009400491509922160310355696707282605,24957425206979715608114629666343765666826090773162737462864965525267728937911767275456224218164172386138860863037476519913177,625545030881890908347464368294278808226944312626180256460385723770134309268370304326601080976215256078534272442541790,69453588600573953107548924807314626961364876143383570027256271150472694415809641690279983275057457065,127616192297507241066434250416862832555,13720489607212020412445835089420526775360728574753447921771397298584770044237576143965205888340833564565677457593361603750773292777187248,38182514128550852534574102473569099247142403993931967369252599336028257929591155577231166316637957475851617544123,568963797815901823857040591921935051024494578722545152509023677446331948482756873455042353834787501877180,315254232085284388378856242341479050568303048693909084839004911416836110173083050771618196709003098873144089742780349,568963797815901823857040643807647200302770923195737394542761321079091940634390622684137378194601963268048,41649108596454904383684741024962083932853278813747129144353087838629672247238578487168443761929748026055582029556501492901841,20991059131031532993141047895942955172305646265474670376618684584924977323998334919492380722416320287321726723705435630708693,434691563368105149662987735197235008425241909584165359160705954496391429960480335379456458896505838475856453669332954,171958756401427557108662826066452229743316863643126131987053671034246798854250780024600666764892157684623011621492270508667938783,568963797815958862357076456624206049673356158725385142483545480718048868683752739018173070164154873128929,312791155741088583963230965971096682135844920061137755351800879561209189594978896223141787275978313388392793543649251,4660951431708335000429170332665495958924133629240487717617488738285371821594288726105590211420793176393361393,780531672905078695014023557110755276351976045544750877144545478030747895559667555952624929897469669088211761494397532001816120725934908414994431]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 3499227548733152204800379459095282402854168302354205782722337098076494438483907289050753620820720079757457798342204886944600543571918623240809391348744190008627427016657701873400966206772046060473849556906224024029598891979257060038960618668463544209569330005098488733846072819075946074743521726675069664792654917777223509202767605242543776602887265155373643340028696258042658088430516217405914433052890171737131252289196160406347065995049623633189553427158286880963498215116243473785777447212724962711170940422315951064917613890950045569634264867116644994391971061666940973341214299650551569545068882013592723713230319526890588452769206508311015474955841842250888191790607910377744167321226520381200443909995957327710793823912142775658941461481260779560283642992508179763319828236922736147009807288389154836055889117008461895607787041147639316633381849918021931701685812181864477080688775967990671807827173489180413697893010832823469494393835768142648649980719205154189985528669825994838258387109382097738149859107867873082981852662181142128626519044401585565086092278715673858611463952040756432158532552823410104810164898622731625726653951530353372082970296049115174096750436769189755353679255903080531049527965016213106419952193170146779315332593208554537854249468412121622311337062158673719697684721839953465115204492673401581960006157211122733687799145300886402605800981333834416061067462786141588757807501033121090581561866530607246221109041066966928459075329233810623187538894262750276349601454126622337655071854012401285001418611286526678585132220951340886827879784589157252192710116996744808121360687786322394584862597599051920318288684776996747932687366257888626379994770753996259225021875751426758231132763444250159196922559234154780348157791516158703045394858017537404118739498324933592584556868593640155229750716458104056744526482113705409299999328554041937887804415387700071804963210255663126167163674856000105716279211408192050347126835117206864791752189918702463476865492029646868534798724874434699703466298265330370958979914036668703278864656024121125745339500780829771627617956021899630779719728396804259298138743113047930504217188279571671186258631778494050008550247747125072275777616698648959773146305017482831343391343167136936957017450267916140679711843562175212757787561586940812123949522312825606212195378690903690205324822291539259985273700828980250258527462314447895479953005448734158760938225415186729078077599367640904765537530966564448944373417774617060123720930160370506145680283488943841572380542588516421316951013694709369219674506459277767994120870661545011057149725161363508662309651040285671774671470294712655125540736062346004895124869797478834637403727297046276006938365761632800477132928933484255055102121494034536841957252812046261276033513669169305090362653196396962240582466146144647414028403878443875526910089135204763212525750555775615477825404627107261728952241763080474274672544030638237398369504465248667115395656537853482333830452208734599654)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [568963797815958862357076456642299888832868530666069902419354154250395273463765735125112887255872632367133,568963797815901823857040658629034622679243937412823475654814106127926138669445148240660911314988100069623,568963797815901823857040658629034622679243937412823475654813526297653301149800835527983960273880539572592,53062934981458148152220182519193726614409412791035810444422113585985281977597697189875056017639872860822320556402,568963797815901823857040732735971734561609008498253884209326968514326854839175699092491875273266962737639,1408686132440484460920579594109382917263785634409260466314488882409514096634046194900573768209917933054585507639454618933817847687679]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 96426943484332787574632014891762078040225497403525733811246204415296393897281753956079709123995485523102039796332531264446987483844723967931010842801641704315347044557848120196643291287373914829290759597138860532165954063000018563766402906746660615893817023203433857077975886248719607278255781491573864402430395910037630636698354454643757619058879762999197331410064147426473524041299908324551324892548640256864628996278380853955749457739075202094014766292241430233212498226103185656609957305582634363377610232188630776761774130331927496127719077566281219026016533234517426233791514447145810237227760476974883749010676969886459137535291480702478681086913443984750012478894671024150885573682013286159888675310924745257788632643191534064223223103159813645188264740543428527295382182530758726451155631499388270082192815241267568293482814778376810577247076991095923245423873950098512390444640653955954435082932789737648498290216549466640896674277492021351395291952803970616500355796685102695424810038878790531699661781338358254807923743196128978613187833611165262312534656876402129893125356000199531589594851218686662356300872511583262851836442213176291650200988086580437873426151006609351703827085764329921467046227179368555042663964442302420832580510490933764876217835109461222626225873704145024918668385421471085290030347858758652797527098735655546758167495899443075505201185023783261905318982116861119661143626562229996979216792530886561657168729574338754429394876013639674878494518958168064927756420578208608744034113874887743265570130310879971840186118560301427549998393888784263685454718354117398249042159287095247541408483037345863970200245529996383276725724542341884008235160412986493516040605638284699934556077341715830102269548854149168414185009567025373678599226691001688282585443278752286037205903167992597752665692506536127327980832082270919455635603997974510237869082368243996626636361029977169867795166375533834855854772321733998615895559455768706817951030890815113580213879646441887771950958980018294059872735445240981395364524646458193066078702691546113335629279141291271947276417094008704983459188132300325081418201329536985066324099026549902561374806113471935683968618069008298190792210472011259662811614764407179047726999114204504278192373684133483711523153825745774975377458161620402855118636898234839664355365458259589661388330519615529650205431117988700004683705847082619171467865344012056089648385507923317386558866376847771114053889679294164977184913157817866226774699931149754352173793221510083490069844413745071072192413335787485194234198395338421270668119568402094356177451608932925419448728186978609998662048462171696411691539968315420586532504991482993035241547065730664020252894733727453749622778716886855879651695296987968486007138572458430509697105668058024284888702438309618076582359246595778622462278517483305016164428467423323929820405424992880060481273338171926910240628566132519773883377436003625674908060630425541)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [8478221264718500135198840378551707432038657958058624266246070282659837030872340135699553326311969]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 34 s13 10752 (Replay.Compact.unpack 34 10752 10698172904523166992645652333104085760029141867785109738121908684175314998957570138421764529377556304895887964802633153560573578829246519970973799440110955385178813037871254443433868)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 33471151037807814762211042805847110223773873734984130497165039248969920937992 := by
  have h := step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))) 10785
  rw [show get s14 10785 = 33471151037807814762211042805847110223773873734984130497165039248969920937992 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 33471151037807814762211042805847110223773873734984130497165039248969920937992)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b36 : f 36 = false)
    (b38 : f 38 = false)
    (b39 : f 39 = true)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b80 : f 80 = true)
    (b86 : f 86 = true)
    (b106 : f 106 = false)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b124 : f 124 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 33471151037807814762211042805847110223773873734984130497165039248969920937992 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (33471151037807814762211042805847110223773873734984130497165039248969920937992 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=72 ∨ z.val=76 ∨ z.val=79 ∨ z.val=97 ∨ z.val=99 ∨ z.val=120 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=161 ∨ z.val=173 ∨ z.val=212 ∨ z.val=224 ∨ z.val=227 ∨ z.val=249 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b36,b38,b39,b48,b49,b60,b61,b63,b65,b76,b77,b80,b86,b106,b112,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b20 : total t p u 20 = true := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j4.mpr trivial)
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b36 : total t p u 36 = false := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j12.mp (eq.mp z))
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b39 : total t p u 39 = true := by
    have eq : total t p u 39 = true ↔ (∃ i, q i = (fun h : Fin 6 => (38 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 38 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 38 (by decide)]
    exact eq.mpr (j11.mpr trivial)
  have b48 : total t p u 48 = true := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b60 : total t p u 60 = false := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b63 : total t p u 63 = true := by
    have eq : total t p u 63 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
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
  have b80 : total t p u 80 = true := by
    have eq : total t p u 80 = true ↔ (∃ i, q i = (fun h : Fin 6 => (15 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 15 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 15 (by decide)]
    exact eq.mpr (j9.mpr trivial)
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b106 : total t p u 106 = false := by
    have eq : total t p u 106 = true ↔ (∃ i, q i = (fun h : Fin 6 => (41 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 41 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 41 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j13.mp (eq.mp z))
  have b112 : total t p u 112 = false := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b124 : total t p u 124 = true := by
    have eq : total t p u 124 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j10.mpr trivial)
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = false := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j0.mp (eq.mp z))
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b36 b38 b39 b48 b49 b60 b61 b63 b65 b76 b77 b80 b86 b106 b112 b113 b124 b125 b127

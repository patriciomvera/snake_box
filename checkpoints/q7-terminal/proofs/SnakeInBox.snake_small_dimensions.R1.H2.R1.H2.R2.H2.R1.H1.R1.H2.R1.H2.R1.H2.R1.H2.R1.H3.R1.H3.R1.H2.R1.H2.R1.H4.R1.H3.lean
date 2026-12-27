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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 72018481422339) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (leaf 4309251)))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 37933755179011) (leaf 643768717489364360317315907589)) (.fork (leaf 4243717) (leaf 4342021))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4374789) (.fork (leaf 21441483431939) (leaf 39033669476355))) (.fork (.fork (leaf 21442020302851) (leaf 39035280089091)) (.fork (leaf 648721082183211673325238550535) (leaf 4374791)))) (.fork (.fork (.fork (leaf 13745036271623) (leaf 22541129293831)) (.fork (leaf 40133315338247) (leaf 22541666164743))) (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 13745036271621) (leaf 22541129293829))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40133852209157))) (.fork (.fork (leaf 40134925950981) (leaf 22541666230281)) (.fork (leaf 40133852274697) (leaf 40134926016521)))) (.fork (.fork (.fork (leaf 40134926082057) (leaf 57729259741193)) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 24740957921293) (leaf 17043571204103))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 43432789811215) (leaf 43433863553039))) (.fork (.fork (leaf 43433863536647) (leaf 43433863667727)) (.fork (leaf 44535522664463) (leaf 9346855575561)))) (.fork (.fork (.fork (leaf 18143082831885) (leaf 44531361898509)) (.fork (leaf 79715733987341) (leaf 673482905652448238364382035976))) (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 40] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 673482904471784551806394269704) (.fork (leaf 673463561658670717739598970888) (leaf 4227345))) (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (leaf 4342033)))) (.fork (.fork (.fork (leaf 4374801) (leaf 46732801155093)) (.fork (leaf 46731190509573) (leaf 46732801122309))) (.fork (.fork (leaf 683387635040142859982180859908) (leaf 683387633859443150674689409028)) (.fork (leaf 64327134912533) (leaf 4243733))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 26, 74] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4325653) (leaf 47832446984199)) (.fork (leaf 688339998553290462583100424198) (leaf 4325655))) (.fork (.fork (leaf 693273020434023940974270644232) (leaf 4227353)) (.fork (leaf 4325657) (leaf 85218258296859)))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4292891) (leaf 4325659))) (.fork (.fork (leaf 4374811) (leaf 52231030431771)) (.fork (leaf 53328528793625) (leaf 53328528793617))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53330676293663) (.fork (leaf 18143888220177) (leaf 53328528777241))) (.fork (.fork (leaf 53328528777233) (leaf 53330676293661)) (.fork (leaf 35736342700049) (leaf 53328528744465)))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 70925010083873) (leaf 54428308889603))) (.fork (.fork (leaf 54428443107331) (leaf 29140078370853)) (.fork (leaf 24741763391493) (leaf 55528357437477))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29140078338053) (leaf 30239724216359)) (.fork (leaf 25841275035655) (leaf 56628003282983))) (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 30239724199943) (leaf 727958917284696619459446849542)))) (.fork (.fork (.fork (leaf 31339772715047) (leaf 4210983)) (.fork (leaf 4260135) (leaf 4358439))) (.fork (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)) (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 732911281978543932467369525284) (.fork (leaf 732911280207620468745741565960) (leaf 4227369))) (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (leaf 4374825)))) (.fork (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95111849812011) (leaf 95110776053773))) (.fork (.fork (leaf 95115071037483) (leaf 95111044505637)) (.fork (leaf 95111849844781) (leaf 95111044505613))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95110776004621) (leaf 95115071037477))) (.fork (.fork (leaf 95111849811981) (leaf 95115071168557)) (.fork (leaf 95115071037453) (leaf 34637770711055)))) (.fork (.fork (.fork (leaf 61026049777679) (leaf 96210421866511)) (.fork (leaf 96214716899367) (leaf 747768376060085867642511212558))) (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 747768374289135386171611070478) (.fork (leaf 4210991) (leaf 4309295))) (.fork (.fork (leaf 4358447) (leaf 4374831)) (.fork (leaf 26941189365801) (leaf 35737416622125)))) (.fork (.fork (.fork (leaf 26941189365777) (leaf 62125695688749)) (.fork (leaf 35737416605737) (leaf 26941055115281))) (.fork (.fork (leaf 62125695672361) (leaf 35737416605713)) (.fork (leaf 62126769446957) (leaf 62125695672337))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 63225610018867) (leaf 31339772813363)) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772))) (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 4358453) (leaf 30239992635415)))) (.fork (.fork (.fork (leaf 34638307581975) (leaf 100609542250535)) (.fork (leaf 35738356228151) (leaf 35737953558581))) (.fork (.fork (leaf 31339772813353) (leaf 35737953558569)) (.fork (leaf 31339772715033) (leaf 35737953542185))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 91] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 31339638497305) (.fork (leaf 35737953443865) (leaf 772530199529286403885239795736))) (.fork (.fork (leaf 4227385) (leaf 4276537)) (.fork (leaf 4374841) (leaf 35738222026797)))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (leaf 68723570810925))) (.fork (.fork (leaf 35738356244535) (leaf 69823350956091)) (.fork (leaf 35738356211759) (leaf 35738356211743))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32, 12, 60, 92] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69823350956087) (leaf 69823350956079)) (.fork (leaf 69823216672815) (leaf 70927023349823))) (.fork (.fork (leaf 35738356228129) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)))) (.fork (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (leaf 4227393))) (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (leaf 4358465))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4374849) (.fork (leaf 4399639) (leaf 54430456635395))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 55531042054213) (leaf 46734143692805)))) (.fork (.fork (.fork (leaf 802244386511814693860875452420) (leaf 48933972287557)) (.fork (leaf 4243781) (leaf 4342085))) (.fork (.fork (leaf 4391237) (leaf 47834058006599)) (.fork (leaf 56630151028807) (leaf 43435608825863))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 47833655336967) (leaf 44535523123271)) (.fork (leaf 57729259987013) (leaf 812149115899509319876720754696))) (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)) (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)))) (.fork (.fork (.fork (leaf 812149115899509319876720771140) (leaf 4227401)) (.fork (leaf 4260169) (leaf 4276553))) (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4391241) (leaf 817101480593356629586108497930))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4211019) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590))) (.fork (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438)) (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414)))) (.fork (.fork (.fork (leaf 53332689952847) (leaf 69826438225999)) (.fork (leaf 4211023) (leaf 4260175))) (.fork (.fork (leaf 4391247) (leaf 53331750412361)) (.fork (leaf 62127843434569) (leaf 44535523123217))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 47, 55, 63] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62128917192783) (leaf 53331750412305)) (.fork (leaf 62127843434513) (leaf 62128917192777))) (.fork (.fork (leaf 53331750363153) (leaf 62127843385361)) (.fork (leaf 62128917192721) (leaf 51132995625029)))) (.fork (.fork (.fork (leaf 51132995510293) (leaf 841863304062557166928214392852)) (.fork (leaf 841863304062557166928214507588) (leaf 53332555800661))) (.fork (.fork (leaf 4243797) (leaf 846815667870933741150711365654)) (.fork (leaf 846815668756404478836625522758) (leaf 4211031))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332287348821) (.fork (leaf 53332287348809) (leaf 53332287332425))) (.fork (.fork (leaf 48933972287513) (leaf 53332287234073)) (.fork (leaf 52233044189211) (leaf 52232909840411)))) (.fork (.fork (.fork (leaf 50033349713947) (leaf 67626072629275)) (.fork (leaf 53332555817045) (leaf 68725987057755))) (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 70926889394269) (leaf 53332690034767))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69825498701915) (leaf 53332690001999)) (.fork (leaf 69825498701911) (leaf 69825498701903))) (.fork (.fork (leaf 53332689936415) (leaf 69825498701855)) (.fork (leaf 69825364418639) (leaf 70927023611999)))) (.fork (.fork (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)) (.fork (leaf 4227425) (leaf 4260193))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113))) (.fork (.fork (leaf 4366867) (leaf 4391265)) (.fork (leaf 876496006111077417330701516834) (leaf 4211043)))) (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4358499) (leaf 4391267))) (.fork (.fork (leaf 59930430972003) (leaf 57731273482279)) (.fork (leaf 61029808365607) (leaf 56631493189671))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62129454243913) (leaf 62129454243881)) (.fork (leaf 57731273269289) (leaf 62129454227529))) (.fork (.fork (leaf 62129454227497) (leaf 57731139051561)) (.fork (leaf 62129453998121) (leaf 59930565173323)))) (.fork (.fork (.fork (leaf 61030076801099) (leaf 67627146567755)) (.fork (leaf 62129722712109) (leaf 68726792478765))) (.fork (.fork (leaf 62129722662957) (leaf 68727060930605)) (.fork (leaf 68726792429613) (leaf 901291679798411096616602468428))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 37] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358509) (.fork (leaf 69826572574827) (leaf 69826572574823))) (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (leaf 69826438291503)))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 70927023743087)) (.fork (leaf 70926084186193) (leaf 911196409186092209084383756336))) (.fork (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016208))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 53 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 4292977)) (.fork (leaf 4309361) (leaf 4334095))) (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 67627952005219) (leaf 68727329169461)))) (.fork (.fork (.fork (leaf 69826975031351) (leaf 926053502751125314043747418166)) (.fork (leaf 4211063) (leaf 4301323))) (.fork (.fork (leaf 69827377979507) (leaf 69827377979499)) (.fork (leaf 69827377979451) (leaf 137997233135739))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 51, 43, 27, 123] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68727732068443) (.fork (leaf 69827243696219) (leaf 69827243696187))) (.fork (.fork (leaf 137997233119347) (leaf 69827243630683)) (.fork (leaf 69827243630651) (leaf 137997233119339)))) (.fork (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 940910596906454227163330347068) (leaf 4268551))) (.fork (.fork (leaf 70927023792239) (leaf 69827243663423)) (.fork (leaf 69826438225983) (leaf 945862961526514563876414799934))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [55, 47, 31] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 4235779)) (.fork (leaf 70927023841377) (leaf 70927023841345))) (.fork (.fork (leaf 70927023743073) (leaf 70927023743041)) (.fork (leaf 70927023611969) (leaf 70926889525345)))) (.fork (.fork (.fork (leaf 70926889394241) (leaf 70926084087873)) (.fork (leaf 80823031193603) (leaf 80823165411331))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (leaf 4473219))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 73, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4497955) (.fork (leaf 4538755) (leaf 108311895646339))) (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4473221)) (.fork (leaf 4538757) (leaf 91818818592899)))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870)) (.fork (leaf 4407687) (leaf 84122371432583))) (.fork (.fork (leaf 84122371432581) (leaf 92919001391241)) (.fork (leaf 970605443289473469417939566600) (leaf 88520954880137))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424073) (leaf 111610833232003)) (.fork (leaf 95117487743109) (leaf 112711552868493))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 114909770817673) (leaf 114909770817553)))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 4424081)) (.fork (leaf 4456849) (leaf 4489617))) (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (leaf 85222151577731))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [80, 104, 8] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 99516071190661))) (.fork (.fork (leaf 100615582834823) (leaf 118209782161559)) (.fork (leaf 119307817394327) (leaf 119307817394325)))) (.fork (.fork (.fork (leaf 119307817394201) (leaf 1010224360840220446634527490072)) (.fork (leaf 106115288539289) (leaf 136903761797273))) (.fork (.fork (leaf 4473241) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (leaf 4440475))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 108] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 92, 96] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [76, 92, 108, 124] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (leaf 4571547))) (.fork (.fork (leaf 121506840682651) (leaf 88521357615247)) (.fork (leaf 105014166282395) (leaf 88521357598865)))) (.fork (.fork (.fork (leaf 106113677910169) (leaf 106113677910161)) (.fork (leaf 88521223381137) (leaf 106113677893785))) (.fork (.fork (leaf 106113677893777) (leaf 106113677861009)) (.fork (leaf 1030033819615609698666218127392) (leaf 4538785))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124805778268291) (.fork (leaf 99517413499013) (leaf 125906229502117))) (.fork (.fork (leaf 125905692565637) (leaf 1039938548413022026771641434148)) (.fork (leaf 4424101) (leaf 100617059360903)))) (.fork (.fork (.fork (leaf 127005875298439) (leaf 1044890912811712427400822308902)) (.fork (leaf 4407719) (leaf 97318390292525))) (.fork (.fork (leaf 95119232770093) (leaf 103915460059181)) (.fork (leaf 97318390243373) (leaf 103915728511021))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 66, 114] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 82 [81, 84, 90, 66, 114, 18] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 130303739076653) (leaf 130304812884013))) (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4506029)) (.fork (leaf 131404458746027) (leaf 131403384971311)))) (.fork (.fork (.fork (leaf 131403384938639) (leaf 131403384938543)) (.fork (leaf 131404458745999) (leaf 131404458745903))) (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064685864255900868649226977326) (leaf 4407727))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 132503030849709))) (.fork (.fork (leaf 97318390276241) (leaf 106114751766673)) (.fork (leaf 132504104607917) (leaf 132503030833297)))) (.fork (.fork (.fork (leaf 102816619602099) (leaf 101717107974323)) (.fork (leaf 134702322573461) (leaf 1079557465668652625654730358836))) (.fork (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 122] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 136905640845493)) (.fork (leaf 4473269) (leaf 135801968418983))) (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174)) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)))) (.fork (.fork (.fork (leaf 1084492905179650891422031331382) (leaf 4407735)) (.fork (leaf 106115288719541) (leaf 136901614297269))) (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 136901614297241) (leaf 106115288703129))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 123] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136902151184565) (.fork (leaf 136901614280857) (leaf 136902151184537))) (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 106115557138605) (leaf 139101174472877)))) (.fork (.fork (.fork (leaf 139100905971885) (leaf 139100905906333)) (.fork (leaf 106115691405487) (leaf 106115691372719))) (.fork (.fork (leaf 106115691307167) (leaf 1104319288916514748262167855166)) (.fork (leaf 4407743) (leaf 106115691323553))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 88, 80] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 4424129)) (.fork (leaf 4456897) (leaf 4489665))) (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4571585) (leaf 4596271)))) (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (leaf 124808731320451))) (.fork (.fork (leaf 1119166712108022117865006071876) (leaf 4473285)) (.fork (leaf 1124119076506712518494186946630) (leaf 4407751))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 4407755) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (leaf 4424141)))) (.fork (.fork (.fork (leaf 4440525) (leaf 4489677)) (.fork (leaf 4506061) (leaf 4587981))) (.fork (.fork (leaf 131405532717199) (leaf 132507191877839)) (.fork (leaf 132505178595533) (leaf 114912858316945))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132505178595473) (leaf 132505178579145)) (.fork (leaf 132505178579089) (leaf 132505178546321))) (.fork (.fork (leaf 1148876064014398190837610709072) (leaf 4424145)) (.fork (leaf 1153833264669796396540917596242) (leaf 4473299)))) (.fork (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163737993836125587323841855574)) (.fork (leaf 1163737994057491022557568614486) (leaf 136905775325399))) (.fork (.fork (leaf 4407767) (leaf 136903762043033)) (.fork (leaf 136903761928345) (leaf 121510733373595))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 72, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 0 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138003542139035) (.fork (leaf 139103053766861) (leaf 139103053652125))) (.fork (.fork (leaf 1178595087991454503742496538716) (leaf 4440541)) (.fork (leaf 1183547452611514839355532492894) (leaf 4587999)))) (.fork (.fork (.fork (leaf 4563499) (leaf 129207986053219)) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))) (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (leaf 4555235))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4588003) (leaf 1198399711211152762293703704676)) (.fork (leaf 4588005) (leaf 131407277777123))) (.fork (.fork (leaf 128108608643271) (leaf 135805726941411)) (.fork (leaf 131407143526567) (leaf 136905372803303)))) (.fork (.fork (.fork (leaf 136905372803301) (leaf 136905372803273)) (.fork (leaf 1208302022488926717672722595944) (leaf 141303956250857))) (.fork (.fork (leaf 4473321) (leaf 138004750229731)) (.fork (leaf 131407411962059) (leaf 132507057873069))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 132507057627309))) (.fork (.fork (leaf 139104127393965) (leaf 132507192090831)) (.fork (leaf 132507192090799) (leaf 132507192058063)))) (.fork (.fork (.fork (leaf 132507192058031) (leaf 132507191861423)) (.fork (leaf 1223161534422098876556561989742) (leaf 1223161534459014884902751813742))) (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 132507192074449) (leaf 1228113899115946189564484649072))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352))) (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)) (.fork (leaf 4456945) (leaf 4489713)))) (.fork (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4555249) (leaf 4588017))) (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599603) (leaf 139104933028083))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905641320629) (.fork (leaf 139104933028069) (leaf 139104933028021))) (.fork (.fork (leaf 136905641205941) (leaf 141304224751861)) (.fork (leaf 136905775538391) (leaf 136905775538359)))) (.fork (.fork (.fork (leaf 136905775440087) (leaf 136905775440055)) (.fork (leaf 136905775308983) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 4407799) (leaf 136905641238745)) (.fork (leaf 136905641107641) (leaf 1247920940039696207939779362936))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 108, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408))) (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4497955) (leaf 4588025)))) (.fork (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 139105067229307) (leaf 139105067163867))) (.fork (.fork (leaf 139105067163771) (leaf 139105067032699)) (.fork (leaf 139105066770555) (leaf 1257824460501553204927940493436))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4440573) (.fork (leaf 4465183) (leaf 4522493))) (.fork (.fork (leaf 4432411) (leaf 141304224751857)) (.fork (leaf 141304224751809) (leaf 141304224686273)))) (.fork (.fork (.fork (leaf 141303956250817) (leaf 1089541)) (.fork (leaf 1105927) (leaf 1122313))) (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (leaf 1237015))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 1351717)) (.fork (leaf 1368103) (leaf 1384489))) (.fork (.fork (leaf 1450033) (leaf 1515577)) (.fork (leaf 1548349) (leaf 1564735)))) (.fork (.fork (.fork (leaf 1581121) (leaf 1613893)) (.fork (leaf 1630279) (leaf 1646665))) (.fork (.fork (leaf 1663051) (leaf 1695823)) (.fork (leaf 1712209) (leaf 1728595))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 19 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1777753) (.fork (leaf 1794139) (leaf 1810525))) (.fork (.fork (leaf 1826911) (leaf 1876069)) (.fork (leaf 1908841) (leaf 1941613)))) (.fork (.fork (.fork (leaf 1957999) (leaf 1974385)) (.fork (leaf 2007157) (leaf 2023543))) (.fork (.fork (leaf 2072701) (leaf 2105473)) (.fork (leaf 137998441078801) (leaf 99516070404121))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 43 (by decide)),⟨(Wedge.Fifth.gone h fit 44 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 11 25 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 137998977949721) (leaf 138000991215671)) (.fork (leaf 9663807499) (leaf 9664815120))) (.fork (.fork (leaf 1204235) (leaf 11677319179)) (.fork (leaf 12214255627) (leaf 13691347020)))) (.fork (.fork (.fork (leaf 14227767307) (leaf 16107044875)) (.fork (leaf 16912449547) (leaf 9866182672))) (.fork (.fork (leaf 9663963152) (leaf 10939924496)) (.fork (leaf 95667175669776) (leaf 98965710602256))))) :=
  ⟨⟨⟨⟨(uniqueC h sub rfl (by decide) 11 60 (by decide)),(uniqueC h sub rfl (by decide) 26 60 (by decide))⟩,⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 8 1 (by decide)),(jointC h 4 0 22 0 (by decide))⟩,⟨(jointC h 4 0 26 0 (by decide)),(jointC h 4 1 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 4 0 41 0 (by decide)),(jointC h 4 0 55 0 (by decide))⟩,⟨(jointC h 4 0 61 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩⟩,⟨⟨(jointC h 7 0 16 0 (by decide)),(jointC h 7 0 16 1 (by decide))⟩,⟨(jointC h 7 0 22 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 100065222246416) (.fork (leaf 105562780467216) (leaf 9664225296))) (.fork (.fork (leaf 13087408144) (leaf 112159850332176)) (.fork (leaf 116557896908816) (leaf 117657408552976)))) (.fork (.fork (.fork (leaf 131951059927056) (leaf 138548129792016)) (.fork (leaf 1204259) (leaf 1335443))) (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 12215017526) (leaf 12886106176))))) :=
  ⟨⟨⟨(jointC h 7 0 26 0 (by decide)),⟨(jointC h 7 0 31 0 (by decide)),(jointC h 7 0 32 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 32 1 (by decide)),(jointC h 7 0 37 0 (by decide))⟩,⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 7 0 55 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩,⟨(jointC h 8 1 16 0 (by decide)),(jointC h 8 1 16 1 (by decide))⟩⟩,⟨⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩,⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 1 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13691412556) (leaf 14228283476))) (.fork (.fork (leaf 14362501206) (leaf 16107331696)) (.fork (leaf 16912638076) (leaf 11677319203)))) (.fork (.fork (.fork (leaf 12080021539) (leaf 12214255651)) (.fork (leaf 12885426211) (leaf 13691543628))) (.fork (.fork (leaf 14227767331) (leaf 16107044899)) (.fork (leaf 16912449571) (leaf 98967723868206))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 32 0 (by decide)),(jointC h 8 1 32 1 (by decide))⟩,⟨(jointC h 8 1 37 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 42 0 (by decide)),(jointC h 8 1 55 0 (by decide))⟩,⟨(jointC h 8 1 61 0 (by decide)),(jointC h 16 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 0 26 0 (by decide))⟩,⟨(jointC h 16 0 31 0 (by decide)),(jointC h 16 1 37 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 41 0 (by decide)),(jointC h 16 0 55 0 (by decide))⟩,⟨(jointC h 16 0 61 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 100067235512366) (.fork (leaf 105564793733166) (leaf 11677491246))) (.fork (.fork (leaf 112161863598126) (leaf 116559910174766)) (.fork (leaf 117659421818926) (leaf 131953073193006)))) (.fork (.fork (.fork (leaf 138550143057966) (leaf 105565196386356)) (.fork (leaf 112162266251316) (leaf 116560312827956))) (.fork (.fork (leaf 138550545711156) (leaf 105565330604086)) (.fork (leaf 112162400469046) (leaf 116560447045686))))) :=
  ⟨⟨⟨(jointC h 22 0 26 0 (by decide)),⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 37 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩,⟨(jointC h 22 0 42 0 (by decide)),(jointC h 22 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 22 0 61 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩,⟨(jointC h 25 0 37 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 61 0 (by decide)),(jointC h 26 0 31 0 (by decide))⟩,⟨(jointC h 26 0 37 0 (by decide)),(jointC h 26 0 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131953610063926) (leaf 138550679928886)) (.fork (leaf 12885450816) (leaf 112163071557696))) (.fork (.fork (leaf 116561118134336) (leaf 117660629778496)) (.fork (leaf 131954281152576) (leaf 138551351017536)))) (.fork (.fork (.fork (leaf 13691805772) (leaf 14227767363)) (.fork (leaf 16107044931) (leaf 16912449603))) (.fork (.fork (leaf 116561923440716) (leaf 117661435084876)) (.fork (leaf 131955086458956) (leaf 138552156323916))))) :=
  ⟨⟨⟨⟨(jointC h 26 0 55 0 (by decide)),(jointC h 26 0 61 0 (by decide))⟩,⟨(jointC h 31 0 32 0 (by decide)),(jointC h 31 0 37 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 42 0 (by decide))⟩,⟨(jointC h 31 0 55 0 (by decide)),(jointC h 31 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 32 1 37 0 (by decide)),(jointC h 32 0 41 0 (by decide))⟩,⟨(jointC h 32 0 55 0 (by decide)),(jointC h 32 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 37 0 41 0 (by decide)),(jointC h 37 0 42 0 (by decide))⟩,⟨(jointC h 37 0 55 0 (by decide)),(jointC h 37 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117661971955796) (.fork (leaf 131955623329876) (leaf 138552693194836))) (.fork (.fork (leaf 138552827412566) (leaf 138554572243056)) (.fork (leaf 2236427) (leaf 2236555)))) (.fork (.fork (.fork (leaf 2301963) (leaf 2433035)) (.fork (leaf 2629643) (leaf 2629771))) (.fork (.fork (leaf 2695179) (leaf 2891787)) (.fork (leaf 3022859) (leaf 3285003))))) :=
  ⟨⟨⟨(jointC h 41 0 42 0 (by decide)),⟨(jointC h 41 0 55 0 (by decide)),(jointC h 41 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 42 0 61 0 (by decide)),(jointC h 55 0 61 0 (by decide))⟩,⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 1 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 11 0 (by decide)),(endpointC h 4 0 19 0 (by decide))⟩,⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 35 0 (by decide)),(endpointC h 4 0 47 0 (by decide))⟩,⟨(endpointC h 4 0 55 0 (by decide)),(endpointC h 4 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3285131) (leaf 3678219)) (.fork (leaf 3678347) (leaf 3776523))) (.fork (.fork (leaf 3776651) (leaf 4071563)) (.fork (leaf 4137099) (leaf 18858770448)))) (.fork (.fork (.fork (leaf 19932512272) (leaf 20737818640)) (.fork (leaf 21543125008) (leaf 22079995920))) (.fork (.fork (leaf 22482649104) (leaf 23019520016)) (.fork (leaf 23690608656) (leaf 24764350480))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 0 31 1 (by decide))⟩,⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 37 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩,⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 7 0 11 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 19 0 (by decide)),(endpointC h 7 0 25 0 (by decide))⟩,⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 38 0 (by decide)),(endpointC h 7 0 42 0 (by decide))⟩,⟨(endpointC h 7 0 47 0 (by decide)),(endpointC h 7 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30133059600) (.fork (leaf 30938365968) (leaf 31609454608))) (.fork (.fork (leaf 33354285072) (leaf 33891155984)) (.fork (leaf 34159591440) (leaf 2236563)))) (.fork (.fork (.fork (leaf 2302099) (leaf 2433171)) (.fork (leaf 2482323) (leaf 2531475))) (.fork (.fork (leaf 2629779) (leaf 2695315)) (.fork (leaf 2810003) (leaf 2891923))))) :=
  ⟨⟨⟨(endpointC h 7 0 31 1 (by decide)),⟨(endpointC h 7 0 37 1 (by decide)),(endpointC h 7 0 42 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 55 1 (by decide)),(endpointC h 7 0 59 1 (by decide))⟩,⟨(endpointC h 7 0 61 1 (by decide)),(endpointC h 8 1 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 11 0 (by decide)),(endpointC h 8 1 19 0 (by decide))⟩,⟨(endpointC h 8 1 22 0 (by decide)),(endpointC h 8 1 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 31 0 (by decide)),(endpointC h 8 1 35 0 (by decide))⟩,⟨(endpointC h 8 1 42 0 (by decide)),(endpointC h 8 1 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3022995) (leaf 3121299)) (.fork (leaf 3137683) (leaf 3350675))) (.fork (.fork (leaf 3514515) (leaf 3580051)) (.fork (leaf 3596435) (leaf 3678355)))) (.fork (.fork (.fork (leaf 4071571) (leaf 4137107)) (.fork (leaf 4169875) (leaf 2236451))) (.fork (.fork (leaf 2301987) (leaf 2433059)) (.fork (leaf 2629667) (leaf 2629795))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 55 0 (by decide)),(endpointC h 8 1 61 0 (by decide))⟩,⟨(endpointC h 8 1 62 0 (by decide)),(endpointC h 8 1 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 21 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩,⟨(endpointC h 8 1 26 1 (by decide)),(endpointC h 8 1 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 8 1 59 1 (by decide))⟩,⟨(endpointC h 8 1 61 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 11 0 (by decide)),(endpointC h 16 0 19 0 (by decide))⟩,⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2695203) (.fork (leaf 2891811) (leaf 3022883))) (.fork (.fork (leaf 3285027) (leaf 3285155)) (.fork (leaf 3678243) (leaf 3678371)))) (.fork (.fork (.fork (leaf 3776547) (leaf 3776675)) (.fork (leaf 4071587) (leaf 4169763))) (.fork (.fork (leaf 18322145326) (leaf 19932758062)) (.fork (leaf 21543370798) (leaf 22080241710))))) :=
  ⟨⟨⟨(endpointC h 16 0 35 0 (by decide)),⟨(endpointC h 16 0 47 0 (by decide)),(endpointC h 16 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩,⟨(endpointC h 16 0 31 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 37 1 (by decide)),(endpointC h 16 1 37 1 (by decide))⟩,⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 16 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 7 0 (by decide)),(endpointC h 22 0 19 0 (by decide))⟩,⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23690854446) (leaf 24764596270)) (.fork (leaf 26912079918) (leaf 30133305390))) (.fork (.fork (leaf 30938611758) (leaf 33354530862)) (.fork (leaf 33891401774) (leaf 34159837230)))) (.fork (.fork (.fork (leaf 18322194484) (leaf 19932807220)) (.fork (leaf 21543419956) (leaf 22080290868))) (.fork (.fork (leaf 23690903604) (leaf 26912129076)) (.fork (leaf 30133354548) (leaf 30938660916))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 47 0 (by decide)),(endpointC h 22 0 55 0 (by decide))⟩,⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 37 1 (by decide)),(endpointC h 22 0 55 1 (by decide))⟩,⟨(endpointC h 22 0 59 1 (by decide)),(endpointC h 22 0 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 7 0 (by decide)),(endpointC h 25 0 19 0 (by decide))⟩,⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 47 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩,⟨(endpointC h 25 0 31 1 (by decide)),(endpointC h 25 0 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33354580020) (.fork (leaf 18322210870) (leaf 19932823606))) (.fork (.fork (leaf 21543436342) (leaf 22080307254)) (.fork (leaf 24764661814) (leaf 26912145462)))) (.fork (.fork (.fork (leaf 30133370934) (leaf 30938677302)) (.fork (leaf 33354596406) (leaf 18322292800))) (.fork (.fork (leaf 19932905536) (leaf 21543518272)) (.fork (leaf 22080389184) (leaf 22483042368))))) :=
  ⟨⟨⟨(endpointC h 25 0 55 1 (by decide)),⟨(endpointC h 26 0 7 0 (by decide)),(endpointC h 26 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 31 0 (by decide)),(endpointC h 26 0 35 0 (by decide))⟩,⟨(endpointC h 26 0 55 0 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 31 1 (by decide)),(endpointC h 26 0 37 1 (by decide))⟩,⟨(endpointC h 26 0 55 1 (by decide)),(endpointC h 31 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 19 0 (by decide)),(endpointC h 31 0 31 0 (by decide))⟩,⟨(endpointC h 31 0 35 0 (by decide)),(endpointC h 31 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22885695552) (leaf 23691001920)) (.fork (leaf 24764743744) (leaf 26912227392))) (.fork (.fork (leaf 30133452864) (leaf 30938759232)) (.fork (leaf 31609847872) (leaf 33354678336)))) (.fork (.fork (.fork (leaf 33891549248) (leaf 34159984704)) (.fork (leaf 2236483) (leaf 2302019))) (.fork (.fork (leaf 2433091) (leaf 2629699)) (.fork (leaf 2629827) (leaf 2695235))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 41 0 (by decide)),(endpointC h 31 0 47 0 (by decide))⟩,⟨(endpointC h 31 0 55 0 (by decide)),(endpointC h 31 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 31 1 (by decide)),(endpointC h 31 0 37 1 (by decide))⟩,⟨(endpointC h 31 0 42 1 (by decide)),(endpointC h 31 0 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 59 1 (by decide)),(endpointC h 31 0 61 1 (by decide))⟩,⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩,⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2744387) (.fork (leaf 2891843) (leaf 3022915))) (.fork (.fork (leaf 3285187) (leaf 3678275)) (.fork (leaf 3678403) (leaf 3776579)))) (.fork (.fork (.fork (leaf 3776707) (leaf 4071491)) (.fork (leaf 4071619) (leaf 18322391116))) (.fork (.fork (leaf 19933003852) (leaf 21543616588)) (.fork (leaf 22483140684) (leaf 23691100236))))) :=
  ⟨⟨⟨(endpointC h 32 0 38 0 (by decide)),⟨(endpointC h 32 0 47 0 (by decide)),(endpointC h 32 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 0 31 1 (by decide))⟩,⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 0 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩,⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 37 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 19 0 (by decide)),(endpointC h 37 0 31 0 (by decide))⟩,⟨(endpointC h 37 0 38 0 (by decide)),(endpointC h 37 0 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24764842060) (leaf 29462462540)) (.fork (leaf 30133551180) (leaf 33354776652))) (.fork (.fork (leaf 33891647564) (leaf 34160083020)) (.fork (leaf 18322456660) (leaf 19933069396)))) (.fork (.fork (.fork (leaf 21543682132) (leaf 22080553044)) (.fork (leaf 23691165780) (leaf 24764907604))) (.fork (.fork (leaf 26912391252) (leaf 30133616724)) (.fork (leaf 30938923092) (leaf 33354842196))))) :=
  ⟨⟨⟨⟨(endpointC h 37 0 55 0 (by decide)),(endpointC h 37 0 26 1 (by decide))⟩,⟨(endpointC h 37 0 31 1 (by decide)),(endpointC h 37 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 59 1 (by decide)),(endpointC h 37 0 61 1 (by decide))⟩,⟨(endpointC h 41 0 7 0 (by decide)),(endpointC h 41 0 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 35 0 (by decide))⟩,⟨(endpointC h 41 0 47 0 (by decide)),(endpointC h 41 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 31 1 (by decide))⟩,⟨(endpointC h 41 0 37 1 (by decide)),(endpointC h 41 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33891713108) (.fork (leaf 34160148564) (leaf 18322473046))) (.fork (.fork (leaf 19933085782) (leaf 21543698518)) (.fork (leaf 22080569430) (leaf 26912407638)))) (.fork (.fork (.fork (leaf 30133633110) (leaf 30938939478)) (.fork (leaf 18322686064) (leaf 19933298800))) (.fork (.fork (leaf 21543911536) (leaf 22080782448)) (.fork (leaf 23691395184) (leaf 26912620656))))) :=
  ⟨⟨⟨(endpointC h 41 0 59 1 (by decide)),⟨(endpointC h 41 0 61 1 (by decide)),(endpointC h 42 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 19 0 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩,⟨(endpointC h 42 0 35 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 42 0 31 1 (by decide)),(endpointC h 42 0 37 1 (by decide))⟩,⟨(endpointC h 55 0 7 0 (by decide)),(endpointC h 55 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 31 0 (by decide)),(endpointC h 55 0 35 0 (by decide))⟩,⟨(endpointC h 55 0 47 0 (by decide)),(endpointC h 55 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30133846128) (leaf 30939152496)) (.fork (leaf 33355071600) (leaf 34160377968))) (.fork (.fork (leaf 18322784380) (leaf 19933397116)) (.fork (leaf 21544009852) (leaf 22080880764)))) (.fork (.fork (.fork (leaf 22483533948) (leaf 23691493500)) (.fork (leaf 24765235324) (leaf 28925984892))) (.fork (.fork (leaf 30133944444) (leaf 30939250812)) (.fork (leaf 33355169916) (leaf 33892040828))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 31 1 (by decide)),(endpointC h 55 0 37 1 (by decide))⟩,⟨(endpointC h 55 0 55 1 (by decide)),(endpointC h 55 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 7 0 (by decide)),(endpointC h 61 0 19 0 (by decide))⟩,⟨(endpointC h 61 0 31 0 (by decide)),(endpointC h 61 0 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 38 0 (by decide)),(endpointC h 61 0 47 0 (by decide))⟩,⟨(endpointC h 61 0 55 0 (by decide)),(endpointC h 61 0 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 31 1 (by decide)),(endpointC h 61 0 37 1 (by decide))⟩,⟨(endpointC h 61 0 55 1 (by decide)),(endpointC h 61 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (leaf 4309251)))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 37933755179011) (leaf 643768717489364360317315907589)) (.fork (leaf 4243717) (leaf 4342021))))) (.fork (.fork (.fork (leaf 4374789) (.fork (leaf 21441483431939) (leaf 39033669476355))) (.fork (.fork (leaf 21442020302851) (leaf 39035280089091)) (.fork (leaf 648721082183211673325238550535) (leaf 4374791)))) (.fork (.fork (.fork (leaf 13745036271623) (leaf 22541129293831)) (.fork (leaf 40133315338247) (leaf 22541666164743))) (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 13745036271621) (leaf 22541129293829)))))) (.fork (.fork (.fork (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40133852209157))) (.fork (.fork (leaf 40134925950981) (leaf 22541666230281)) (.fork (leaf 40133852274697) (leaf 40134926016521)))) (.fork (.fork (.fork (leaf 40134926082057) (leaf 57729259741193)) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 24740957921293) (leaf 17043571204103))))) (.fork (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 43432789811215) (leaf 43433863553039))) (.fork (.fork (leaf 43433863536647) (leaf 43433863667727)) (.fork (leaf 44535522664463) (leaf 9346855575561)))) (.fork (.fork (.fork (leaf 18143082831885) (leaf 44531361898509)) (.fork (leaf 79715733987341) (leaf 673482905652448238364382035976))) (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128))))))) (.fork (.fork (.fork (.fork (.fork (leaf 673482904471784551806394269704) (.fork (leaf 673463561658670717739598970888) (leaf 4227345))) (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (leaf 4342033)))) (.fork (.fork (.fork (leaf 4374801) (leaf 46732801155093)) (.fork (leaf 46731190509573) (leaf 46732801122309))) (.fork (.fork (leaf 683387635040142859982180859908) (leaf 683387633859443150674689409028)) (.fork (leaf 64327134912533) (leaf 4243733))))) (.fork (.fork (.fork (.fork (leaf 4325653) (leaf 47832446984199)) (.fork (leaf 688339998553290462583100424198) (leaf 4325655))) (.fork (.fork (leaf 693273020434023940974270644232) (leaf 4227353)) (.fork (leaf 4325657) (leaf 85218258296859)))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4292891) (leaf 4325659))) (.fork (.fork (leaf 4374811) (leaf 52231030431771)) (.fork (leaf 53328528793625) (leaf 53328528793617)))))) (.fork (.fork (.fork (.fork (leaf 53330676293663) (.fork (leaf 18143888220177) (leaf 53328528777241))) (.fork (.fork (leaf 53328528777233) (leaf 53330676293661)) (.fork (leaf 35736342700049) (leaf 53328528744465)))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 70925010083873) (leaf 54428308889603))) (.fork (.fork (leaf 54428443107331) (leaf 29140078370853)) (.fork (leaf 24741763391493) (leaf 55528357437477))))) (.fork (.fork (.fork (.fork (leaf 29140078338053) (leaf 30239724216359)) (.fork (leaf 25841275035655) (leaf 56628003282983))) (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 30239724199943) (leaf 727958917284696619459446849542)))) (.fork (.fork (.fork (leaf 31339772715047) (leaf 4210983)) (.fork (leaf 4260135) (leaf 4358439))) (.fork (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)) (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 732911281978543932467369525284) (.fork (leaf 732911280207620468745741565960) (leaf 4227369))) (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (leaf 4374825)))) (.fork (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95111849812011) (leaf 95110776053773))) (.fork (.fork (leaf 95115071037483) (leaf 95111044505637)) (.fork (leaf 95111849844781) (leaf 95111044505613))))) (.fork (.fork (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95110776004621) (leaf 95115071037477))) (.fork (.fork (leaf 95111849811981) (leaf 95115071168557)) (.fork (leaf 95115071037453) (leaf 34637770711055)))) (.fork (.fork (.fork (leaf 61026049777679) (leaf 96210421866511)) (.fork (leaf 96214716899367) (leaf 747768376060085867642511212558))) (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)))))) (.fork (.fork (.fork (.fork (leaf 747768374289135386171611070478) (.fork (leaf 4210991) (leaf 4309295))) (.fork (.fork (leaf 4358447) (leaf 4374831)) (.fork (leaf 26941189365801) (leaf 35737416622125)))) (.fork (.fork (.fork (leaf 26941189365777) (leaf 62125695688749)) (.fork (leaf 35737416605737) (leaf 26941055115281))) (.fork (.fork (leaf 62125695672361) (leaf 35737416605713)) (.fork (leaf 62126769446957) (leaf 62125695672337))))) (.fork (.fork (.fork (.fork (leaf 63225610018867) (leaf 31339772813363)) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772))) (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 4358453) (leaf 30239992635415)))) (.fork (.fork (.fork (leaf 34638307581975) (leaf 100609542250535)) (.fork (leaf 35738356228151) (leaf 35737953558581))) (.fork (.fork (leaf 31339772813353) (leaf 35737953558569)) (.fork (leaf 31339772715033) (leaf 35737953542185))))))) (.fork (.fork (.fork (.fork (.fork (leaf 31339638497305) (.fork (leaf 35737953443865) (leaf 772530199529286403885239795736))) (.fork (.fork (leaf 4227385) (leaf 4276537)) (.fork (leaf 4374841) (leaf 35738222026797)))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (leaf 68723570810925))) (.fork (.fork (leaf 35738356244535) (leaf 69823350956091)) (.fork (leaf 35738356211759) (leaf 35738356211743))))) (.fork (.fork (.fork (.fork (leaf 69823350956087) (leaf 69823350956079)) (.fork (leaf 69823216672815) (leaf 70927023349823))) (.fork (.fork (leaf 35738356228129) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)))) (.fork (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (leaf 4227393))) (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (leaf 4358465)))))) (.fork (.fork (.fork (.fork (leaf 4374849) (.fork (leaf 4399639) (leaf 54430456635395))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 55531042054213) (leaf 46734143692805)))) (.fork (.fork (.fork (leaf 802244386511814693860875452420) (leaf 48933972287557)) (.fork (leaf 4243781) (leaf 4342085))) (.fork (.fork (leaf 4391237) (leaf 47834058006599)) (.fork (leaf 56630151028807) (leaf 43435608825863))))) (.fork (.fork (.fork (.fork (leaf 47833655336967) (leaf 44535523123271)) (.fork (leaf 57729259987013) (leaf 812149115899509319876720754696))) (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)) (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)))) (.fork (.fork (.fork (leaf 812149115899509319876720771140) (leaf 4227401)) (.fork (leaf 4260169) (leaf 4276553))) (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4391241) (leaf 817101480593356629586108497930))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211019) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590))) (.fork (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438)) (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414)))) (.fork (.fork (.fork (leaf 53332689952847) (leaf 69826438225999)) (.fork (leaf 4211023) (leaf 4260175))) (.fork (.fork (leaf 4391247) (leaf 53331750412361)) (.fork (leaf 62127843434569) (leaf 44535523123217))))) (.fork (.fork (.fork (.fork (leaf 62128917192783) (leaf 53331750412305)) (.fork (leaf 62127843434513) (leaf 62128917192777))) (.fork (.fork (leaf 53331750363153) (leaf 62127843385361)) (.fork (leaf 62128917192721) (leaf 51132995625029)))) (.fork (.fork (.fork (leaf 51132995510293) (leaf 841863304062557166928214392852)) (.fork (leaf 841863304062557166928214507588) (leaf 53332555800661))) (.fork (.fork (leaf 4243797) (leaf 846815667870933741150711365654)) (.fork (leaf 846815668756404478836625522758) (leaf 4211031)))))) (.fork (.fork (.fork (.fork (leaf 53332287348821) (.fork (leaf 53332287348809) (leaf 53332287332425))) (.fork (.fork (leaf 48933972287513) (leaf 53332287234073)) (.fork (leaf 52233044189211) (leaf 52232909840411)))) (.fork (.fork (.fork (leaf 50033349713947) (leaf 67626072629275)) (.fork (leaf 53332555817045) (leaf 68725987057755))) (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 70926889394269) (leaf 53332690034767))))) (.fork (.fork (.fork (.fork (leaf 69825498701915) (leaf 53332690001999)) (.fork (leaf 69825498701911) (leaf 69825498701903))) (.fork (.fork (leaf 53332689936415) (leaf 69825498701855)) (.fork (leaf 69825364418639) (leaf 70927023611999)))) (.fork (.fork (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)) (.fork (leaf 4227425) (leaf 4260193))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113))) (.fork (.fork (leaf 4366867) (leaf 4391265)) (.fork (leaf 876496006111077417330701516834) (leaf 4211043)))) (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4358499) (leaf 4391267))) (.fork (.fork (leaf 59930430972003) (leaf 57731273482279)) (.fork (leaf 61029808365607) (leaf 56631493189671))))) (.fork (.fork (.fork (.fork (leaf 62129454243913) (leaf 62129454243881)) (.fork (leaf 57731273269289) (leaf 62129454227529))) (.fork (.fork (leaf 62129454227497) (leaf 57731139051561)) (.fork (leaf 62129453998121) (leaf 59930565173323)))) (.fork (.fork (.fork (leaf 61030076801099) (leaf 67627146567755)) (.fork (leaf 62129722712109) (leaf 68726792478765))) (.fork (.fork (leaf 62129722662957) (leaf 68727060930605)) (.fork (leaf 68726792429613) (leaf 901291679798411096616602468428)))))) (.fork (.fork (.fork (.fork (leaf 4358509) (.fork (leaf 69826572574827) (leaf 69826572574823))) (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (leaf 69826438291503)))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 70927023743087)) (.fork (leaf 70926084186193) (leaf 911196409186092209084383756336))) (.fork (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016208))))) (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 4292977)) (.fork (leaf 4309361) (leaf 4334095))) (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 67627952005219) (leaf 68727329169461)))) (.fork (.fork (.fork (leaf 69826975031351) (leaf 926053502751125314043747418166)) (.fork (leaf 4211063) (leaf 4301323))) (.fork (.fork (leaf 69827377979507) (leaf 69827377979499)) (.fork (leaf 69827377979451) (leaf 137997233135739)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727732068443) (.fork (leaf 69827243696219) (leaf 69827243696187))) (.fork (.fork (leaf 137997233119347) (leaf 69827243630683)) (.fork (leaf 69827243630651) (leaf 137997233119339)))) (.fork (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 940910596906454227163330347068) (leaf 4268551))) (.fork (.fork (leaf 70927023792239) (leaf 69827243663423)) (.fork (leaf 69826438225983) (leaf 945862961526514563876414799934))))) (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 4235779)) (.fork (leaf 70927023841377) (leaf 70927023841345))) (.fork (.fork (leaf 70927023743073) (leaf 70927023743041)) (.fork (leaf 70927023611969) (leaf 70926889525345)))) (.fork (.fork (.fork (leaf 70926889394241) (leaf 70926084087873)) (.fork (leaf 80823031193603) (leaf 80823165411331))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (leaf 4473219)))))) (.fork (.fork (.fork (.fork (leaf 4497955) (.fork (leaf 4538755) (leaf 108311895646339))) (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4473221)) (.fork (leaf 4538757) (leaf 91818818592899)))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870)) (.fork (leaf 4407687) (leaf 84122371432583))) (.fork (.fork (leaf 84122371432581) (leaf 92919001391241)) (.fork (leaf 970605443289473469417939566600) (leaf 88520954880137))))) (.fork (.fork (.fork (.fork (leaf 4424073) (leaf 111610833232003)) (.fork (leaf 95117487743109) (leaf 112711552868493))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 114909770817673) (leaf 114909770817553)))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 4424081)) (.fork (leaf 4456849) (leaf 4489617))) (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (leaf 85222151577731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 99516071190661))) (.fork (.fork (leaf 100615582834823) (leaf 118209782161559)) (.fork (leaf 119307817394327) (leaf 119307817394325)))) (.fork (.fork (.fork (leaf 119307817394201) (leaf 1010224360840220446634527490072)) (.fork (leaf 106115288539289) (leaf 136903761797273))) (.fork (.fork (leaf 4473241) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (leaf 4440475))))) (.fork (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (leaf 4571547))) (.fork (.fork (leaf 121506840682651) (leaf 88521357615247)) (.fork (leaf 105014166282395) (leaf 88521357598865)))) (.fork (.fork (.fork (leaf 106113677910169) (leaf 106113677910161)) (.fork (leaf 88521223381137) (leaf 106113677893785))) (.fork (.fork (leaf 106113677893777) (leaf 106113677861009)) (.fork (leaf 1030033819615609698666218127392) (leaf 4538785)))))) (.fork (.fork (.fork (.fork (leaf 124805778268291) (.fork (leaf 99517413499013) (leaf 125906229502117))) (.fork (.fork (leaf 125905692565637) (leaf 1039938548413022026771641434148)) (.fork (leaf 4424101) (leaf 100617059360903)))) (.fork (.fork (.fork (leaf 127005875298439) (leaf 1044890912811712427400822308902)) (.fork (leaf 4407719) (leaf 97318390292525))) (.fork (.fork (leaf 95119232770093) (leaf 103915460059181)) (.fork (leaf 97318390243373) (leaf 103915728511021))))) (.fork (.fork (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 130303739076653) (leaf 130304812884013))) (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4506029)) (.fork (leaf 131404458746027) (leaf 131403384971311)))) (.fork (.fork (.fork (leaf 131403384938639) (leaf 131403384938543)) (.fork (leaf 131404458745999) (leaf 131404458745903))) (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064685864255900868649226977326) (leaf 4407727)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 132503030849709))) (.fork (.fork (leaf 97318390276241) (leaf 106114751766673)) (.fork (leaf 132504104607917) (leaf 132503030833297)))) (.fork (.fork (.fork (leaf 102816619602099) (leaf 101717107974323)) (.fork (leaf 134702322573461) (leaf 1079557465668652625654730358836))) (.fork (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004))))) (.fork (.fork (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 136905640845493)) (.fork (leaf 4473269) (leaf 135801968418983))) (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174)) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)))) (.fork (.fork (.fork (leaf 1084492905179650891422031331382) (leaf 4407735)) (.fork (leaf 106115288719541) (leaf 136901614297269))) (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 136901614297241) (leaf 106115288703129)))))) (.fork (.fork (.fork (.fork (leaf 136902151184565) (.fork (leaf 136901614280857) (leaf 136902151184537))) (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 106115557138605) (leaf 139101174472877)))) (.fork (.fork (.fork (leaf 139100905971885) (leaf 139100905906333)) (.fork (leaf 106115691405487) (leaf 106115691372719))) (.fork (.fork (leaf 106115691307167) (leaf 1104319288916514748262167855166)) (.fork (leaf 4407743) (leaf 106115691323553))))) (.fork (.fork (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 4424129)) (.fork (leaf 4456897) (leaf 4489665))) (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4571585) (leaf 4596271)))) (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (leaf 124808731320451))) (.fork (.fork (leaf 1119166712108022117865006071876) (leaf 4473285)) (.fork (leaf 1124119076506712518494186946630) (leaf 4407751))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 4407755) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (leaf 4424141)))) (.fork (.fork (.fork (leaf 4440525) (leaf 4489677)) (.fork (leaf 4506061) (leaf 4587981))) (.fork (.fork (leaf 131405532717199) (leaf 132507191877839)) (.fork (leaf 132505178595533) (leaf 114912858316945))))) (.fork (.fork (.fork (.fork (leaf 132505178595473) (leaf 132505178579145)) (.fork (leaf 132505178579089) (leaf 132505178546321))) (.fork (.fork (leaf 1148876064014398190837610709072) (leaf 4424145)) (.fork (leaf 1153833264669796396540917596242) (leaf 4473299)))) (.fork (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163737993836125587323841855574)) (.fork (leaf 1163737994057491022557568614486) (leaf 136905775325399))) (.fork (.fork (leaf 4407767) (leaf 136903762043033)) (.fork (leaf 136903761928345) (leaf 121510733373595)))))) (.fork (.fork (.fork (.fork (leaf 138003542139035) (.fork (leaf 139103053766861) (leaf 139103053652125))) (.fork (.fork (leaf 1178595087991454503742496538716) (leaf 4440541)) (.fork (leaf 1183547452611514839355532492894) (leaf 4587999)))) (.fork (.fork (.fork (leaf 4563499) (leaf 129207986053219)) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))) (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (leaf 4555235))))) (.fork (.fork (.fork (.fork (leaf 4588003) (leaf 1198399711211152762293703704676)) (.fork (leaf 4588005) (leaf 131407277777123))) (.fork (.fork (leaf 128108608643271) (leaf 135805726941411)) (.fork (leaf 131407143526567) (leaf 136905372803303)))) (.fork (.fork (.fork (leaf 136905372803301) (leaf 136905372803273)) (.fork (leaf 1208302022488926717672722595944) (leaf 141303956250857))) (.fork (.fork (leaf 4473321) (leaf 138004750229731)) (.fork (leaf 131407411962059) (leaf 132507057873069)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 132507057627309))) (.fork (.fork (leaf 139104127393965) (leaf 132507192090831)) (.fork (leaf 132507192090799) (leaf 132507192058063)))) (.fork (.fork (.fork (leaf 132507192058031) (leaf 132507191861423)) (.fork (leaf 1223161534422098876556561989742) (leaf 1223161534459014884902751813742))) (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 132507192074449) (leaf 1228113899115946189564484649072))))) (.fork (.fork (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352))) (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)) (.fork (leaf 4456945) (leaf 4489713)))) (.fork (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4555249) (leaf 4588017))) (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599603) (leaf 139104933028083)))))) (.fork (.fork (.fork (.fork (leaf 136905641320629) (.fork (leaf 139104933028069) (leaf 139104933028021))) (.fork (.fork (leaf 136905641205941) (leaf 141304224751861)) (.fork (leaf 136905775538391) (leaf 136905775538359)))) (.fork (.fork (.fork (leaf 136905775440087) (leaf 136905775440055)) (.fork (leaf 136905775308983) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 4407799) (leaf 136905641238745)) (.fork (leaf 136905641107641) (leaf 1247920940039696207939779362936))))) (.fork (.fork (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408))) (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4497955) (leaf 4588025)))) (.fork (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 139105067229307) (leaf 139105067163867))) (.fork (.fork (leaf 139105067163771) (leaf 139105067032699)) (.fork (leaf 139105066770555) (leaf 1257824460501553204927940493436))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440573) (.fork (leaf 4465183) (leaf 4522493))) (.fork (.fork (leaf 4432411) (leaf 141304224751857)) (.fork (leaf 141304224751809) (leaf 141304224686273)))) (.fork (.fork (.fork (leaf 141303956250817) (leaf 1089541)) (.fork (leaf 1105927) (leaf 1122313))) (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (leaf 1237015))))) (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 1351717)) (.fork (leaf 1368103) (leaf 1384489))) (.fork (.fork (leaf 1450033) (leaf 1515577)) (.fork (leaf 1548349) (leaf 1564735)))) (.fork (.fork (.fork (leaf 1581121) (leaf 1613893)) (.fork (leaf 1630279) (leaf 1646665))) (.fork (.fork (leaf 1663051) (leaf 1695823)) (.fork (leaf 1712209) (leaf 1728595)))))) (.fork (.fork (.fork (.fork (leaf 1777753) (.fork (leaf 1794139) (leaf 1810525))) (.fork (.fork (leaf 1826911) (leaf 1876069)) (.fork (leaf 1908841) (leaf 1941613)))) (.fork (.fork (.fork (leaf 1957999) (leaf 1974385)) (.fork (leaf 2007157) (leaf 2023543))) (.fork (.fork (leaf 2072701) (leaf 2105473)) (.fork (leaf 137998441078801) (leaf 99516070404121))))) (.fork (.fork (.fork (.fork (leaf 137998977949721) (leaf 138000991215671)) (.fork (leaf 9663807499) (leaf 9664815120))) (.fork (.fork (leaf 1204235) (leaf 11677319179)) (.fork (leaf 12214255627) (leaf 13691347020)))) (.fork (.fork (.fork (leaf 14227767307) (leaf 16107044875)) (.fork (leaf 16912449547) (leaf 9866182672))) (.fork (.fork (leaf 9663963152) (leaf 10939924496)) (.fork (leaf 95667175669776) (leaf 98965710602256))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100065222246416) (.fork (leaf 105562780467216) (leaf 9664225296))) (.fork (.fork (leaf 13087408144) (leaf 112159850332176)) (.fork (leaf 116557896908816) (leaf 117657408552976)))) (.fork (.fork (.fork (leaf 131951059927056) (leaf 138548129792016)) (.fork (leaf 1204259) (leaf 1335443))) (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 12215017526) (leaf 12886106176))))) (.fork (.fork (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13691412556) (leaf 14228283476))) (.fork (.fork (leaf 14362501206) (leaf 16107331696)) (.fork (leaf 16912638076) (leaf 11677319203)))) (.fork (.fork (.fork (leaf 12080021539) (leaf 12214255651)) (.fork (leaf 12885426211) (leaf 13691543628))) (.fork (.fork (leaf 14227767331) (leaf 16107044899)) (.fork (leaf 16912449571) (leaf 98967723868206)))))) (.fork (.fork (.fork (.fork (leaf 100067235512366) (.fork (leaf 105564793733166) (leaf 11677491246))) (.fork (.fork (leaf 112161863598126) (leaf 116559910174766)) (.fork (leaf 117659421818926) (leaf 131953073193006)))) (.fork (.fork (.fork (leaf 138550143057966) (leaf 105565196386356)) (.fork (leaf 112162266251316) (leaf 116560312827956))) (.fork (.fork (leaf 138550545711156) (leaf 105565330604086)) (.fork (leaf 112162400469046) (leaf 116560447045686))))) (.fork (.fork (.fork (.fork (leaf 131953610063926) (leaf 138550679928886)) (.fork (leaf 12885450816) (leaf 112163071557696))) (.fork (.fork (leaf 116561118134336) (leaf 117660629778496)) (.fork (leaf 131954281152576) (leaf 138551351017536)))) (.fork (.fork (.fork (leaf 13691805772) (leaf 14227767363)) (.fork (leaf 16107044931) (leaf 16912449603))) (.fork (.fork (leaf 116561923440716) (leaf 117661435084876)) (.fork (leaf 131955086458956) (leaf 138552156323916))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117661971955796) (.fork (leaf 131955623329876) (leaf 138552693194836))) (.fork (.fork (leaf 138552827412566) (leaf 138554572243056)) (.fork (leaf 2236427) (leaf 2236555)))) (.fork (.fork (.fork (leaf 2301963) (leaf 2433035)) (.fork (leaf 2629643) (leaf 2629771))) (.fork (.fork (leaf 2695179) (leaf 2891787)) (.fork (leaf 3022859) (leaf 3285003))))) (.fork (.fork (.fork (.fork (leaf 3285131) (leaf 3678219)) (.fork (leaf 3678347) (leaf 3776523))) (.fork (.fork (leaf 3776651) (leaf 4071563)) (.fork (leaf 4137099) (leaf 18858770448)))) (.fork (.fork (.fork (leaf 19932512272) (leaf 20737818640)) (.fork (leaf 21543125008) (leaf 22079995920))) (.fork (.fork (leaf 22482649104) (leaf 23019520016)) (.fork (leaf 23690608656) (leaf 24764350480)))))) (.fork (.fork (.fork (.fork (leaf 30133059600) (.fork (leaf 30938365968) (leaf 31609454608))) (.fork (.fork (leaf 33354285072) (leaf 33891155984)) (.fork (leaf 34159591440) (leaf 2236563)))) (.fork (.fork (.fork (leaf 2302099) (leaf 2433171)) (.fork (leaf 2482323) (leaf 2531475))) (.fork (.fork (leaf 2629779) (leaf 2695315)) (.fork (leaf 2810003) (leaf 2891923))))) (.fork (.fork (.fork (.fork (leaf 3022995) (leaf 3121299)) (.fork (leaf 3137683) (leaf 3350675))) (.fork (.fork (leaf 3514515) (leaf 3580051)) (.fork (leaf 3596435) (leaf 3678355)))) (.fork (.fork (.fork (leaf 4071571) (leaf 4137107)) (.fork (leaf 4169875) (leaf 2236451))) (.fork (.fork (leaf 2301987) (leaf 2433059)) (.fork (leaf 2629667) (leaf 2629795)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2695203) (.fork (leaf 2891811) (leaf 3022883))) (.fork (.fork (leaf 3285027) (leaf 3285155)) (.fork (leaf 3678243) (leaf 3678371)))) (.fork (.fork (.fork (leaf 3776547) (leaf 3776675)) (.fork (leaf 4071587) (leaf 4169763))) (.fork (.fork (leaf 18322145326) (leaf 19932758062)) (.fork (leaf 21543370798) (leaf 22080241710))))) (.fork (.fork (.fork (.fork (leaf 23690854446) (leaf 24764596270)) (.fork (leaf 26912079918) (leaf 30133305390))) (.fork (.fork (leaf 30938611758) (leaf 33354530862)) (.fork (leaf 33891401774) (leaf 34159837230)))) (.fork (.fork (.fork (leaf 18322194484) (leaf 19932807220)) (.fork (leaf 21543419956) (leaf 22080290868))) (.fork (.fork (leaf 23690903604) (leaf 26912129076)) (.fork (leaf 30133354548) (leaf 30938660916)))))) (.fork (.fork (.fork (.fork (leaf 33354580020) (.fork (leaf 18322210870) (leaf 19932823606))) (.fork (.fork (leaf 21543436342) (leaf 22080307254)) (.fork (leaf 24764661814) (leaf 26912145462)))) (.fork (.fork (.fork (leaf 30133370934) (leaf 30938677302)) (.fork (leaf 33354596406) (leaf 18322292800))) (.fork (.fork (leaf 19932905536) (leaf 21543518272)) (.fork (leaf 22080389184) (leaf 22483042368))))) (.fork (.fork (.fork (.fork (leaf 22885695552) (leaf 23691001920)) (.fork (leaf 24764743744) (leaf 26912227392))) (.fork (.fork (leaf 30133452864) (leaf 30938759232)) (.fork (leaf 31609847872) (leaf 33354678336)))) (.fork (.fork (.fork (leaf 33891549248) (leaf 34159984704)) (.fork (leaf 2236483) (leaf 2302019))) (.fork (.fork (leaf 2433091) (leaf 2629699)) (.fork (leaf 2629827) (leaf 2695235))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2744387) (.fork (leaf 2891843) (leaf 3022915))) (.fork (.fork (leaf 3285187) (leaf 3678275)) (.fork (leaf 3678403) (leaf 3776579)))) (.fork (.fork (.fork (leaf 3776707) (leaf 4071491)) (.fork (leaf 4071619) (leaf 18322391116))) (.fork (.fork (leaf 19933003852) (leaf 21543616588)) (.fork (leaf 22483140684) (leaf 23691100236))))) (.fork (.fork (.fork (.fork (leaf 24764842060) (leaf 29462462540)) (.fork (leaf 30133551180) (leaf 33354776652))) (.fork (.fork (leaf 33891647564) (leaf 34160083020)) (.fork (leaf 18322456660) (leaf 19933069396)))) (.fork (.fork (.fork (leaf 21543682132) (leaf 22080553044)) (.fork (leaf 23691165780) (leaf 24764907604))) (.fork (.fork (leaf 26912391252) (leaf 30133616724)) (.fork (leaf 30938923092) (leaf 33354842196)))))) (.fork (.fork (.fork (.fork (leaf 33891713108) (.fork (leaf 34160148564) (leaf 18322473046))) (.fork (.fork (leaf 19933085782) (leaf 21543698518)) (.fork (leaf 22080569430) (leaf 26912407638)))) (.fork (.fork (.fork (leaf 30133633110) (leaf 30938939478)) (.fork (leaf 18322686064) (leaf 19933298800))) (.fork (.fork (leaf 21543911536) (leaf 22080782448)) (.fork (leaf 23691395184) (leaf 26912620656))))) (.fork (.fork (.fork (.fork (leaf 30133846128) (leaf 30939152496)) (.fork (leaf 33355071600) (leaf 34160377968))) (.fork (.fork (leaf 18322784380) (leaf 19933397116)) (.fork (leaf 21544009852) (leaf 22080880764)))) (.fork (.fork (.fork (leaf 22483533948) (leaf 23691493500)) (.fork (leaf 24765235324) (leaf 28925984892))) (.fork (.fork (leaf 30133944444) (leaf 30939250812)) (.fork (leaf 33355169916) (leaf 33892040828)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [290172303541414093430067200,43893531317140859200334999466348546,2436488464164506157716462047244,244597423605448176702958263867608043538,20771693305280312827445610525757462,200727545178449032575217684647669960729,2535586541190792238241093783578,22068717640356341833933166460801051,1393950779636204861231138975652322934689829,2070030404437952951942418763820,43567507215594198805125342282715189,3763488851832612090560235606076,180786690887057399296261375476134842430,4536095224758256227553485590591,32886730854116157514563312765433374896712696565827,4496476306026850073976747790404,329669314529127012267222960764056244293,40161567950068951842328705229721672,31583474250073641029705,20771485298707993333381199440646220,180781498580256658232740009300354928718,43567269502090665129625028923592784,17525824332698954829484502415052898,180786691055417244786286724495748370533,3169205089899514502266808701030,334986226631124635566015735788138664039,145237708904,3644650234838908657026756776041,3644650234838908665822849798250,41216362200273177183272971102195821,24989711405599679413259709092335728,147387617393,42269670743487100654289191162679411,149531234420,146314006645,29856826167367962444069992996016246,129667797112,3644632100508856551023087980667,304677643984648196863725694,28337441763843861024896,233962301564917945434128989302559871105,37930991825220477128835,291116590919579592779886721049558716548,212692057929625910616795628322530791561,329668097554835392535778668967513034898,233962301564954213651349200758264303763,148885462852561673071014973146926157972,6154882267793533346930356730734165266135311712500276596887,3169281252668872079474821173405,196739374274607258476056057037340283046,25962752021863400093065534578921641,2416750340277336151345822830762,212692057335377215059369014069516308652,24015492156778941693797094019338428,1644360053834124851057981014944967000494269,24016036828635119678110564402598079,20528264717921630841987060077302025,409775634359678686262685898238406615545615388604868280187922714938,1677052416958728821389690702792685037326672,409775634236974282556050910448562013244781550748520213168554021263,90986193858357802539151526713162211401121517048222,11927483071150050250929978864832929,23762162893205197033890,1911574080295048211058429301157,43162096766047774152942870219264449,8444838314662239235356740887446701030260541174589925310002983234920849618694901529787846908547571,35369238274944381362646561096431026303994235277760884097974028113697806005360033012864014298993919414677285768361422287540735]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 2824819650483781954473462465392366169350029479050774661618509591592685301510724051555484754306206061157012305064414605697359516316904529939147440562478752005611486158016662707501819963644664148834809553843256414252439991761015648268268950251565248229502054171889285562874882371125583045898424725005624253423607627839820233156280557105240508746810404898472629601489848050256917572988379273241139421876562508894912857535685532000376707871713780780840835939052339872786049561836709635449948830198730985483031141087217369866189596936883530505381498464951625528360799549842832219822439021617676695544385869510208633380555634635888972827637429251449784374563608737908901170834109890209493081567514791024584160648780010069407662839836307574569611387653523605715474571348597450690239931311499904978291221252950536735939389209120562980381129948434847318969166798224472983777077015429322819323772755798234985045845627304135361017973878362930068881739907106789175905155451862920164922113647326380576175320689689909503707048137800614021394476656073108461003039100429964214062198787587001547270092033375761780104072466276136936759785062115277248713143134190052819628830610841689335473768794783288772951048733973044442319750233918362720514878215197325359024005603883492942491566254867654213887441598475759461393285487654670625505865348960887621878412215495516864566001176053009583548286319915029317180643789386141586532507264839045962311062704679369831668962122398120111951636757336918134959658042828856704540314619822659081734122552973255820145001887342497150649329484185208203688071563934280292298740038575344022232869232398379130097725997188242205195465542796760900451343651863892483467905574821814982715130280842241137088764623121632207083280585873021822495018561617286993787276771964557867210125375619836287648399230297925960484952603470322862511236349026742310171881626823442443971335598841525297066724366556172379788585912300646889993564059135287099753235420194360034984359578063549108552351943862224747644665261606164500337732181345014109597406797330478710357638160332780073068559154614046573700785403721699684899435738083203772381099262872341840867711767651441214412585463339596397231305671269040731439308665538741220702926555761035881487979500742117517526561930910329409589762157480148594313306512948653524664587161629401231758485128283687622304572717527754227437211137380368685131236092968701606100485039233764451201296512325872280933251575907573220530249350224029283459556483677881722074280464349392637725819058856227669297016932474510205081578820628031595264305655212495114514290074540725304037352257175597123283549957439082146184752844420710828474426754132189163589647660552551494292605855151571313922296622103042614316522253787855128531072766032203357001516121581996792001211780518283153183528462239087350523229021390798892875483425194825663257434611791493263193451703107725340443721673590628033643286868973683441481506365094905260641274683827523363113450829496752657393635073902710997049845970788586896625933162820172314417690711584683992794707566200558923096785027347598326896515676868720463306131313912973262)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [24989711368122979023220606944547542,751328401830199965595201289394025873053751355124290286,43242750948432238402841872903017309,29858083935000943687662457752916894,289792231345834419250932274953537065887,4700814522360816914288995351122488276931977839815463311904502788784992891588308216666638296768588782258720088412542571426,297767842154862020708585894520412967845,212690516010896621932307325074059301800,25962722349988821341376621411570603,2911758290802637286683556647855,4912455596463784758257670165425,244597424051106590845695162835050861491,24015016763624158979734246875468726,212692057483966287548203083734434747320,4912455596463820795857493038009,329669314529129430118844100839923422139,5618723658712022668421256117011210755685969475714630664531036112371133866237795135840810764414555862860543772069516645308,329669314529127012267078770800868201405,44542568424457712653901311507502015,196739374274643526250824648695112405954,41945152189828673927506035142104003,27099339509208760423651869536490437,24016036850396227171037260188619719,94535416946571769040725922489343438375232672700367845268681103356531723349642759814937145304297357289242836828348849810498169060520404030408,3268289863133308068728265839561,291121134486348403863161126539186869194,5538028350021806774994508642886116634613166169688717429755078007479238628049768848508634347124551555628171797945368286156,233962301564954213651421278145123488718,233962302485982816232872466982086415311,4476666848432088471460024292304,110356576607101797108096338200095887757124739273683,5497680695676698828281135106145693952679992001957860803158194991851014965288005756984850174665382910583311378158907921366,42350324925871564904188193846432727,42674843479529991630971349867008984,42837340469862738669863241236419548,43486615319706200879726026239841245,43163305017288257338825382549656542,5527941436435529788316165408942604248082293241717578266199179281185475679608515614734416331149134525795450868455463556064,5568289090780637735029539146005151308618694894730534883587158333631423298702528758400504539794136679411636855517537735649,5628810572298299655099599751598971899423297374249969809669126912300344727343548473899636852761639909835915836110649005026,5588462917953191708386226014536424838886895721237013192281147859854397108249535330233548644116637756219729849048574825443,44623698062872319335597100512646116,45110475893359959425771834543510501,45434994447018386152554990564086758,138791064551,138792375272,138790802409,138791982058,138792113131,138793423852,138793685997,41944676733798531495709248820712430,41944914447302065171209562179834863,139863430128,139863954417,139865527282,139866051571,42269195287456958222492404841288692,145238496245,145237447670,145239020535,145236399096,145237971961,145238234106,145238627323,145239806972,145240069117,5457333041331590881567761168761022513540362863662804194979119902587343389861742561176457929834547248395799823821219927038,5457333041331590881567761369083146892143590348944904185770215939405067346193992613318761966020380756967125391096833741823]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 103340636663374943412188769041766561918149327171816258432404330558391428793917436689309776360550628649796957281268159090756395016426970026442531578493511000614545275089224161854601137752823857698805100207150010101098813337191139957746208759522135988009466139963063105870694184712358311871648341750193601216073628584784737674541766374502835772675078023564080290522204947785256744718735431469812015481312764530220572408932379425951317773853750690422532464307173528908546152446412054387658023429384089010511778299251200991285312588636579073437999035343543911673170963524988306466683223435890941400756204573305663942852510424831133065482477885962314319942383052116138934717798034068439228235320363734468504871138114797067487581359118029480429341892727726927404563818518703852750230209664722100165894688071955404410779581250049840712302942247885694742263237630246526294418884146056557190072017657630256318239395461109431997866072407528940591733081676820454035876014674268742641060022633067114907701037716579262137426890060986214188347904014659152317716836868331279505775142658816499199062380955722880220765372400450461338503979666816047910320309001776684464154821532111682262064233362902547449312687237444882899301216121320524210480632050535305437624079157922261537617715833250524434989542734812619838658150442077570547441314387901108264327545728994231729424926531771306690284391962963760801905697389614433636592259321203712369227570507110637167736147934993193069089501863758005774222361313685273253800263777022225255291933848863735300072155167493903670452984487770363791578007683140692770107370747571079899754723785374172558771826230857369149276618056267010259332087600375628800566858765697066585770497511712155406001682964161134212285204145597456048247842737814912240413147764179712805750476795351264942405285796995598188342531684301041063184479375138850465263888000242960355430342693497068591830688859090468907083218052740967458292526157036138742117214061495856517048019486069993073719468721912880640409698079837947477311737986808911463806075856373585978643128931392968715132067896075411788887351912338522132230619110889088254698016688373568667130704742090415262200469721931090178235427364308885610971108266898792604948013127129296789465819018830702501034447473811965856809970926954121278121951595316247825325094458811637072335841357866985254784948564246744659306617341607950432224958871536974286341255000288037097423643874629017676772791064481201019560125493336016440726381591606863974414418721283956980024507336846880376847168615029455882754041042169416170923687779480433542090385047815646629532366793561942726530649386352098453365612174163373935059646928992697002170411911648505977588680072106805016449382730250957953983173287190379163121583122694552385652115381621223656731536196276543688733001672205957258134197990930654312734495584641718036504850836250632120767126531242772100195021021246941498918939225977969428548748605242439987149505966170165903161147069517863904857283825021565604439865283547807999232549134846413642630661460308521788385498117677295093457843928378635002319300832397954029013406408388782999472052)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [146312434688,146312958977,140938351618,140938875907,140939400196,142011307014,142012093447,142012290056,142013142025,142014452746,42918232394773811676058716882441227,143087670284,143086883853,143085048846,143086752784,144159773713,144158790674,144159577109,144160101398,144160363543,147384472600,147385390105,147385914394,147386373148,147387094045,148457952286,148461098015,148459918369,44867086978116139380684467528078370,149531694115,149532218404,5618723658712022668421256317333335134289196960996730655322132149188857822570045187983114800600389371431869339345130460198,150607008807,150605435944,5659071313057130615134630054395882194825598614009687272710111201634805441664058331649203009245391525048055326407204639785,42269848960903835281478738002482218,43243404621879115461828206064210987,43567923175537542188611362084787244,43567942984996317577863393238553645,44542112777886345611356556604085294,45191149885203199064922868645237807,43893095480028267547037878207058992,44867027501375695995801217406473265,45435014256477161523720047385777202,37192095212952838640691,25963197756440607443559670334100532,40242836246231619887554211526120501,37159692081219635016118158491751478,5031294213900534324130001359928,2931508511770125558515583161401,2931578632419250345192301827130,2931520601028285667213412930619,3169281252668908119266956416061,3169281252668872081673844429886,2733434475017242671953838478399,4417277155666058993048671425600,3644650234838872628229737813057,4912455596463784758257938601026,29856974740725743914825768683082819,3307889435804919377075756274757,3307908778618033211142551573574,3307908780684086572792720856135,2733473164185317259833700914248,2931567749578026538715247285321,2931509719957967308410813944906,3248480404358026903089242707019,3248480404358026903088705836108,2753243933792595895187973280845,4714380351965818014969986159694,5031297842006212819711761978447,3704061686203565761924177794128,215350837716757361802056450171237143633,4912455596463820795851050587218,4912437462133768681051288769619,4120135278462438794664872514645,4971874301383395579727426819159,4892646137836059539611007259736,4734189810446059357422129976409,4833208089955706870690890388570,3090043418600422826864724939868,4437086614293820249297305211997,3169281252668908119269104424030,3644650234838908665829293298783,3307908780684086572791647114336,3307908780684086572792722691169,2931567748397308810611199841381,3248480404358026903089244673126,3248461060364195340917863093351,3248480403177309174984658392168,28559851265248772635984480359683179,25962603507745050016945417319617644,3644649025913053013600563106925,24015492156778941549673108507726958,40242687689799242252902669551703151,36348613544294680262278551577203824,40242836246231324739633639013782641,3307929330356966659838521578610,2931530272877618485211369182323,24015492193046716318264766279849076,25962752096817538851015082238055541,4549711394572603867728902718383357571207631991,354244615838900883189965544579389297786,3307948677597569300769808782460,3308021213146746178520291153021,1481023850745019859579198114395175669470334,45284896247279860025886027030057842527746483203137046136973028583795260686438974936824166569093315260719578728740538737071234,1481023850745307100354381416260042961982595,29856974723800339718400574065513605,244591987919657472651178308204752180358,163707363415856724000925370810305104239307542402186,24015403003335005581424214561461396,334986226631124635566015755579347965078,41216391921715633288841700593538200,233962301564951795799655930503409702042,27098388731365070240011506680108187,233962301564954213651331188558778078364,212690516010896621932289288684243522717,372204042546194121397460360335843202207,40891843652660117640549271938536609,1481023850745019875295676635358312045745315,253903155390880393044860577660962051236,180786690887019922300633359198328100006,196210475538831934647383962920441103879534943507630,27098388731364037204309181976843439,353595011675925481313622101479824364722,41216391921715633288755936536466611,2931567749430452586125570872501,36348613544294680244259755021210808,2901980534962489597410538748409165874566330,1742442458414731581779862038066639269795011,233962301257902770029004739477326795972,108163253709872121097190618865302575331717933470917,2931530272730134617810258924744,337644682622688423272516633379289797834,180786690877146625427060645501893612747,180786690877146625427060665297129739468,27098388734991847698855393933857998,4912455596463820727671933408465,2931567750906282192812317611218,3248480403915305045320213468372,1742442458415276285070030045950112242635993,348928272010818129802198241841128772827,40242836246231324307301269463536862,334986226591506929154738201590283113695,40242806545342526317202417183528164,11330096293040006539402480719477573655202960614,3248480404358008888690196354280,2814859607345103689718300023759741516879081,99064255722,397739251164516792961963246,2814859607507293618933214021940750292456690,446096283949101959950210293,26611551472501694385977411231716598,26611551472501694385977413647635703,1030085803425866628615685379322,11683460271360928952060639893886205,24015403025094932410672598896252159,233962301535207383458027994200604153088,52093929536524157818116,5457514044748512489852279344004837388038209300375438868316942377237774338109532655349753772203311828975847052406400587013,5538028350021806774994508642886116634613166169688717524121474365072040395421863743533878820101114554359580915506920658183,5457333041331590881567761168761022513540362863662804289345516260180145157233837456201702402811110247127208941382772299017,19148843016445345784024781799429388,86177518861,196734181561770645089277897438253913358,37321971153000070040366024809944336,7131445678415403554862624919156131485453484871274688430202735602799893,690804603644669264542801520311997338235546705480405122382989454840230240884248333761471071794043458983930878763308311,354245183993966258135752028319805183257,289791500535351403848500148974770361627,29856974723800044570495402229896476,218001829662727834747198721987784578333,334986226591504507170451836862151267614,28559851264039846780347651235779872,22480545122202459220078537141772799714786743586,233962301555014424824607943530302182693,233962301555014424824607943539160552742,289791500574969112473386983034631886120,446104400660633770826765609,289791500535351403996074101564446774571,9024387452232821558911250618473614195940164889310489744688,29856974740725743914823576639247666,12359355137134464769461241130449369476078844515476987122996,7258713083013303670230472422430194903333420135508447860023,128983942544662694295178733459481759675131256476988,180791640716103037802978328794078909758,26611551483382321910427464744834367,233962301564917944400877120798183134528,3971604240612295381216374363458,34238985495088146722386423364818243,28559851264043978941085557385893190,40242836255903469112283620210808136,337644682622696886934710375181049501001,285803329829580036330057194135986017611,334986226591504509679803576414528869708,334986226631124635565997741180838483279,200727545634048443732645679314963469649,25962752096817538850997489246410067,24015403000916416018380011912566100,3169205089899388377286107469142,1481004571665327661550539078021034925102423,904032306555553959089378854991524403604803207920096604,329668746621658110463587248389175547231,24016086405474498940258565040117089,372203474579310141894088338353777874275,24015403015424706445376282910922084,4437078158896686718790319641961,291121134486348403863161152928271242603,24014927634359181999515119844037997,25962752021862366931282223063635312,212690516020836410021160769758677702001,1377018814961397298710094143134070100016189727008232818,679722789401933317264348040283832371908038077605228674528250867075299430521227580760190574662195690825073204880577908,27098388727737259745465289083917686,196739779833647096794409754901029819768,353584951580955029456525739244800513402,24015095995414188626730668753360252,353584951561122601090581810463697343870,25963197680277837977869680838186368,40242836246231619959664587495085441,200727545178490136053102600837240395138,1481004571746694988077252312197259619046787,70047594940078510556951095925606612517413827842345198963493402649744607136679764704808664487535783660514304955780,350936555684355638941192705867319154054,40242836260739172552926703639762311,27098557110553226165562959485932936,40891843652658051298895665718629771,29856974740725743986942745207379340,36348613611995264102518327780742541,24015403004542750683297541253535119,24014927634358739277657348667315600,24014927634359919941346655232824721,354245183993957794326849152608494523795,180789044280397931634582743388680099221,24014897915335315691232747059418519,212690516020836410021178788556307436952,906806952303608306538243206965170363520322294689485908661831006083587722936102579954055759786485292600502999002401490646839958755901135368784880528911340956,35537247862103076625400500556862878,36348583891762914624417102766183842,180786690887050145888953636101090940324,271182714549567412066571908728794912166,3049095516376232303599166139747339716335016,11280538133259982205459231384879482356524236259778277807529,3307908780684068547398826661291,351586159847331051444157930458828608941,353583896776796470836774495817057768879,1408687486448463336240141428848258232500989470365669256031099376677751150112725260012885701262781996502968376010597428823750529357232,354245183993957793293813470082250151346,180786691055417244786286724494137726387,41468604950067456087480,25962128092829455029901055595910586,233962301564917944991317048532981880252,233962301257901561250849151631009781182,2703702151933648721566110946751,4912455596463262281318677255616,312791456391284433441804746252102858539717147011324158990399657445326015711766419752286117029742299174607551419487694,108681347873010643636992825237529256508806824458600224155309520,233962301555033768375573541551139198417,312791456391284433441804746250610403081729005990360168427535591170104324604891641697344706997137316634049179327501784,11630828276216158712124190055538379364022742015191704526628505937142756816500757338615142714857999432325138157257727028576193631907583487]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 18096388186319204483942737836768053486885538872800306863123767352240524475783429985966220356118963084965920824598960027967983797871242179352134505647864198457733125166972965995333332331363672214240228493105416175858398868355538483348091702326638445498236802143068510191727496522362877395670419986703398503738041777068696143637997030845637864562429604434934871757313146258688026073484044317816810812580876489568657944031583330607880890736732276218236795641228655325574968545207058816933072873150718560767545357625586660750839677946034758534851778039925473826278417976812746881665644289358439341584635056878383903037934188206447967345754305809809634755018643952055493047215190827425843136012953902120542804121545503779472111289252319149155522066554818482217177607321195080936735843787535178744782863016273676009074597304226501155261525443119219645135448998147112711684566483008895585836306638184533237608598489985093629918776344764766860966078174077010241639920333484122698222507818040663063937328853983266756333982992119830458035772433072007752793345973329380533464145944485144216613982723594998063862036428809438312999165750963849660824318828606222736069613748174754466068937706545904236484657395048910201955951024326900530136829709644749246522777266112261684366907439229433982467472344806912096188562718349845435793187422448921608726479416634861161186584486162047254811020678540724934008649837628996924569934270912061068787814988616859081466306263278080889241146444607201490500118010662047400622739404098223719792369185630389108019425878261937103124260697971192039243050453300791322673503427758216549148763354383129358829565257386316833118857234946677917541790632271093041698488375364805127864726809936619166914380789772053056950760814889611817392038038344183812859184452743826926836191328986304357753301386146108749879011219256838712084970282464442270015768453142038598897170808336741573396835881134306271239646067354432307382428061457729494758976301689461132428135872608213660572456031589267800137359356691961940036173354995252256532235423160024223622333708474177294608401545559634738209851650569629781322168893386508316798520749805045269636711269968543627925719477789194499151830893952082671627077995333089442441631482690000999415253162931075404852529518674613696086301322451637397423381077728831949054105410347132365417657570987468045500332334764703469685239109246349547050464865696420624674190688950063589650997964458038334681630120848669768515892076351971890425507676577349902330111530880369379398964382969467229465900616799892986171378829320091732859676370845489723674832003861872260430461848344388181195468268990948510920983430078448436929352155930740071147759495883889447127455892715422232502510349975937521352303979034911766372068368857863279413187308584951336559001167898821995708770038280522202400695205702709484567554279630620972209804377642072214409007388379578647417804418842254268641744151551431365382429247994164855567321610093829079615668189842854067400017098780806128508499782188011390721771361097951755454643427810616218040308414054055493036666656457278066781390032371009489585055713157671174963489656544683489961356873652014298440367685165990508449642137385149952713341707946096046202866090357361377574697647503480265712456153804406562028107492979794598216647222898087233483715847251401909637675770391028387636423723815396556118086668536778260409428149491895484336382608499922529055939107972904227532938294984792532324762124099338437278315772952144559615334757550079098428593087605794537834284783734954085323185021481705953414010421522904647651222266461914716566221274747902108259177547473405206492609033937702636230595916063786159634954457545548354230679190430242444810820292409593380317099921577364138829444348938813022258260426102531438390255384949509664118241363375945036572923911225449800460870265862333710910859445738607190266136079027427619990007207633082428497121558750059534524871623182354841065514455743929449217342745484035983471323973345586989130454694232358)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [29856964820279139865504664390112776,2931567749135250637747737105963,233962301564954213651295159763369727535,29857420400348812579478538015905328,26367786158194048610117759833052724,22068687851210498055109441380161078,334986226591490000208748862462601467447,180786690887019922300471196623978010168,233962301564951795799655915099240568377,24015403025095965428340726094665275,180786691055409991231495137509729637950,36348613544294975482225928046417473,28559851261621995177147189905331779,26286993318060046896767398479763012,180786690877146625427060645504041391686,233962301564954213651349202946281674311,40242836246230734389795478748698184,24015403025095670316473141196265034,2945652335774967075503301733290441324959309,69453588600573953107548928425817415627495983129976851548753391565159715217078476849149098151517460140,334986226631124635566015729183552706221,29856974723800044570442618959861423,25962603507745050016945417319388848,119857585710319015125355296985217002404918193133238,1595459957349382108992000183049648198050710214917854903,24015492156780269859370401106794168,334986226631124636893911086512998192825,4912451970867007538901256017596,30994037522090575153807239197202110,4912447133983083493446827644608,9024387452232821558911250618473614195940038788520923371204,35537218121317955232211248051066566,5568289090780637735029539146005154790670647931742033301746951041150981792075364996971368085684095710433327291186829956817,218001829662727834746766376423557011154,850780496270947030184693008998123726528879874283497432058440029911,200727545010051708318298544116743771864,5397724465529006885500142130905,233962301564917945434110974904051734234,3061330624048253376424473642640382040345717364136699742930020916605085117466809974292707501415815431253807837077146128742167439578847,233962301564954213651421278147269629664,5568289091081287930879837738399538593230342280039155923119966370280741172701305251396491257887278266965752947232970217188,200727544534682733232712518555480069877,200732819238884918937041060379077351165,4640293040843154980780466292437396001227401400152508822579673465187554130255740522655388715506907603245608057803682977534,367552069099320913967103495404497475332,54455112777958980425477,37159692092101738334143883918808838,484814970777868088527394567,1426203646406363384273394833160,23853123972658047252902510973785865,36835133924360283479665662222243594,36672854840491326993900825301063435,4912437462133696564074226685709,4437086614293694133112160032526,24016086405474351366305971874010895,3169281252668745956693143197456,2931508511770089520916028692241,4912451969686361943163406817042,23853846944154740722340325673244435,5159836853209985630387390551828,25962752096817538851015081432749845,5546266388730122256313482352406,5516497788721093635854842369815,5318275039185573230972252690200,5268822730530457156592939177753,5318272621038750063339484911388,5278658539781617894542712936221,22068687852418981315028874801878814,28559851227771334232054041976772383,40891843652658051298917663467378464,28559851261621995051026607250609953,3248480405686318590380841637666,28559851265248772509870494774728483,29856974740725743968868964479964964,2931508511032147689380639905573,28559851264042208053658877703493414,24015403025097441167866622859056935,180786690887050145741343654714395563817,22068687872975737888951016173573930,1377018814961397311337922372282001047773227418799970091,1377018815095212671564847581162046185396555404418619180,14274088619335996136739946431877354068587583277,373681720600139338772940790959426958051517587025072758665048565783397024595046076620180161110790431994722469270892619527352325934,32887310717063413337113088666322112093838343509807,116932263533857536659232071598319016421005533419312,48552154674371923908403,330041766593454182076880692,26773830569670458128924066040616757,15745110173908939150254142969809128699843417910,6669938462343471475432667843990904493600036108279608350519,870531370080891587672577445133199646812255966464110723176371164984,180786690877115193060098319421263845177,108524213413721982187621044777635611778373124200267,25962752096817538832985289760184154,889048991724709349664006518457084469592475979370534761,43893095500583696027472894103885682,44542112798441774127815972010235764,3169280043742926342063968491442,29856964820279139541230102888486835,665273642082166178446395099435957099473286856056112471256954847918647459285847229829626408765111513749428,388070205934956382462777271,28559851264042208053654481267595194,27098557094836009810795287969994685,26611551472500956498200064340236222,567673334280936517004429495545166898290882319626045953708387108376168687026710028925223876378060559878794689013454847]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 32513508535760907517892354585921791660894656513536474969033873233639133577064872768828537486971962402155626075765966796278499118592206273151537929666322778358321778876374034635728355799170450632429889884905761040833416915747822852112091398230315628432018908149346742084480859829541717059974030136695288281978292036136575767827380449571149052040798812210860655830193871859607681897755920559871345446956856417370133960905793334152588395509021629285696665958124866293068557667447508373605281517945516847956864605879288593170934249664228204038235497376835914104719923282883091106546315890475211346266141531767907537770913820403903396808364602799816013284230355297961802623948300923994131744197854767625428816238293951693289873481311541692200586324751807146395613096828151348384028932799686725467344518165537794407314019790858791673323584164412672330405000324072651759363020475278516971259309619246603381026804813783466233315157750271300323830543911210979437866960957395772537626044654268904735636590479622524245549481469130763944882130662894323818412010784228623256459324221688719846711634249635055637375396571916527437159760250056117805927376125157769355324169135930253129363690239096613107308391729008703200521621111579721494006999552713245710131824632057607997736705660897164156947633097418020046918112359672507494708565336536318479295491136760464043216103160012119127197444745584009368295520188164341456396769809871490823061203960271288546069587197131301322841766686688160399132147516908284291805708468332193397426099813138430167168769297288783162318054619428482567914015349517346801538496638885079346616680861498274421499833784534339573076527795704828598799816595797820972254796659216966211266106721439503663049323273611351113120658435355034458384247654475052240483625766042896879383854640866204999978498357141525693613100685700126288256235032037511481743080048464992216212900134643025213984240317436420173184367588049613944283657658577243409922327330478319264091637142341885779482147131298120026202330871565720173870463738198774000192631749059190654393049635598920370073040507549038995999124803035914391779197539739059894320850190738146574604010220040067359064289941304556845870427262613119169458823362132275363034452279919383321788109883634793431748555145832226673182467922070377924706553734749183862493268714467848166428980860609174343597181577582754917658296900853226873880889959995031184514245794308061836799758453902616746631361736897209070744580239544572525669800434533474636982433558022014543224531936566349586991417870685398343469067657554104358470377601424892795144106251283968066665216129431048102763752172527408077686699089432812716282390747748520774734048094631580248946660167728679051126819924911178800669006067283467730641026105724105106509495531323453884807721645288787414155025473072350986229047578840211884874688909800514567278052974234913105578894271203793925878933868259305558144247862246319925733922927271510605027840956284833866424774657796121903775927639263879985373182109536984261291427738558103240580945303352575300906004337553250200185625241941657655794069511575086360976670798421238615243454844501321730492623733995836157409352512303732685685570487913440840727911800804395816858819976594251457641583203275132580206344934920471926629393059556844879960876906311292436403683041157674210595836659204)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [4650382417505812843564234595530298123318524946852219233360687101579907208080669398533489129754308156848437016932647016453,23670242534646525726671141153784369164350115634151284046912157210093869047783861831442093319792310123977093922776754939997078516563810343,364893450808846872976452720832508139674,244591987919674398055284646012853328031,8458991859569199636644564502466018572708756172984633470550648045028046160651211666455454992857822076491372842,2703749302401941072917420939564,8458991859569199636644564502466018572708756174631343329496736663336417898962814729036892392043592948690032948,205442420519380721139090284486208670100936050252797533818528655485426359228925329523511792812703204098882006808942799616702344621850347280693,9991675835614252638611677436961386096025934140,68035411409653985483070,244591987919657472651088220817162934622,4650379954429431974178043953248669601423978136631655252062063019371753971908676942537811949312512104830838861452714023342,568963797815901823857040591921935051024494579526014174638518815217312994653338175925069670340813094230447,20561984040458467506681897055743414843471927768,38095912586685906732466536064912818087782039043083502694575194253748215011326943738709948231733115973844957395529542697851382,4758633006312468570170907303138767067946646654197174067077563803605503]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 53426909324636903168335230604195616474116171061933416757647848660223879336888624926088011705223676010134090977863827054990087610973941159692973661501273832140003763625303186560415329233907402565199040088456661177228647144629068927048702392737399633449203629362193267620591011378953818286235806970439968311079182599605180037232100735887667675736366727946595015554065234204661491638686997471208104426664077691415880881308904479160291633632953829204310595525959156671195024158007508829035287793122963786255537246892858061271983677025877880651328152559831252625153337308438029128321351799081664340317075523825582163919405519143946676848380407745031930187208672736205103801235059425556007531049884324817697969409747149028123069503210923233086028041287191891769191127900603796003446306939774633507941597484359229662308879806369772571303124966884998284807135500712015971654950596685357996922113985556433857200063800781167491947116110688283884728895582182737761038561630409403454850982618492107573929557032327389079348553194567322523025637384726064810540294092620426520887224253885287991049210153123243166561629556230272584087370388418603162684915011610774441739723941596329912023840888781740289302009335114795205317590718456973638778818335589437421832685488422157382809338830588753623731531230715381418569142022297041731232516695796562750106940233349886870325387680100998797481848385827416543022740855576792991336018066442260747862056325315689131314669957130686725445439389616193617715821987718732293070381672613317245236052298586583938734300281382502635456478205634941104916086377408996244416205840962352423648042214446330389142205937732157100918974831841360855657892593770988900211127602850974258465529357481230993949821100797201593472154351149914046486034559651588696469449764347740551137342927279706379076293330752941866742417825892689946926521706195111122658521534462086514483963801376973054881016011697686452212714026327287643847302161886206486090701961984089650364256059699665311629881086048136016091170241754390344384627580689621845545893613478565843542061624754402074425243529569203992692719905631009150864373288761508763779938242822752944498056114518849878416919017492335795275149514268255621269991064749264937233763775073350470049814008546805353072189975069980059810262007146774007878415702349581299473161221773729125021674669092524359446029131300377134624375445880175524765807824098949735951642082026015128862025360576083357326516115739469213621213208995687357335989842926957511573024850791351482400709270323913791723431266665671227355892959938267157457486598278734305350855374377013489947395928972436794698900212039670813357969402518933927199014920428176752885846863924162156571753114232729974236979852239442402399188645877569527424947513775598427167176493587820147223183665453885522923230492729854445145941798943447321844087654292683457789537099077518740038921170213126)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [40242806545342526425350395924060690,212690516020814654078954333288272796179,4660951431708335000429170332932322547296790631163808706773808350049410665138380700844315470709694136940862010,4660955911744899035612835089068135879698996434835875860587881019902163494023995421079206607878742419412458043,568963797815958867330491034894324894992091919748745813080953730498351572509282066207078202476031719348796,568964344695422250531621919872106397846246311673014876202006890981858403489165902582500238929842474687037,4660951431708335000429170332932291788697870787332993568937387216135956867329027883411516715219351553683069502,610769579226742025982265908047778320999874194187204120669254478552337585620213148306221455058920025205356171760867907,22478465324016283362044947261187450578185816040138621162605191470809533206047669517351900594539431219000936786828286555691588,610769579226742025982265863231494143394064693727200566366695943967530397038103031826671134701360764043612487136942662,337644682622688423272246417401647569485,297767842749079285079984109965093411408,350924061353539424318362089001740212818,24015403004543193477223899436587604,343610791872621556206735088097146542685,29856974723800044570458016686971508,233962301564954213651421284744609405557,26773998929515800940641452321512055,348930787247542048228223717425398520441,2836646320513669412425570823782266377968250,42594090240179210680047847661017723,107066489577455947733575308234805715739897082639289666769099394,334986226591506929302600382357087984268,23853123972660556154227125569821342,40242766921588976751985115715246914,40242766921588977184368063338158915,3169280052597579674625787304774,171958921685603432795909237474978275588275754934682697234045750062533697511273288773308498775749059067390320386720384787310287687,27099032460184465602060925615184713,312791155741108742486530244484039541211303662497822962082433903577934444229001055244721331659937384219545665152326474,312791155741108742486530277078604819759137481685776303024179293171625562938452778568890611952437644465536573565410123,312791155741108742486530277078604455508720189361575505625071763761830567487170456292730377237610818420983097588816716,312791155741108742486530277078604819803601643952905722066830551414961719554108452680496588543589356724575215347145549,37848016598389563452831280074453735573708672824242704887835709159902996532217637099695830799438514654727880911033120699030350,37848016598389563507879726347699807460789489196053928355509512190936212800989569223183907409304510370299087940662680390572879,40288013329350044785497,625545331550394435723434538452712694013237620077249799108468620054219106743739225351576367481568141221386554079026012,190364379786527528689797573576860951731489330010973,89936665438,11330145295695090796410666288185233365271649119,43161977915334437496500294198074208,99751278272011547761169113948451404512821512346465,27098557114181036642074975015213931,26611551468874179039356176816118636,366235420873428111374771004502254943173809185632610715983612536853168679024960100059857104752139663326610715099423193228522920813,40891843652658051316932061976861550,108163253709872121097180715344840718336929064065903,665273642015408424488667906229209046189411973364683331109538266917888426118296610765439350192664280669051,47371563053654512606076,26773830569669425111255938305727357,2341300877963998888197227455792690379529086,981873343343195391365202683247532067674426118112385928,6694332663857071233732945315622353086419219979769395387279,2550371931711898486229430370194451577074126360962100468627,960902258222614629489396856794640301671396597836127126,8238815992434152771529925696517018226392285917569633874806999802128398568419751406025499712104528140424027038,877118411683607419385992169095189061104055598009443464970898611106,233962301564954213651295157551729515427,1372167394161502943310816401213818531257253,312791155741108742486530244484037780408229518893089397788392872515744911285506284970866823773560583201408138132691879,180786690877116401986188172019386981289,3496096222969965023273751255988,5003421930249776676894246024453682370875476315386466506661842436625743813166863190855744970215934915610330039833271049143,3307929332865723853856846683064,330047521977629370054974404,446099678294150901181553605,610769579226742025982265883603346604986041158965855859756716545934716861628978140672536062806344428045315697560099782,186768216868048416360783676347496111047,2009142084206316353665429595411869469875144,1922010519275993548615007686744275989666761,1219686991570862150468904830243320515009482,29856974723800044444341828588968907,81851808363671560590140411176162909290930966698956,16458891953818143886143477998843836195359792077,14318020414761881342623731065165554527955426254,1481023850745505210664221135494759848352719,373681555326057764698366519061889736548398706915208034540397564644736768542788669660756427000324953263069249472402330545939389393,16414829489969284127477427242859373195942206418,4549891071638355204385110300131858758770990035,106261328512634464373907206300666037187152706140899306285145045,1617136797513395282441248437478981676145623,181448059778648693757498328056246410200,16458891953820091007365321505732923084446473177,234620424716309014562779574406723247066,4549891071638355204385111628441567045143862235,2693853037561523490920436505564,348930787247542048227791371861170953181,40242806535669791162333527121763294,426761587546799704031468512,1747759363501921314341154154637757568359394,4446975634582358083198315797476,8032388858218151860399957738626022,1154293620390724185637684026407258857511912,370205900027974678770231356408006351850,131008956414507259476645664353531877532826157612683988368113934354314246020482235255299681262149251039564903208907223409328538420461093100526,233962301564917944548541147568424262639,36429148956981105958248067685850097,2490029344076893168997252046865139028207151315645068928067484906623049284577959594460400997998330763789205724285171507963931438193657,612000591251880306118243415658325787058006812947394088555492511798326547063561369397005939360479330800333385015335930,28559851377683301132772476497959931,4415934153946790885104264398671839157576375292,27098388731364037204317985048861693,25962752021862662169265993107381246,196734181541972067974628985725641661439]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1107757694035042298951253131749614344828970637970896380061426670198559354903600805340793439067569477518933833056035475084293519949238371073338168853217849283346966579703406869681497062418594859073717481590142705507085386437201633053607900424116121980675462271989685876604664464987940954270085509515479427842246385881462993595273401427221454490193156470392130354611273017931942838862416524422455308521968344785108908508050842519244945685054885556969054435029053418700656745421740727592584535573498158016048917909829075144365667075514483983771414193612181112248597820267957201367546358241025670983136879760700343366173782031907075433270835122162133627414730111304214108042124955145998771356264971751186793085964907345465148286050603781521004639342684755302519062316541479748411598055765986741663147157105932406211788035160209672995865108296867154475640228169145094446581141031071748943410666063972100141499227295877331079477263709373934775662898317908612408271781103560773636442018888101307333883157077905531112309448396112092066449788229449347062693567731572940520691771511634665519228832634110313422369930688340966973831345084072159507298001149094652791325962840186987034504883286049619403821350142604472119744421520619886395688633650299250842707177553967732013730079872917772558766524999926025197719562711113742404536594627913750395844274720503227600662140602399482057572987956050344451570986410353335618670118200598267394301357117873486155330216282319992666967437075534215883295402260981376566711439660298803922645788766254307180874717629743509133150577675405167772220956241184503491441086256069562838596688259260405139741087977607197664761148728429764091381216537161286807437222093947242603449202360364482714737877743572396190491542543348468023550764668471854533772246286489509231982171159518359825730788170569381350033093230248216368932765358964051916975754606238199037286449700755555576618702374726002671811851033186446154957907774348626343909065602826335520692403861036168435277276608042714077274724690390422261066991810408020387003248256720143651004083728769940869827481762147665316951500468399288519558201398196807597953951889558712475328973853631863367456524587338038709885961537392663453956430732485420752129678450932383039425770788389642097636586649951292612473626326911521593118464885710102433272618855731133607404868736489774828564245185128072947398645802071738095360075098562121554589065412994885255015748140856935518214034461734982402728240703409795045488095317843715572716374942332163436533248121734155204010290450848632342279456599796721593583302259897818375125995412278495399214574391912960775199411419332044563566068218658789718216636003150015809274768512179476458641635983769210471809104559597534690602643202965486284467289533675497174960598547983744414010225798822789936422326964135188303238897212988423611739113455445119729934330018431751705276576601027207163809512370040995280603671717830816087260096948039466745537548304643333889374106700190648254395222544885105662628504650838943196283286966986640007256096714955897550615234352711162103043412569918271713560557286954067978077246877001845220815386708521956003549051256335643360013888505259029762182434190452917239695166581200225816691698987159170732378075908537810510343079121301456387778079026824501404044603778746638543729502650070074419234733977085251398971758945795631129709611839592727009550457916906637)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [353595012795028115630153512276848647171,40891843652659379212262995627088975,15239654588789217505626519616382578084783115498756738836961005364492918850935891008608,3169243775968500065764688534626,25962742157029449853411226125114467,233962301555014424234150003593870056548,3169243775968500050368572726375,27098557094836157474870455781858409,356243407552692432836389369606797597803,25513157709174282682218376104739414928141933905928956340706415,87700090128047920674965011689042691874924402089080,8190643958062047284141995540730335477333029005323231403131,233962301564917944548541147577282632828,4549891071639085450359005602841166739734109309,28559851264043978941098753941576831,233962301555014424086594065402703125632,25962742157029449853411226125376641,244591987919674398055284643812219460738,244591987771101040273813874835413441667,25962742157029449979516414812232836,3307929331389984325761059298439,244591987919674398055266631612733234346,13070103765463135331502226614322835946057890073998031690924,265862475864987647722754664827483331759,26611551472500956498200073198607537,334986226591503298392764623382986366130,289791500535351403258168309819045747892,334986226591490000060616461312054795445,244591987919674398055284683396248673463,29856964820279139865489271227325624,233962301555033768375591555938642795705,29856964820278106415418404123221196,568964071289081647681716795039209162824839878691235677805729629133793773169299890270080812103690918927678,3027312792270768627988418544846853544942911,29856964820278696837386727805328705,60277657795739363828296666912530569962507509500407266603987413736614912274381318616769222203817344393240499035459,941986671073048572063879070445656477572422,1486422505706690100470352123051400514084168,2341300877963998888197227509835885907975497,40242766921589124326005875112582475,233962301555048275485372872900047576396,5003421929949126512400920768765613142751863276523754479605874871298263643758835003504607969131619144714207663119489146202,38633489352895717267326606026323829146964545423447261678034144243245809407051985839824969827132159686221441899867,334985983202591685039833437221043314012,334986226631124635565997719190605929821,312791155741088583963230965971096682135833159485308899398045241405494062988212260311022633399196108791400124370754910,312791155741088583963230965971096682135833159485308899397040856034096993738863629870213601741956567891333027337444703,38182514128550852534574092525768637956034321226233996508550444507506599485865754432468164656523794656686424300896,312791155741088583963230965971096682135833159485308899398045241405494062988212254993867221726580762540071831937850721,38182514128550852534574092525768637956034321226233996508427838871349730681012962484811420298262543430641009139042,38182514128550852534574092525768637956034321226233996508771123865391287481469356404377809178669745185101510188387,4660951431707867741036876529024491937992470852811767151949600081224522397640302265745714591494323546829725028,204451227295577830261675046226688128342639335613652802658599809619701079417053513680084271123588548278525932702054543391182658917,38182514128550852534574092525768637956034321226233996508427838871349730681013626693141308806391182603922488532326,312791155741088583963230965971096682135833159485308899398045241405494062988212259646814313414208589943501779414130023,22478465324016283362044947261187450578185816062370702296169900993139547696118930970379801512107913862537298224093646465113450,4660951431707867741036876529024491937992470852811767151907695174725308921022090147071706579377751883623013739,38182514128550852534574092525768637956034321226233996508550444507506599485865755162714143386644194572666742611308,312791155741088583963230965971096682135833159485308899397040856034096993738863634522511586986742943087723387004493165,312791155741088583963230965971096682135833159485308899398045241405494062988212259646408635506738172339496594230582638,38182514128550852534574092525768637956034321226233996508550444507506599485865753783431057339670341090373577842031,312791155741088583963230965971096682135833159485308899397040856034096993738847296316601396695708997708574198356614514,38182514128550852534574092525768637956034321226233996508427838871349730681012962484791608419864501419684577516915,312791155741088583963230965971096682135833159485308899397040856034096993738858185352342866724121974056782756321533300,38182514128550852534574092525768637956034321226233996508550444507506599485865754189079249411080400062038365281653,38182514128550852534574092525768637956034321226233996508550444507506599485865754351338526241621965055720482250102,26444801136757774955756439109384076817156244063813752421889820597593825456816453267893046281326468884264001661749524323999095,38182514128550852534574092525768637956034321226233996508771123865391287481469357134623787909085293006263597243768,2743953286623081465093377351219171213157448249801111120137927367326604943373848322894244638383543864026209761081472163193,312791155741088583963230965971096682135833159485308899398045241405494062988212260311022633399194780589798019458768250,38182514128550852534574092525768637956034321226233996508550444507506599485865754189099061289478315985399370063227,312791155741088583963230965971096682135833159485308899398045241405494062988212268951572543185448913435364601083567484,312791155741088583963230965971096682135833159485308899397844374149961689203769515049479988073880833417177275266342269,2955837852689190050628869331760890792552013443739382293632898342643454127349468987110064927811251674798251437603584330329596530630014,2040869038460854078043014711737273253324354185681783940118683195161311891260682955694309908949283579885734869393734247563024765394303,16718799163071316607328376518551742491233109489105174037452252734761467021435439711006663099591356246666397891629187200716198349958651265,200727545010089185166370624409654500738,4660951431707867741036876529024491937992470852811767151907695174725308921022901443453434204205626961090944388,40242806545342526425341584798555525,3061330624213527457998548216912280944598923472399383727631026779433563561388760847665000431246879587269257834081363809218948629634447,4660951431707867741036877743400065287132706891798403133991487207097252571846077631976962047839125489831746960,38182514128550852534574092525768637956034321226233996508550444507506599485865754189108964809792599027598563057041,312791155741088583963230965971096682135833159485308899398045339491201566002795378705209624890138887644419770858708370,101247837283406997116098532034014984112240170551460898484723107,20991079307324637994295026981971827473611325486820761264189537811480872407875749585845655322843688834653015134919450779819498,95714720279816133356530612111036390891,1520651542882464914116327461320234053178423659872132589,2955837852689190050628869331760890792552013443739382293632898894810151436946429750732784214234555019881732862026700395805264794721775,4660951431708335041171382557854309539775217006581725700762167212658619968687031508368641247484559793565310448,36348583891762914732481499831770610,5003421929949126512402561373695415767420753124171984196951526917763009549750040162429323916752419344978060177738018430451,48102813046639812374917599498774646812591971072495202719237226792154366143268203823599818380194823832266088750581,25962603507745049926866827702443511,233962301535207383162880075824964312568,4716002118273402929695704801481237415723487463245592787329248006850637039111364937190784848265812747990703609,297767599320549960002806853801306004987,334986307721145343909444280301251206652,55660427912431713498867166108852755486034191114555676618165336359209278975]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 46293117185035012506391422598313548976170161124795175133469915917488354697266121336171243109633099363853868062595804176383177512784230842520080777971556813255295488789388936639038493633047021661941794933843352146239907588468927240747721689208176862836440539149578098870684792627382352810155374232063950655239323296464806289447063602247392227522116313908638324099584163373982366909256767495967011009115951170199377671062570990118226398698706237788190810290129434407309873693915067953828002542560149594411384852118674603852329489322979924129925385471207993804256593830254855612910058381689018860924997243624719123422844439266370751416089257421871750127289618494549638116913976818945762365946940503293313356379110704479057488494109865068100019689314477304520345427409788529352719026843675863269698329954576238186449131914827683575365698582153483816006562992732887781189973854501211247029140227173580862150770568759792252174941449360120389378927603804197366782152370272556687276313166721120506162945790477795150886238404373862975468815513445868320157211948459815974403202078905109767620792036992472311687338790451089051259330188236188466802521220757463954918846527781309838555124522171096221617279720878731783097802793665923394446710702185936084856330178353375279025503480410710963352845649222083387294419602104694223381540372011198561314868049945396392260838597937180015713531563744865794547621245718654092936033203319528181920650014710452867052656332931706985442440486575762594580423873928135718546503899760149322441071741809500924040651269834845666522924658172396716379745594380045072859078550560384879647127167793326009454526049267660924112363783971711150559123282476130951553824366140852419465937368973084105522949022751889140155306111888758184999786239095835063542077927613929619236291648294452978648959185310476773832886395296682875488357530518304512585386072724043286110552347217626816104812832503140497473960767196264165795137401174733583520904648754644564130251923123266386039375087547798552265701058495740567962901344329105879692941919395523564909111984551988999410400426052786983527947089866525895798415657611716621312580771134562480337022798021974902910994869423717583627529250360412161057396192200657656980656814435645823603819402780498161387128765144552671607643900241141219675250682751347331514361849297009653432738007694228150148617835986364030211508729870435275168108377194768924389820237177280735840592836272077979927322988981889767283089252427105046742657939033727301608754654483050621955861860177176484618152844577088112813446652850420472066252876594622713960676560396467053290057255484280379915290279936815641746754205356284411813756319663947301919954345577414167066186014654712589740659184071679249855277490817089811662670951402847339263170806980970189652437721704588206045553600927503921344770604900273341417015732589087252819383019783141918953083993075139907140651297532197788666457298301452519675125637023094563327654525164198682305822951584019192700477176144361858478164076058438198106599110431473053205695425530255248651528912675647387922996332666690409209722414775223763093402340128088197059736345236323425836353093853391482393013052684389429015449938623040106036672478924877059749433311092372951334)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [40891873363220765035453339414568598,568963797815901823857040591921935051024492932012686206420404923048788667230380707783243021554644181687959,980516218044207988565208047256,4660951431707867741036876529024491937992470852811767151949600081224522397640302295456275534343434747756256923,568963797815942566069265780735515902107848880887857064589081694381607654309946118766251071895377824292508,360836163646600863852777615875273583879859037994113930660079878025996067000907661196973231592579791869835874605592026702422318752,360836164806599620513729108941175985630572449102460669123972649124510702820855130173223931089572511362043121220499444426078265028,4529336991394108107160165416644567982161862213312263921914733855086464860775716753950969739313637951815246897875135864519,38182514128550852534574092525768637956034321226233996508550444507506599485865754432468164654900319037618282143433,4660951431708468499618915389604942053641235762138304793168318461602172308783438669599259565000357903742377674,1595389806252153703421801825166832420255186735115378379,312791155741088583963230965971096682135833159485308899398045241405494062988212260311590540868097027235545763232718546,7358112523893965311071370472721016841126404961729013923291765687803820184001773239726612587710239876787052249,2743953286623081465093377351219171213157448249801111120137927367203999307582488748190885700216774676002901727386502536922,334955235183481624156906414943746485981133819555799697282461836816894446726378021019395227077243002441760462352785115,29857420399139886651762124353085148,22478465324016283362044947261187450578185816062370702296169900992135162327715747825179737650342419514576792916336612330282717,33055360824660260945275592190879966245741132729828317589777592552853215743420849889670245665897445183662488994442342136127198,22478465324016283362044947261187450578185816062370702296169900992135162327715747825179737650342419508530835580632565331107551,22478465324016283362044947261187450578185816062370702296169900992135162327715747825179737650342419514576792916341011450535648,2743953286623081465093377351219171213157448249801111120137927367203999307582488748190885862515676467543805720754917580513,40888090232358596698841115105437803464493874457495080234675517189562310385957055062594044369112761332459217460962,2743953286623081465093377351219171213157448249801111120137927367203999307582488748190885862515676466805773815025542209251,334955235183481624156906414943746485981133819555799697282461836816894446681760195072851541110185609611409954053398244,334955235183481624156906414943746485981133819555799697282461836816894446681760195072770411471771740835521306564861669,334955235183481624156906414943746485981133819555799697282461836816894446681760195072770411471771740835505910717718246,2743953286623081465093377351219171213157448249801111120137927367203999307216979518036799824774646558861042446909959151335,3307908781126934531351048036072,4035078225666535759921336937363277129607071866434120799533396523990095462226487979432175051162012896937155834019345178346,2743953286623081465093377351219171213157448249801111120137927367326604943373892940720190614270985578923010037120806002412,334955235183481624156906414943746485981133819555799697282461836831860955001690469103301347458928694339136933725314797,140904982957844818854110675392664805102,200727545010089185018760643022959124208,2902226445225141219890847484203449003908849,216637298318512677187925653083439601781549832329798040637489887136509424834642217547823180225836064274966621198645296686147149554,352713108083674427860940265836756171326394794350455507697780741925638730476769493799894931461751735993006255187460382728661343987,204452714701770815012043950125779599399121960970550085184229618173562431105192794387961629821162926119309970848051771114032045812,360820050377098394852156900849718114325196953581467565140734660967218521404964475965584081296997121353430146120624818539028651765,360820050377098394852156900849718114325196953581467565140734728370379814080374725431248067577508667426606433948993386152475074294,5516497791230301218431796682489,45615424234137910729787792283437562054530336268383313164762897338518823195269868485239242639052849074377150207329956622606074,30411318517638058633253197546858687003319772864606737198213982509990213681171580444277201527729632222293682377165236454137595,184143587934341393301872207963647595136498205182940793210223828950609720127865540071891256688749849714342612922986846299160157948,3712296990905672186214347040720300666031087910351604590459852581481802126288596827914513146968171507418006365618221195007,568963797815901823857040740146665445749845515606796921771100654999719182447349798570090270486391209172736,4446986516095776685716294180611,40891873363220765341768491141439239,691526884263385011609042752215977612812045,37105327241639814133562285858866010359558232413093596914973158137955259471732210539346173608097726970563935028558986909687568,625545331550389955686403243880735148345210173708600195923657358899871883247003504845573304308210895125829269621677875,67492380610020579504373151307081670301999196459893330685027862216342282592883735450060114088384070351972078821364,66264523978577868529653,9991425385798032206727977292085947829565300726,12588402418931271464811014497070881066482908254062487025584381780036858503544898573935630956250977302587027616116605075307694893207294982218353582079]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 75277973434507402511872153863065841219942348188116098185963886442911090550838498701219119809727219041194554127566997667991619249086977903648116490123065178247496410131993665559097344304460198576904965220885247435425407848950580585351648650925658375326197495521481057561580579717277150694268713366452821137806956546546796091129301215913718283619690436707308574444438998769903663788791311379759706323037952758973772835525930714333943293766907082033267376997608411512674042134641255704970001115397799430187238332590324321641723069515970228077315357645733259294694704332448714193365917304341020571351632759488229389133841134116473731499458963345350052434606536036897048608106206560355461755577824481224395696119556379666608463512899024744412972056397318191226048164053021973345590140069772805714591051673970696562628257112129490548005793566553999374671233625686807056550583705111448168482560560134225574692335836629707688516919647625343463109983193796667155503916012042123605502360170633030534349775768732233562091839691966744854057649537920194270426417385680724235297973581653194708959071641490729470193328671160121025461428965267321882472530722911178697830527923599266461703849671638883714472815765443350875638548349416373222822964486464516301948947772686271561670274959500543291461020282331246011407621289738309278313335301399328615877031888591226220030922025103559528798796005101370494829639918382325799051170270508317505890401075829999857386621243358479199244050054169920416585231938574482656631945456171149228056459903134011826573940101747897975543115404513972202136655230574526934942377339193326139241673101114292145820320020770562576923977100852388904405352654127430614938961938527698231623652917899726177062505279425012430344242931902844231392269853436662717526747965897484323956986329290857190907208781672949004643182060856587712435486474791836523958217471743478994622234154863964182218977000666532681121430632182886348105078236783965537092889563228410285200635094570708500407101667630448521157065904855717557522332400073013672768657203532147856364409265132924482184238405838966308800619848751986534478029049995462111438004181200711128109991728495892694201621636085659137169267172280869671567541734485274245617620003818289963533991556113222857986391960846456259862596419938407356638065183595757359808068718568097670337199397663555109909103125056073786694430871872337971621075786305956257629430656608779634002051065685067648750140738177912124159286810268896698729548496504384361709697387677033671374044156953143270921707071582052524803718941918789700493281219120131063467743436828982022533536336833969799999395348051639564536781149593207114399662471418093262230899881807004506044709081704057923596518503793171044164441812169845399681067670710015776929820848997531340490170497524737403649862389290737564806818226337451205829051892007014995347161975007805068402116693949294274884182426931395185434731512088513247360745142562359292370908337029544844096513652085094601845828384130314487006354281228111711304)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1921983935365441807634401953642822892626012,38182514128550852534574092525768637956034321226233996508550444507506599485865754351417759240577377614779107090525,181448059867780376586045707848983355487,1921983935365441814892974800071802889543781,2743953286623081465093377351300658620453929857512932664030488570831465039273960788202300006216976887738112071375620514016,1921983935365441807631302846595244159508706,1005714842826434664493399132893706415623414463697274486497459742643167320567905856980722257451423077867751,38182514128550852534574092525768637956034321226233996508550444507506599485865754432567204695812625394963813867752,454392566466302389269127255247306815327781779219398082494680101198514290846228940685244751377760877361205762060296426,454392566466302389269127255247306815327781779219398082494680101198514290846228940685244741474240563078163562867302639,238974214209679773093339871273117756264025403206730134662569738611039488674934836385811087520080587579591829773342893892664664309,5376877839067591188144350288439893482325360745103864828647373289257229372872526365473467582363554360965343167557060894973,2562385147830997679826788073235224020056745242503650503860558692631322572709172269310363376686655847094833953236534272254,1005714842826434664493399132875612576463902088944350057420084818572264657439157791935792075572795681120668,67492380610020580105131733344727934464315394494655727455055892409771528918977696287755261732017034472469781651870,8238966056152164545431610702446059143050125772557764111382371996667044103649871229060704610380694703730434539,67493609931998531956196126726899960452584796955286453869056687538548598029176601616024339588932249971161502425596,80121723549637151234311393728380310736982333234133165193678491992903604327166157437744931023654850332814332764671]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 17266804009510530664331623871749077809705144236641528915694359428780352884578282951428470026208884549080206294582235989252927621329829881914520626775249510833018424580667895278304770931350324845292586904393252238597364384776552130905531398909761899672469846216502651063993398546246134185983557112096603376752131504173178823637761490626158110684743660529232398192481630120154208927606183602548314511322910176571374297659633961605900113543039709697882287939699293859736730881360899745516593787270253221263963846214511058081284237167181590463428733385141158068110325648883797710617588506830906188844818550402974558479653690328256547001887422632819812058571508633120068151758353058690339446178241477079286135669856224225983356236293462665789673703215385150160544349706123513257726578758562714856331065883380131569571247898408260091660297542776231289007335482813177931795535657401716442964497092339520421995636737854113940402850562923381836568782831703561598158589486307884016066302560278637820795559023484375709250091760377191337630674543007754362680233529724403829309999219474850591234916079799184215451251737427436524458603119697852669307632621294446536253724818194154454597901433719747949231310041918784328638936324777800004274605625128145398223158684980389615362652462677248417909374700962758418289813902325239397856380033558111448123243793474052070695161965658580706518980120194387461832105218933864189544690297636343565838770273889500585792012416489944950114379079124666220937144077787520828598845096845458092856101586643426071532787130785703926946440293263194322932249607884704407705639684650346698105789900978933860709689056140976744379441103483479036265955988550236771692295484048324900717364315719059241387090911165500980709770830558383404738776762232194411597004822700817582445316222645190616053291170906760742777698423451751881275701570786202519184879935367444762547182966542783449721733391160693080779329810011589087422358910616287627033021511944605785995131723054426002621035448144780613707373897764706279604498122479390544473313592394203398336446209092768848660241117799271429180883525283379304672261681162190536908796502636740785391596003898102965361671318831442550414066709580591279207461536198692553531030945272510355817980175008704570852298267650600507843118401400433539974892845499297779818154665891992995217126040270672658325014164818380455199503796350317572955357694973802800004137032387680882093041103060463311461585714460707382451272907059052764466604703261876602646531241582436615189268441459587813341369535783279434347436508485488648931243985525542920607139160808719920939764207488640605680502872430619466019284705217552122648237506679208007062664168620000290659045414398677764820086524557535434944985622294120557914555918563347884638642829856071504465993665554819416860151194520868387869)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [343611360027686931152521571837562430138,48253119771937337701502526256969164382344014930871571349213581676287317888716467141306107948361679027366558540594,4716002118273402986734204837197714956327410973885899135880818884801385045981358306345774794373007438847779635,620619780107341599813061331961233035753829700331406112192185096654858223825792343068249310971218216808689605885928244,5084117238639342385668598431430495101455185202513816563653421568383040431333606683144639619053320180943684183853386277685,24957425206979715608114629666343765666826090773150976887036109571512188867904143683272706699582873852942407300952540441584439,45615424231674984637315874580398616656797682942903536186000280497609658121698649634722977794678665377744873221938251890271040,719027515827675725542046520962851708864331465298314916952886213648899297928097190927039756434029970301798,2582562669242649678239882403050478834442684020578135665170846229469859195897043009056729171855785383429899438862408721255,2582562669242649678239882403050477839553370177878298335138377312185550255247963670097086494574939614049903496642888311656,38182514128554680323515763366410125886787684908527550559212238330650881532969388684400031096636142306413208773481,315254232085284384550766894903622783141186827104001243318518370088895450522187026530936144668695534424919952135922538,2562387610757402098912967160885232845960602528201338445976042404631340249398112745779762718515120612450285437955847857003,315254232085284384550766894903622904595046964393706524853207008409927626559940966054416403716504128251345040767558508,38182550829014213366999732865173114036392850069549727339293835597982919717318487075425306857008600370522869572461,38182550829014212899740340572583707779019615345343357531877168812406844295751041019514896950826658692835324306286,5003421929949126512400920768765613143176696114905042513848886318184218952143117141803947272471778179493192366023080256372,719027515827675725542046520962851708864331465298314916952885589217132740033798473197967609123237626225528,5890273409660319543640445099987066335079152285306380868288239631739756850256691278424436122245210071814480884,217314219630553891753252414358865159326334118725153464606037367502870416364868200365948173977324953374228983470071985587871654911]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 15078476285557574519065589306810296503014488265681813659052414153094489164241541024762260906351739126278334806104589143921427720724272021526772162390963838444671989186567596110792751405079582068745946459778203854415848773056498811386376918251147811506551403686651776938753020639498765573278948163121303620063493370493216690710762049039120206371748330260945828421812659894890359165544445103641310185215135190402902277022274965875282525341094170216657047146113421901722272860729745231972213847690659918567313088616754880099260364992921647749857965986478482763082789102043581740245568710982020475632568277819298801502482512730338937444871573805697740884736845597557975742252208379174184251276663796856133751350118042043400013996599365922296153201220917602519531080445391934413961379445718036093327881317829237145664273742635161827141782693869943157258497084263769795607927606950886573857586032969851963903818984131644077315640907482812633053946740046560597064424782667372203373773657678105952260183944203237680037781340695140197363227446500983700812355274761469626875796846369634693303683487915492255906318343394968375654811397872322454107070071422270896657372740100192543263258858583695084494794225122497548076616378189399855830743179744942022220490016621521036925876856384224751003725284071482927721031153201242662997265814729905983642547288998899287027458588781502093850701649693977219164999885139242611142942590678229577462891404909480067757899396309313207195367104937799522559434561841632449645611106140408045702500329275737916299243332335973719618464780302414902216190307817314343898176388705260821921490637382229626990911861272983444458416760453576518127661811088610205872053506923851780188147094608579148320015812529541307721373674663829341630598353744943986293614801291004798663745811838393185540567839031456423027875475001351689753240101699615431317878075599137013422989693738129407192403480055463229397729085923785794671706190963522448460245614598769745906077283761935383377679638787938131564307891652384205144161736823517800309628578913722326435816589007861406163395406883725216343601169599562231009741009932132774627926911669178616870027393822615362583837358206037108348870358976761009577014264908809926174543225082862356333480436029789059093732320491086262329933829420352470594400458784549790833912037816961469809218869023896828085596135118192222613356466139155033911553307299359478539250884190457426449718571834798161635905160542883344332254382074787006136982721744497655519286354497837717550549505601786541243469290143824549163445660492375610439587785361771951036506964862357794068801925051402669939851386486193149037340461525979868719820944613142302232349611097682151209404008535074676039304048524157712246021693804189279296037028327237534485327031828188384707979037503039693691754466811327261470684743284)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [45615424231674984582240550549626814344482343020220085505539216202437810154010819199599473208778098216538014848258312801199119,38182514128550852534574092525768637956034321226233996508550444507506599485865755162733950427272760657064860165142,5124467356060794516985476131077051820262216808983150171247653797007691564167857784909117035667501713536770409777208599575,5084117238639342385668598431426421029502516230341279672276602812060937494546274810643367338154611418344157510441019483166,38182514128550852534574092525768637956034321226233996508550444507506599485865753702301418924768511489405756744737,289791906777763158809924283651164087512,4660951431707867741036877500507168209227067134808796436727175667975523458179829506712208547464038316805039324,334985658634514376574805911455626175793,312791155741088583963230965971096682135833159485308899398045241405497351545334896832366433317216144876436464852903219,312791155741088583963230965971096682135833159485308899398045241405497351545334896832366413510175516310352066466915636,41979636580850028683162940884477869626731153292076949849326577259388050647862483707154559578441553793308586098180886433473845,568963797815901823857465839770020336560602782961232340090677047195949882379371504771755610329090715919670,4660951431708401750024043286353418888637987558987380410553992453410495155965345378121077397040181724022154552,568963797815967010500981794568551123456109793425789682209805685616615287995338371341848231935852025062713,312791155741088583963230965971096682135833159485308899398045241405497351545334896832366433345022029275604667603199290,5124464892984450359262736863552051823701997852269196101357321040987115397539354459032371889873333400742749004750978655547,312791155741088583963230965971096682135833159485308899399853046705285427048196973647406086963690193758664448278635836,2562385147830997679826788073235224020056745243408717953267762064065950497429997032659526673471758646806767272029650527549,38182514128550852534574092525768637956034321226233996508427838871349730681019608868258488283961461982689411310910,5406898473400205948176043997347277208559957336895672038888593081842596250426249272500853701023394108238433671900385355071,651402597448274785330522455748024884353180474136108149226028653177808437765744269235313237093281734591337799285318976,656327848222824095232057335760542836078815441544916330059522189853339152987181420561740020375142349046438627784107329,79967838809715181610922072236012371600025231896083286724993759674466456329235722903560285631591468351367984293187,2562385147830997679826788073235224020056745242503650503865495809395514219489236475744866028253369486737789133779181348164,5124467356060794516985476131077055800730127873025822918294758348191685575266527588037787263490056472564556601497177138502,568963797815901823857040695682503178620426472955538681429196455467931761834195207674990812355694652663111,4660951431707867741036876529024491937992470852811767151907695174725308921022901463260474832663624968420042056,41979636580850028683162940884477869626233830055667163207171195011241229807762027556357211861001089816415426601168353057940809,4660951431707867741036876529024491937992470852811767151922661683045282753189023407695435289887403209977341258,38182514128550852534574092525768637956034321226233996508550444507507000915614876817315074771192138309789080986955,2562385147831254558394295365612596322541327322689076302487123540666941215480302887861971659891014076734173344528177669452,655096535529186767756673615757413348147406699692714288142761037026940861459574545317811851860117313366128163163317581,38182514128550852534574092525768637956034321239720552463349134684591747782081321368439101638209625108284698633550,655096535529186767756673615757413348147406699692714284851148879253229210249164378234500339975005442407260190824047951,5003421929949126512402561373695415767420879105965074396972147762994699002193784520172640133686094274829460787223066682704,2562385147830997679826788073235224020056745242503650503860558692631322572709172329207371844662626343984647951598785504593,20991059131031532993141047895942955172304857026589904927625696812245407895258001930776529165011198523476389425827602801730898,22478465324016283362044947261187450578185816062370702296169900992135162327715747825179748950159736107932842285642637008545109,26775329121152899255232396763400462337070446405295893031532144995431944701702548561564429085608036642821951646706428796839254,5084119701715686570271008768652115244938594329752738868695110123746930948129698369677624316489547058348770807713089299799,373681555305881473697714590102542863097773158849221679889694130898358970422163803377488137671365207931617792623910872057844442456,610769278558242982470648637315592909645845915217436525371038576965150865031278047529454543142801447435267152912950617,568963797815934417925360442791170828325095243375212858715507030636605109748148701241052018548553090704730,373681720600136875846848307844367239920087189755016644881992062998548739866600458652889497166759797857087659407078959848261526875,5124467356060794516987663682187239944183373971311407681756181704491071339145349974236443179694128661105234578209291478364,43053832352612771004423311223707449192844911723291318056416613350938455605389971237293371567053449103747124513631182184883549,4660951431707867741036876529024491937992470852811767151907695174725308921022901443453434204097540570034054494,38182514128550852534574092525768637956034321239720552463349134684591747782081321368458908678838191192683084621151,20991059131031532993141047895942955172304857026589904927666140024661319286088703076044126145170939343375976550629198832706912,171958756401410318279811464363564688771521388761824501167109708285914381477953551816921326919771900573509812183886572586920944993,312791155741088583963230965971096682135833159485308899397040856034096993738912639836863280516220805246463418755556706,660021786303736077658208495769931299873041667101522465684642415928759925470536193352392781829979059574345373688374627,171958756401410318279811464363564688771521388761824501167441032565293485965769320114601512988275530427236094639464893083199579492,620619780107341602273718397340628813156412255895519399890812687223684635819822749916962620632270233442743410025932133,38182514128550852534574092525768637956034321226233996508550444507507000921061388773482200405806948037650504852838,360820050377098394852156900849718114325196953581467565140734728370379814301066058130047646837469060339471871860278163101838320999,38182514128550852534574092525768637956034321226233996508427838871349730681019609192697813779873924428251887936872,4660951431707867741036876529024491937992470852811767151907695174725308921022901443453434204007448786008909161,2562385147830997679826788073235224020056745242503650503865495608479164951915124936218395490928715333782008971938301584746,22478465324016283362044947261187450578185816062370702296169900994947475601546086434557038170013201410194207013565749480498539,41649108596454904383660103832798124012465133556464434243992433672002094683340006494753062362503836231914343576299937365861740,646477346673725475428987575735506932627545506727299968392535116502277722544307117908886453811421120262346557788104045,41649088418933493080300361955175010883604147433222938964109321331758428554924361557521084286531028398917579294921998142121326,38182514128554680323515763366410125879549354115013569127247592092092240515430919716579051457945762525680549078383,38182514128550852534574102473994065478010493416432106769913284652882387034912829698501100015479538909309728564592,4660951431707867741036876529024491937992470852811767151907695174725308921022901463262893274760794172060444018,5568289090780637735029538945678956837498696289670301212931054381224920295387248000038445224087227478568370503315565421940,826535263452210327648803750430137034214170449165578094628085066063394749850446198576249728800272888735093,38182514128550852534574092525768637956034321226233996508550444507506599485865754432497880053612644099568926041463,2183421827551878559350488968792860846892413,2750798387519822348006344034838774441284834219784693166321951758596934791208365519497179513797253072233195333239774149444824993998206,312791155741088583963230965971096682135833159485308899398045241405494062988212266293116521900219193334592059962664320,23487484783074155775568954479508784717401394660505823473823630214630981660842438997029006608844191467251808995257773688704142179242714498,656349943366491283743351058334929598010821914733271378232100996925918335484597717508740702651226653553930088336172424,493794572662696873403054247443744329030802541319915770585824112963086220641412805839509136706980966520195541454923146,29171657008017550426433089755019257356448413477384049641426970045292906332389506394752330019541087351024393282878767737447819,60277657795739363828296666912530569962507509406035933129924701369022001858351919058308822344607671550853590918585,40242836246231324289216501672093114,493794572662696868481406295357398108162514617435610011210724004105428081040433220507365866326520062513814854499935683,4045165139252812746599680371486313915456401547708386215529211114218151906489052426353186571548105623686948312719028233694,493794572662696868481406295347450429132861518600291470711478356079893628030394960369939734219115632268069783361136104,1548829185226315125541027406389795859673658800828715938685598466797654276601535697259415049546615660981112742289921322817302095669150151610574335]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 372727585760338700752160331348276120259640387267252460121442232370151894252315835211448113321896668932870921422422824560949828250992394737858860151430866629889278326881703637664216353147368298134250641091363781055928100101763313067928520615238636605539440621306614452808284059428404518203063024535699551886892167488609112588528986375752866264178028937242117954122989696195556628749484127540909801352622279923219962943153705027085740131963828477417740025699768651547591637330918918001196893316862091638666224026110723301052482219931841478324192556734910995651421926472399957723250494828390995919309654734319610160727143021949426214474371101424516770934298387113002306657701999172186743921625155071601415263848982516904934399068473599072354156110162311936554457568282146517277468952725113914813890498335141217901688910353062248815112779045039365386372570620034685270004259908144043324670216938670299181660835413280286665341175585813970258918679502367603949477989759042063191368238804447216560521503607297061311927681258177852825658160673778007179008105548175719346983493639494558635011260386646752422428886465563145476470901046351493360030188871528788414696141206052790693079541759785941480870517889645160518437983359991270504537419252808075409197716455904198060659393647825057614355971833766104638478471041506906800864583276177231812123028520965817970747076404938920612329183257596691137962418586608365658159157148970221144814966697021100495486280963125597894205673291797855830679391903073851642916552651733972309400491491370936276133456136074695286278107918778284880307193597523442245748836954894934244919717490673355163262527867911022501325495404988121231071353141024735864174659843093914383235277683699780030205664127563539939753366317298227671947772845790683887967476118196503241908721687820031480182353238858105235813487825470258660015777384745831373503362967730588832399638363210720774515696473423908634314327502631745441444646922931299348495538324499613774879734985060928946753943678154856382186366789727012963092443855439405722046565794255811700851513356039304397259077879318473537519953951955440024723785419013287776716124507540620860699680704950190620108400294654075509317986576863583289594300494237031803608392683960733590884854813560341227741468592751234360755525079044820738071592654650743427517810449799181560625221902556302664382243361656817770367427964036826622602551131504459557071988687130726038546998158732559901212457871513208567693925562469848157862551790548651995392446077909158394783678388033015580637003473554648383080636498721587405846793979963062765329991390042499303194126068957853198024679523372473159284665111654416871452252974998747786239232124282358818855044756234551900972122119158813602105936988218113270187784698059919694122140061744398644827118388130627847240213144637944280196609648679430018839058040943071257137043470487524290309612935630260552562426129715057392505585575656818813516575131539204959735876174611973741118103557771060536603744377424427213858034388818254572179369831982185353063525701496032780014537733618381960393550009972630977682080498724451491272124363416736241086343515159760088156439871139473126628901811645924294296621638762586198892)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [55467842586218553377579010650306007730442111545871693833775333183785872859504233303134171821389041125550201087636,2562385147830997679826788073235224020056745242503650503868786617593834305686305139340319228323162635031048546050679875225,4660951431707867741036876529024491937992470852811767151922661683045288197706894142710850703881122118000289668,454392566466302389269127255247306815327781779219398082494680101198514290846228940685244741474240563078163562867304326,109644420801013191209306872974649322645759656381480332000107997716581553921900799417533912180781590407,368943271415848373889560978916388337131052060673632324303028412120844974089983206726898161377165933948424870958903172829011879819,5009569941120132083181889876079904544145447781859132771164665125876039285876853572422809378269684442836608991,336186547877118951632290134946875973912542559972384575882442305943844855980043404053500300592188780341546881967564773,336186547877118951632290134946875973912542559972384575882442428549478820462571443783060526191682749186026508050868198,2754040200209358451771720785566300359548939669191189766187417456062160020966110772803667483020831619746766101998775412725,7542976855140009665050699805880030324060683779340972062004223032104491334474476986235575019630647156474844675386321230103432969780228992567326386175]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 27636156076299946978424342998337173538162813885860224049294230596805140473921341271938157180028499156427700416206227129268107520801795113776418798636635097226090198288267243389810600366325712902564930134287090035540180372888346225499602776893588511925222411968979832495853766807817221224489141405750034443859629125360479931948122352942682332702185089096951398810773447587330098755325860330104163951487951235669766135920477173975425146626042631131543201842197694913889675591691901411759691838579532281493418401452178757227429895863281025936905660561259186918681220976108297715357797525431425580047246126476677822390114934503392579627934535338462696913296256851960520618671320841661176876149635199498480529655442244754734328110035320391219047078550151212059917355309095565046850161475336170823443116693294474445325266751869568404774439991897415349067193271552018568355034697574040494878489659267773519737405829160253997151868132670779887961183263617203265592494983010267582419974822721804523350030213366155466711469333231989081544877512171437457741164516305835590188996639503594614583658686201309145928205728947532020845920882504410719132957073359455694444804681325258720739914576306749096466649724940629212742524848862626833415101465391428309672476815239657770906707320851397775255309610488171091854608059003939382417990262058206562849028901612190957484939647482409939442826003203559387762267785612076794962965933539416554594807614339044254412253158151031608759907099715253655123761272675831572837342603487693609830438434490883876765175355760312886406511144756255558612176738767269443830454004002421206096152333815616666755237543661456667610598047090456251114273169275244020533171112798229106666247632745513299151147114497560453479201528388380205803402138567804796424357560137711754460828280298681723503014608019865629226763565507813730055254929476802931813426398082761677412101791268988381368061551433727470695064481406646279223693540695464014160324461782806678264235539496738563857764525710912392143216848016147920908185818006277171110708356212200344150172241103030402800058271788380691831798668919261143229989747657678384234115701807236681334507279539678459214730197386348700794574652724572252515520222157620466643290965869323080271271129920791891823479615524340917229746911838833969414540938131029598481841831621628131131961427731759125075857415827565254278869860893218222286244049109457173780693543738673164655496443528732036678978765483456159899266493539388902985755060720838683552439344448044906724297568452163229440847621561603560130327477651139139047202452104747820958285673971171673827414568200754241037620153839408168998952819135778385984678883165904295064085502657649691502060461285440807260170528601101693147152878789477273112899662821504914566260189715707804452440521278711676465573000775153312252946722852448)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [312791155741119941210241133505090567619632361114506980772890779404899707228060496192800667044751994165075078686025872,233962301555014425119827921705714100370,349989309384438961806928720442909193608648372045019665504356518686014174694013196624495863610508235221891790608996823364448397557,2562385147830997679826788073235224020056841585140840491841952805365425681162067123304495392099829758691707485818147940599,2562385147830997679826788073235224020056841585140840491841952805365425681162067123304495392099823712734371781771148765433,312791155741088583963230965971096682135844920061137755351800879561209189594978896887512356628230102254607165458327802,2562385147830997679826788073235224020056841585140840491841952805365425681162067123304495392099829758691707490217268193531,312791155741088583963230965971096682135844920061137755351800879561209189594978896887674655530021643158600533873371388,4660951431707867741036876529024491937992646099047925402995957129615676761951278777972205230707750079293401341,312791155741088583963230965971096682135844920061137755351801002166844980999171426192426410839133022362916899761793278,38182514128550852534574092525768637956035756843400604901342880805811668651730822373963910721219494904124435179775,38182514128550852534574092525768637956035756843400604901342880805811624033904875749148305249957888664968647256320,2562385147830997679826788073235224020056841585140840491841952805365425681162067123315795209416423114741076791842826201345,38182514128550852534574092525768637956035756843400604901342880805811624033904875749148305249957888649572800112898,38182514128550852534574092525768637956035756843400604901342895772319943964178906280084292406911392280595807709443,312791155741088583963231047458503978617452631882681647913004507026940881067018908301818356830441837464951154576304389,233962301891770384022761670716879841542,5084117238639342374469054234504995191401846006331855407938493634009959995141945887530708762161777040783200375562947373319,2562385147830997679826789241414254320898581614256956855937381747138618268231002795026492238548749884023613473440573532424,23222153288905313035865851982724317997992771330705518667865130886818868842856598089233080829242510889899972230786560196454669,20991059131031532993141047895942955172305646265474670376618684584924977282089409915180770809593560608508704376065258873268539,312791155741088583963230965971096682135844920061137755351800879561209189594978896889135078158004423420551748336593223,2562385147830997679826788073235224020056841585140840491841952805365422686910453701031009603584925370525480568459381287240,312791155741088583963230965971096682135833159485308899398045241405494062988212260311428311306666526197227134472268266,135891429498409334301776899700060779029997689552198881237217244993500989912293310496216070305058236925,38182514128550852534574092525768637956034321226233996508525924578852745264132020880132799748874725569009144670718,2562385147830997679826788073235224020056841585140840491841952805365425681162067123302501225498460997669795942631137716735]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 3734767903598739305721815157270238502041231412715701583736495765806527539345178659901332439399489295641082327441496780305358785081170811164274210683307903628519968979759804170279455418788915001098655881465968480175431963500128921185427985135844297672486107874458819096424051914504163421484958150444075720700793443957967430125518165431945306562427134331625538076201230869320066956886022570465152732404007163488819751399208690957949114331996379979026329170087084065273534077064667814375794222916254594566153241463586913092748355641637853877371934933982629163125032875066073983147204749075669117207277430153354279905936009719032494262423308557377178739590948318911617054470508397561156396689278544614819046718400855874055050719337358915846626856972553438362311003857516831144018367834744895060303654072165780237457428113453164403600749265544956270751512300303642931786053177746873561294351923683951864783487485204448658231093324208641420768957702804326487130487095673513171870032208311328427824159256031065204850141962473704547761972032254101851699731792262046937809119800277647825772466137546144680210537820553595555387251417538592994601393068651764923080615911198135851402140123312994616936501494008887922680351466559988003735122368057690136284305474027069488327098043730249027777848861603403917858936641273123808073478748945939756694013536670773224325138211773829040784397617376120069637358748258148448994559060776715771710059191271875836308758826479989182799872273568117664857857952021838787853162284134427338312459091406904330324821355142130908802516152289230216963439366116934437229718859062740494666625489791278229636309087976745044636141415592029225763859889275445128303234469377517279173730580809804455289398050504665480151555924293827146763287119641064305673157401404912997100286790497452040647323963770227398095759292947868996580392576594442076458369571155658294743737573827222559257380447913585192821043983772841582629422732691303318882402066758874842368740148680430822465175162698594297485364969887860534042324704417312805457377180071103068098074889851994754211461024317359084442110691573441817133705273562950286287218154887489134958290575304579326719766275727400210923465642920891606884262589298589545906465579369423822244542361659784552129545628347781486451163463619676552879647869729138642382030618789431121950111212397213671280870798389789512491519620062293279869120737185169499366813686772088435854965799675766256162011151451631197884887399057578388767085801326534346474912897000171209465669462903621559457233433569467809132776325026977974158311017427093308052520005932593822001098873530984311726416999610709088080277823266521807942737130908798040475623278022073710660040145890413623664272870287020203200534091739535531417959743258910350499620271774037147341327861371101833879017532722014620259780093049693744445011606068242264929360616729230589543904922242099310954099565369463218255350653323473085784013161586189370013503347732630197783695461868)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [312791155741119942577373009777636662891141298421957739483814886714184485487327209009400491511131086129970325881989645,38182514128550852534574102473569099247142403993931967369252599336028257929591155577231167525563777090480792250906,238297292897638559880828708529805221805645088904373418695649112117129247225261734128327738797258199439327676621379965643453999662,38182514128550852534574092525768637956035756843400604901342880805811624033904875830277943664564570345362878999098,568963797815958862357076456624206049673356155913145473341978605747726052440718962023107663015215873764110,3307929332865723851657823103764,3268310416200407090720854354747,4660951431707867741036876529024491937992646099047925402995957129615676761951278758160327570607542070411373454,568963797815901823857040658629034622679243937412823475654814106127926138669445149449586730929617274776478,312791155741088583963231047463478061032590573518290676688917293760743489539041022649510776804076097527232722853014474,826535263452210327648803750438279990704850963374289392181276497484923581566289495378111171864014474030028,460549129934489026646045855262954254984825487044791141928154597450458345685181673512846796078371108161224675394956238,30493768945598047624336920371084799436105222746969974890008294468649560955078720209661703075568760011490709183855468715551701,568963797815954788285123787652033512781979337156823370405191853705500940992872679455072453021739031571428,568963797815958862357076456624206049673356155913145473341978605747726052440718977739143318005395144944614,94535326080635137447062772408080232319081707049611575869443695199833925375898398168217626370658962907724125966839585680645081375491345198079]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 27909465357033144794839771789208377645383739459113302152506645630398627234440691465595860591372656529831677751152608113647167981501660311569533037518837716290308840306799677052887071447165299628897291554416113227456519605537503746880808337699394077406708783930305720073207282178713585104726442255382695927646683131153469960494287516264630871265168737697292571554907109594534765292199379779624085868441924621136297381215012350707159159836454687061157801757738710572011979885276750622090498854792514887167772135967735347634576259698579655896290657125238725758032650346886483900314906334046570218659023559339121315138111750758886425409654926957297593441870642866413771526296283038822988962178969172297890631088042186096709770098855605565962774561719815893319687136644141057659382608215036064499338750710699150397128428537925453664468959599812657262937006414833702534263861657440184606438081099517791494071455373821148848104178003670602615947610110841387745577469410546494410018310707660195867151929904590101733603273929008245035422741959935792633720536316057454988152328147617154456428261823521171236631959508810656204876141775749319118637741859364005099298497711791804262232135481811487175258549879933294029652968311718118287328290749106945615426183058433226170568299248654200471664316489178086366373572359110771675565945031589829436656669012199211785569906013059623954599823805315492076739359027004206430934295291497050613441527188089711363627688291299266332845587628974941108096055131328526055462162117407280923174077535093454536070052232307675262126521169155917749157607489826230516268880669502155015982612591738653710615577486283298040062786157252552135570410711276903592350712328286084547393868634006794561744472981318034080901669467366969956359181216245631891443455966535336525730608544943820493632922838705186014801514713286620181706536891831123879441356122678679123081335257226496863174539612453639639492480072923917098510808499875349559563799669570127543788488796244991364836238158882733069513761666584761083324412867639995828137316070605853432685426549185456078267599760331892192415430839001117944941458344449372856649680053495477294862407849489027498254694343031065769280250028957353596240542363803939548165144884983972868300400872268607942870908452276360424270419845158507204522006445353406576334860081092454525106015341269502540753213273430402670034597371023598113851488188584488836180295848333284973201298054408440561179459650980672239474614913853219146839774429584548788798188603513435554076267096054529239700772789964696035671913003663054553295442430366340275381901862787391582067961928357250250487097069275961165474071497567549887917899273708904862802394028220323882470766288334052164995605611102301153763092653124569055461722970442052468762992241941743152821594609644662934716359529353780351923024916078061506134574475760424300327788319392798342320614705949925324480812005728125644168797320945034844051401817226507419630681787673329217153487594849004685400678)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [8478221264718500135198840378551707432038657958058624266246070282659837032081265955314182501018732]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 109 s14 11264 (Replay.Compact.unpack 109 11264 317174937229621699165517416623959012549479436817050585937612749532769341415120014371254695570435134300629457288588156165070198213908401877567763856886740544894831633195846660757022657382503026314343894633427904112483711755372277216430512598135301906551882436718413827968044567831170641054896103535462161650065219628834840854394784147140595715282678288487504651053726088029929671919951488464990659026016664050684069746275565957755953147512231067591963180028761741098535984995802977793254632590052770012895686209296162540248552911126258479538112542497244082288607800404875108118212138296761939152407146392)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 33471151037807814762211042805847110223773873734984130501887405731839566151688 := by
  have h := step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))) 11372
  rw [show get s15 11372 = 33471151037807814762211042805847110223773873734984130501887405731839566151688 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 33471151037807814762211042805847110223773873734984130501887405731839566151688)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b36 : f 36 = true)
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
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 33471151037807814762211042805847110223773873734984130501887405731839566151688 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (33471151037807814762211042805847110223773873734984130501887405731839566151688 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=73 ∨ z.val=76 ∨ z.val=79 ∨ z.val=97 ∨ z.val=99 ∨ z.val=120 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=161 ∨ z.val=173 ∨ z.val=212 ∨ z.val=224 ∨ z.val=227 ∨ z.val=249 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b36,b38,b39,b48,b49,b60,b61,b63,b65,b76,b77,b80,b86,b106,b112,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have b36 : total t p u 36 = true := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact eq.mpr (j12.mpr trivial)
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

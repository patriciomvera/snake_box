import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^1004-1)/3)).log2 / 2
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
namespace Replay.Compact

def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)

def revLow : Nat → Nat → Nat → Nat
 | 0,_,acc => acc
 | n+1,v,acc => revLow n (v/2) (2*acc+v%2)
def heapKey (i : Nat) : Nat := 2^(i.log2) + revLow (i.log2) i 0

def runHeap : Nat → Replay.Store → Nat → Nat → Replay.Store
 | 0,s,_,_ => s
 | n+1,s,i,c =>
   let w := word i c
   let a := Replay.get s (heapKey (w%32768))
   let b := Replay.get s (heapKey ((w/32768)%32768))
   runHeap n (Replay.put 15 s (heapKey i) (Replay.combine a b)) (i+1) (tailCode c)

theorem runHeap_sound {f : Nat → Bool} (n : Nat) {s : Replay.Store} (h : Replay.Good f s) (i c : Nat) :
    Replay.Good f (runHeap n s i c) := by
  induction n generalizing s i c with
  | zero => exact h
  | succ n ih => exact ih (Replay.insert 15 h (heapKey i) (Replay.sound (h _) (h _))) _ _

def run (s : Replay.Store) (i c n k : Nat) : Nat := Replay.get (runHeap n s i c) (heapKey k)
theorem run_sound (f : Nat → Bool) (s : Replay.Store) (i c n k : Nat) (h : Replay.Claims f s) :
    Replay.Sat f (run s i c n k) :=
  (runHeap_sound n (Replay.init h) i c) (heapKey k)
end Replay.Compact

namespace ReplayFast

private theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
    ∃ j, m.testBit j = true ∧ m ^^^ (m &&& (m - 1)) = 2 ^ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · refine ⟨0, by simp [Nat.testBit_zero, hodd], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, hodd, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
        cases (m / 2).testBit k <;> simp
    · have heven : m % 2 = 0 := by omega
      have hk_pos : m / 2 ≠ 0 := by omega
      have hk_lt : m / 2 < m := by omega
      obtain ⟨j, hj_bit, hj_eq⟩ := ih (m / 2) hk_lt hk_pos
      refine ⟨j + 1, by simp [Nat.testBit_succ, hj_bit], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, heven, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 - 1 := by omega
        have hk_eq := congrArg (fun v => v.testBit k) hj_eq
        rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow] at hk_eq
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, hk_eq]
        simp

def evenMaskSmall (n : Nat) : Nat := (4 ^ n - 1) / 3

private theorem evenMaskSmall_succ (n : Nat) : evenMaskSmall (n + 1) = 1 + 4 * evenMaskSmall n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMaskSmall
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

private theorem evenMaskSmall_even (n : Nat) : ∀ k, (evenMaskSmall n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMaskSmall] at hk
  | succ n ih =>
    intro k hk
    rw [evenMaskSmall_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMaskSmall n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMaskSmall n) / 2 = 2 * evenMaskSmall n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMaskSmall n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMaskSmall n) / 2 / 2 = evenMaskSmall n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def evenMask : Nat → Nat
  | 0 => 0
  | n + 1 => evenMaskSmall 64 ||| (evenMask n <<< 128)

private theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true] at hk
    rcases hk with h1 | h2
    · exact evenMaskSmall_even 64 k h1
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      have := ih (k - 128) h2.2
      omega

private theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Replay.Sat f x) : Replay.Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Replay.Sat f x) (b : Replay.Sat f y) :
    Replay.Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact Replay.correct a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact Replay.correct b a (j / 2)
    · exact or_sound a

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Replay.Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Replay.Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def fromStore2 : Replay.Store → Store4
  | .tip v => .tip v
  | .fork (.tip v) (.tip w) => .node (.tip v) (.tip w) (.tip v) (.tip w)
  | .fork (.tip v) (.fork b d) => .node (.tip v) (fromStore2 b) (.tip v) (fromStore2 d)
  | .fork (.fork a c) (.tip w) => .node (fromStore2 a) (.tip w) (fromStore2 c) (.tip w)
  | .fork (.fork a c) (.fork b d) => .node (fromStore2 a) (fromStore2 b) (fromStore2 c) (fromStore2 d)

theorem get4_fromStore2 (s : Replay.Store) : ∀ i, get4 (fromStore2 s) i = Replay.get s i := by
  match s with
  | .tip v => intro i; rfl
  | .fork (.tip v) (.tip w) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    by_cases h0 : i % 4 = 0
    · have : i % 2 = 0 := by omega
      simp [h0, this]
    · by_cases h1 : i % 4 = 1
      · have : i % 2 = 1 := by omega
        simp [h1, this]
      · by_cases h2 : i % 4 = 2
        · have : i % 2 = 0 := by omega
          simp [h2, this]
        · have h3 : i % 4 = 3 := by omega
          have : i % 2 = 1 := by omega
          simp [h3, this]
  | .fork (.tip v) (.fork b d) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have ihb := get4_fromStore2 b (i / 4)
    have ihd := get4_fromStore2 d (i / 4)
    by_cases h0 : i % 4 = 0
    · have : i % 2 = 0 := by omega
      simp [h0, this]
    · by_cases h1 : i % 4 = 1
      · have h2 : i % 2 = 1 := by omega
        have h3 : (i / 2) % 2 = 0 := by omega
        have h4 : (i / 2) / 2 = i / 4 := by omega
        simp [h1, h2, h3, h4, ihb]
      · by_cases h2 : i % 4 = 2
        · have : i % 2 = 0 := by omega
          simp [h2, this]
        · have h3 : i % 4 = 3 := by omega
          have h4 : i % 2 = 1 := by omega
          have h5 : (i / 2) % 2 = 1 := by omega
          have h6 : (i / 2) / 2 = i / 4 := by omega
          simp [h3, h4, h5, h6, ihd]
  | .fork (.fork a c) (.tip w) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have iha := get4_fromStore2 a (i / 4)
    have ihc := get4_fromStore2 c (i / 4)
    by_cases h0 : i % 4 = 0
    · have h2 : i % 2 = 0 := by omega
      have h3 : (i / 2) % 2 = 0 := by omega
      have h4 : (i / 2) / 2 = i / 4 := by omega
      simp [h0, h2, h3, h4, iha]
    · by_cases h1 : i % 4 = 1
      · have : i % 2 = 1 := by omega
        simp [h1, this]
      · by_cases h2 : i % 4 = 2
        · have h3 : i % 2 = 0 := by omega
          have h4 : (i / 2) % 2 = 1 := by omega
          have h5 : (i / 2) / 2 = i / 4 := by omega
          simp [h2, h3, h4, h5, ihc]
        · have h3 : i % 4 = 3 := by omega
          have : i % 2 = 1 := by omega
          simp [h3, this]
  | .fork (.fork a c) (.fork b d) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have iha := get4_fromStore2 a (i / 4)
    have ihb := get4_fromStore2 b (i / 4)
    have ihc := get4_fromStore2 c (i / 4)
    have ihd := get4_fromStore2 d (i / 4)
    by_cases h0 : i % 4 = 0
    · have h2 : i % 2 = 0 := by omega
      have h3 : (i / 2) % 2 = 0 := by omega
      have h4 : (i / 2) / 2 = i / 4 := by omega
      simp [h0, h2, h3, h4, iha]
    · by_cases h1 : i % 4 = 1
      · have h2 : i % 2 = 1 := by omega
        have h3 : (i / 2) % 2 = 0 := by omega
        have h4 : (i / 2) / 2 = i / 4 := by omega
        simp [h1, h2, h3, h4, ihb]
      · by_cases h2 : i % 4 = 2
        · have h3 : i % 2 = 0 := by omega
          have h4 : (i / 2) % 2 = 1 := by omega
          have h5 : (i / 2) / 2 = i / 4 := by omega
          simp [h2, h3, h4, h5, ihc]
        · have h3 : i % 4 = 3 := by omega
          have h4 : i % 2 = 1 := by omega
          have h5 : (i / 2) % 2 = 1 := by omega
          have h6 : (i / 2) / 2 = i / 4 := by omega
          simp [h3, h4, h5, h6, ihd]

theorem good4_fromStore2 {f : Nat → Bool} {s : Replay.Store} (h : Replay.Good f s) :
    Good4 f (fromStore2 s) := fun i => by rw [get4_fromStore2]; exact h i

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 131071)
  let w := w >>> 17
  let st := stepTok depth mask st (w &&& 131071)
  let w := w >>> 17
  let st := stepTok depth mask st (w &&& 131071)
  stepTok depth mask st (w >>> 17)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Replay.Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Replay.Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 131071)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 17) &&& 131071)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 17) >>> 17) &&& 131071)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 17) >>> 17) >>> 17)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Replay.Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Replay.Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- Existing packedGroup decoder, adjusted from 60-bit words to 68-bit words, no change to Prog.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 295147905179352825855
    .w4 (x &&& mask) ((x >>> 68) &&& mask)
      ((x >>> 136) &&& mask) (x >>> 204)
  | d + 1, x =>
    let n := 272 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast


namespace CertH5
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
end CertH5
namespace Q7.OrbitH5
open Wedge
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 12 z).toNat + (adjacent 48 z).toNat + (adjacent 60 z).toNat
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def allowance : Nat := 1

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 12) +
      (l.filter w.contains).countP (adjacent 48) +
      (l.filter w.contains).countP (adjacent 60) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 12 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      rcases Bool.eq_false_or_eq_true (adjacent 60 z) with e|e <;>

      simp only [a,b,c,e,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 5 w d)
    (sub : [0, 12, 48, 60] ⊆ d) (b : Bool) : PoolCut w b := by
  have nine : missing w (columns true) ≤ 9 := by
    have a := (h.capacity.2 true).2
    rw [List.countP_eq_length_filter] at a
    unfold missing columns
    rw [List.filter_filter]
    simp only [emptyCols,cube,shade,List.filter_filter] at a
    simpa only [Bool.and_comm,show cap 5 = 9 by decide] using a
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 17 := by decide +kernel
  have bound (x : Nat) (hx : x ∈ [0, 12, 48, 60]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 0 (by decide)
  have h1 := bound 12 (by decide)
  have h2 := bound 48 (by decide)
  have h3 := bound 60 (by decide)

  unfold PoolCut
  omega
end Q7.OrbitH5

namespace CertH5
open Wedge Q7.OrbitH5
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x s : Nat) := 129+x+64*s
def digit (x s i : Nat) := 257+12*s + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 12, 31, 48, 60]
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

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (f (endpoint x s) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x s i, x < 64 → s < 2 → i < 6 → f (endpoint x s) = true → f (digit x s i) = true
  conflict : ∀ k, k < 12 → f (257+2*k) = true → f (258+2*k) = true → False
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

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

namespace Model
variable {f : Assignment} (m : Model f)
include m
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| pos (endpoint x s) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with b|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
theorem bitC (x s i : Nat) (h : x < 64 ∧ s < 2 ∧ i < 6) : Valid f (neg (endpoint x s) ||| pos (digit x s i)) := by
  by_cases a : f (endpoint x s)
  · exact right (posOk (m.bit x s i h.1 h.2.1 h.2.2 a))
  exact left (negOk a)
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (257+2*k) ||| neg (258+2*k)) := by
  by_cases a : f (257+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end CertH5
open Wedge
namespace Q7.OrbitH5
open Wedge CertH5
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
structure Physical (t : List Nat) (p : Path) : Prop where
  ord : Good p
  sh : Wedge.Sheet p 5 t ports
  ne : (p 0).1 ≠ (p 51).1
  dbl : ∀ x ∈ ports, Double p x

variable {p : Path} {t : List Nat}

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
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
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
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))

  have a : i.val+1=j.val ∨ j.val+1=i.val := (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩)
  apply (h.sh.ports _).mpr
  rcases a with a|a
  · exact ⟨i,j,a,rfl,eq.symm,dif⟩
  · exact ⟨j,i,a,eq.symm,rfl,Ne.symm dif⟩


set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 1 := by
  unfold layer; exact if_neg (Ne.symm h.ne)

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
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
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
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ t := by
  rw [present, cell hx (by decide),cell hx (by decide), h.sh.seen]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.OrbitH5
namespace Q7.OrbitH5
open Wedge
open Wedge CertH5
variable {p : Path} {t : List Nat}

set_option maxHeartbeats 1000000 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 1000000 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 1000000 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 1000000 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    assign p (endpoint x s) = true ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ((atEnd bx bs).mpr (by rw [←li]; simpa [layer,endCol] using ci))
  by_cases hi : i = 51
  · subst i
    exact Or.inl ((atEnd bx bs).mpr (by rw [←li,h.endLayer]; simpa [endCol] using ci))
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := Wedge.close h.ord eq
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.OrbitH5
namespace Q7.OrbitH5
open Wedge
open Wedge CertH5
variable {p : Path} {t : List Nat}

set_option maxHeartbeats 1000000 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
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
          unfold CertH5.near at edge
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

set_option maxHeartbeats 1000000 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad t x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 1000000 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut t b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ _ => bits,h.conflict,h.forest,?_,?_⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : t.contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly t x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad t) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.OrbitH5

namespace CertH5.Sinz
open Wedge Q7.OrbitH5 CertH5
def badCols : List Nat := [3, 5, 6, 9, 10, 17, 18, 20, 24, 33, 34, 36, 39, 40, 43, 45, 46, 51, 53, 54, 57, 58]
def kCap : Nat := 5
def holeVar (i : Nat) : Nat := 281 + i
def sVar (i j : Nat) : Nat := 303 + 5 * i + j
def multE1 (z : Nat) : Nat := (adjacent 31 z).toNat

theorem chargeE1 (w l : List Nat) :
    l.countP (fun z => decide (0 < multE1 z)) +
    l.countP (fun z => !w.contains z && decide (multE1 z = 0)) ≤
      missing w l + (l.filter w.contains).countP (adjacent 31) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,multE1,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 31 z) with a|a <;>
      simp only [a,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false,
        if_pos (by decide : (0 : Nat) < 1),
        if_neg (by decide : ¬ (0 : Nat) < 0),
        if_pos (by decide : (0 : Nat) = 0),
        if_neg (by decide : ¬ (1 : Nat) = 0)] <;> omega

theorem badCols_bound {p : Path} {w d} (h : Sheet p 5 w d) (hp0 : 31 ∈ d) :
    badCols.countP (fun x => !w.contains x) ≤ kCap := by
  have nine : missing w (columns false) ≤ 9 := by
    have a := (h.capacity.2 false).2
    rw [List.countP_eq_length_filter] at a
    unfold missing columns; rw [List.filter_filter]
    simp only [emptyCols,cube,shade,List.filter_filter] at a
    simpa only [Bool.and_comm,show cap 5 = 9 by decide] using a
  have paid := chargeE1 w (columns false)
  have cov : (columns false).countP (fun z => decide (0 < multE1 z)) = 6 := by decide +kernel
  have deg : ((columns false).filter w.contains).countP (adjacent 31) ≤ 2 :=
    Nat.le_trans (Wedge.subsetCount _ _ _ (by decide)) (h.degree 31 hp0)
  have sub : badCols.filter (fun x => !w.contains x) ⊆
      (columns false).filter (fun z => !w.contains z && decide (multE1 z = 0)) := by
    intro x hx
    simp only [List.mem_filter, Bool.and_eq_true] at hx ⊢
    have hm : x ∈ columns false ∧ multE1 x = 0 := by
      have : ∀ y ∈ badCols, y ∈ columns false ∧ multE1 y = 0 := by decide
      exact this x hx.1
    exact ⟨hm.1, hx.2, decide_eq_true hm.2⟩
  have nd : (badCols.filter (fun x => !w.contains x)).Nodup :=
    (show badCols.Nodup by decide).sublist List.filter_sublist
  have le1 := List.Nodup.length_le_of_subset nd sub
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter] at le1
  unfold kCap; omega

def prefCount (w : List Nat) (i : Nat) : Nat :=
  (badCols.take (i + 1)).countP (fun x => !w.contains x)

theorem prefCount_succ (w : List Nat) (i : Nat) (hi : i + 1 < badCols.length) :
    prefCount w (i + 1) = prefCount w i + (if !w.contains (badCols.getD (i + 1) 0) then 1 else 0) := by
  unfold prefCount
  rw [List.take_succ_eq_append_getElem hi, List.countP_append, List.countP_singleton]
  have hg : badCols.getD (i + 1) 0 = badCols[i + 1] := by simp [List.getD_eq_getElem?_getD, hi]
  rw [hg]

theorem prefCount_le_total (w : List Nat) (i : Nat) :
    prefCount w i ≤ badCols.countP (fun x => !w.contains x) := by
  unfold prefCount
  have hsub := (List.take_sublist (i + 1) badCols).filter (fun x => !w.contains x)
  simpa only [List.countP_eq_length_filter] using hsub.length_le

noncomputable def extAssign (p : Path) (w : List Nat) (n : Nat) : Bool :=
  if n ≤ 280 then assign p n
  else if n < 303 then !w.contains (badCols.getD (n - 281) 0)
  else decide (((n - 303) % 5) + 1 ≤ prefCount w ((n - 303) / 5))

theorem ext_hole (p : Path) (w : List Nat) (i : Nat) (hi : i < 22) :
    extAssign p w (holeVar i) = !w.contains (badCols.getD i 0) := by
  unfold extAssign holeVar; rw [if_neg (by omega), if_pos (by omega), show 281 + i - 281 = i by omega]

theorem ext_s (p : Path) (w : List Nat) (i j : Nat) (hj : j < 5) :
    extAssign p w (sVar i j) = decide (j + 1 ≤ prefCount w i) := by
  unfold extAssign sVar
  rw [if_neg (by omega), if_neg (by omega)]
  have h1 : (303 + 5 * i + j - 303) % 5 = j := by omega
  have h2 : (303 + 5 * i + j - 303) / 5 = i := by omega
  rw [h1, h2]

structure SinzModel (p : Path) (w : List Nat) : Prop where
  ph : Physical w p
  bound : badCols.countP (fun x => !w.contains x) ≤ kCap

namespace SinzModel
variable {p : Path} {w : List Nat} (sz : SinzModel p w)
include sz

set_option maxRecDepth 32768 in
theorem lift {c : Nat} (hlt : c < 2 ^ 562) (hc : Valid (assign p) c) :
    Valid (extAssign p w) c := by
  obtain ⟨k, tk, ek⟩ := hc
  have hk : k < 562 := by
    by_contra hge
    have h1 : 2 ^ 562 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : c.testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt h1)
    exact Bool.noConfusion (h2.symm.trans tk)
  refine ⟨k, tk, ?_⟩
  unfold extAssign; rw [if_pos (by omega)]; exact ek

theorem holeEC (i : Nat) (hi : i < 22) :
    Valid (extAssign p w) (pos (slot (badCols.getD i 0) 0) ||| pos (slot (badCols.getD i 0) 1) ||| pos (holeVar i)) := by
  by_cases hw : w.contains (badCols.getD i 0) = true
  · have hlt : badCols.getD i 0 < 64 := by
      have : ∀ idx < 22, badCols.getD idx 0 < 64 := by decide
      exact this i hi
    have hpr : present (assign p) (badCols.getD i 0) :=
      (sz.ph.present_iff hlt).mpr (List.contains_iff_mem.mp hw)
    rcases hpr with h0 | h1
    · apply left; apply left; apply posOk; unfold extAssign slot; rw [if_pos (by omega)]; exact h0
    · apply left; apply right; apply posOk; unfold extAssign slot; rw [if_pos (by omega)]; exact h1
  · apply right; apply posOk; rw [ext_hole p w i hi]
    rcases Bool.eq_false_or_eq_true (w.contains (badCols.getD i 0)) with ht | hf
    · exact (hw ht).elim
    · simp only [hf, Bool.not_false]

theorem scInitC : Valid (extAssign p w) (neg (holeVar 0) ||| pos (sVar 0 0)) := by
  by_cases h0 : (!w.contains (badCols.getD 0 0)) = true
  · apply right; apply posOk; rw [ext_s p w 0 0 (by decide)]
    have hp : prefCount w 0 = 1 := by
      unfold prefCount
      rw [show badCols.take (0 + 1) = [badCols.getD 0 0] by decide, List.countP_singleton]
      simp only [h0, if_true]
    simp [hp]
  · apply left; apply negOk; rw [ext_hole p w 0 (by decide)]; exact h0

theorem scZeroC (j : Nat) (hj : 1 ≤ j ∧ j < 5) : Valid (extAssign p w) (neg (sVar 0 j)) := by
  apply negOk; rw [ext_s p w 0 j hj.2]
  have hp : prefCount w 0 ≤ 1 := by
    unfold prefCount
    rw [show badCols.take (0 + 1) = [badCols.getD 0 0] by decide, List.countP_singleton]
    split <;> omega
  simp; omega

theorem scStep1C (i : Nat) (hi : 1 ≤ i ∧ i < 21) :
    Valid (extAssign p w) (neg (holeVar i) ||| pos (sVar i 0)) := by
  by_cases hb : (!w.contains (badCols.getD i 0)) = true
  · apply right; apply posOk; rw [ext_s p w i 0 (by decide)]
    have hs := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hs
    simp; omega
  · apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb

theorem scPropC (i j : Nat) (h : 1 ≤ i ∧ i < 21 ∧ j < 5) :
    Valid (extAssign p w) (neg (sVar (i - 1) j) ||| pos (sVar i j)) := by
  by_cases hs : j + 1 ≤ prefCount w (i - 1)
  · apply right; apply posOk; rw [ext_s p w i j h.2.2]
    have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega] at hsucc
    simp; omega
  · apply left; apply negOk; rw [ext_s p w (i - 1) j h.2.2]; simp [hs]

theorem scIncC (i j : Nat) (h : 1 ≤ i ∧ i < 21 ∧ 1 ≤ j ∧ j < 5) :
    Valid (extAssign p w) (neg (holeVar i) ||| neg (sVar (i - 1) (j - 1)) ||| pos (sVar i j)) := by
  by_cases hb : (!w.contains (badCols.getD i 0)) = true
  · by_cases hs : j ≤ prefCount w (i - 1)
    · apply right; apply posOk; rw [ext_s p w i j h.2.2.2]
      have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
      rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hsucc
      simp; omega
    · apply left; apply right; apply negOk; rw [ext_s p w (i - 1) (j - 1) (by omega)]
      rw [show j - 1 + 1 = j by omega]; simp [hs]
  · apply left; apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb

theorem scCapC (i : Nat) (hi : 1 ≤ i ∧ i < 22) :
    Valid (extAssign p w) (neg (holeVar i) ||| neg (sVar (i - 1) 4)) := by
  by_cases hb : (!w.contains (badCols.getD i 0)) = true
  · apply right; apply negOk; rw [ext_s p w (i - 1) 4 (by decide)]
    have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hsucc
    have hle := (prefCount_le_total w i).trans sz.bound
    unfold kCap at hle; simp; omega
  · apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb
end SinzModel
end CertH5.Sinz


namespace C5Format
theorem layer0_iff (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool) (i : Fin 52) :
    Q7.OrbitH5.layer (fun t => (s t, q t)) i = 0 ↔ (s i == s 0) = true := by
  cases hi : s i <;> cases h0 : s 0 <;> simp [Q7.OrbitH5.layer, hi, h0]
theorem layer1_iff (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool) (i : Fin 52) :
    Q7.OrbitH5.layer (fun t => (s t, q t)) i = 1 ↔ (s i == s 0) = false := by
  cases hi : s i <;> cases h0 : s 0 <;> simp [Q7.OrbitH5.layer, hi, h0]
end C5Format

namespace C5SharedInput
def rootMap (g : Nat → Nat) : Replay.Store → Replay.Store
  | .tip i => .tip (g i)
  | .fork l r => .fork (rootMap g l) (rootMap g r)

theorem rootMap_claims {f : Nat → Bool} {bank : Replay.Store}
    (h : Replay.Good f bank) (s : Replay.Store) :
    Replay.Claims f (rootMap (Replay.get bank) s) := by
  induction s with
  | tip i => exact h i
  | fork a b ha hb => exact ⟨ha, hb⟩

def unpackIndex : Nat → Nat → Replay.Store × Nat
  | 0, _ => (.tip 0, 0)
  | d+1, x =>
    if x % 2 = 0 then (.tip ((x >>> 1) &&& 32767), x >>> 16)
    else
      let a := unpackIndex d (x >>> 1)
      let b := unpackIndex d a.2
      (.fork a.1 b.1, b.2)
end C5SharedInput


namespace Packed32Bank.R0

def H1 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(11,false,true),(35,true,false),(19,true,false),(21,true,true),(25,false,false),(47,true,true),(42,true,true),(42,false,false),(7,true,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

def H2 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(11,false,false),(35,true,false),(19,true,false),(21,true,true),(25,false,false),(47,true,true),(42,true,true),(42,false,false),(7,true,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed32Bank.R0

namespace Packed32Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 2348851203) (leaf 2348867587)))) (.fork (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 4496384003))) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611))))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 13087318147)))) (.fork (.fork (leaf 9329238147) (.fork (leaf 9866109059) (leaf 10939883651))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283)))))) (.fork (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 37934023614467)))) (.fork (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))))) (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927)))) (.fork (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755))) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39035280089091) (leaf 109410601984131)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567))) (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 13745036271621))))) (.fork (.fork (.fork (leaf 79791760605869319544422404) (leaf 92918464454791)) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943)))) (.fork (.fork (leaf 92918464454789) (.fork (leaf 92919001325701) (leaf 110511187370117))) (.fork (leaf 110512261111941) (.fork (leaf 110512261177481) (leaf 110512261243017)))))) (.fork (.fork (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 85221614641283) (leaf 85221748859011)))) (.fork (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 15944059559941))) (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 24740957921293))))) (.fork (.fork (.fork (leaf 42333143965709) (.fork (leaf 42334217707533) (leaf 24740957888517))) (.fork (leaf 42333143932933) (.fork (leaf 42334217805837) (leaf 86321394720901)))) (.fork (.fork (leaf 112711552868493) (.fork (leaf 112710479093893) (leaf 112711552835717))) (.fork (leaf 112711552966797) (.fork (leaf 119690002524450360552145028) (leaf 1171471)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17043571204103) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215)))) (.fork (.fork (leaf 113809185431687) (.fork (leaf 113810124972175) (leaf 96217938911367))) (.fork (leaf 113810124955783) (.fork (leaf 113811198697607) (leaf 113811198828687))))) (.fork (.fork (.fork (leaf 120294539230241169366663302) (leaf 1187857)) (.fork (leaf 9346855575561) (.fork (leaf 44531361898505) (leaf 44531361882121)))) (.fork (.fork (leaf 44533509398541) (.fork (leaf 44533509398537) (leaf 82208726765350394861289480))) (.fork (leaf 82209907356971112272592904) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)))))) (.fork (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 120900256599710839184916616)) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 45631544647683))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))))) (.fork (.fork (.fork (leaf 116008879808643) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357)))) (.fork (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46731190509573))) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83417800140907063963435012))))))) (.fork (.fork (.fork (.fork (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371454885892)) (.fork (leaf 86321931657349) (.fork (leaf 117108525703317) (leaf 117108257235077)))) (.fork (.fork (leaf 117108525670533) (.fork (leaf 122109330011298504329281668) (leaf 1237015))) (.fork (leaf 17044108140551) (.fork (leaf 47830836387863) (leaf 47830433718279))))) (.fork (.fork (.fork (leaf 47830836371463) (leaf 47832447049751)) (.fork (leaf 47832446984199) (.fork (leaf 84022336846697872777953286) (leaf 87421443301511)))) (.fork (.fork (leaf 100615985504407) (.fork (leaf 100615582834823) (leaf 122713866717090412655427718))) (.fork (leaf 1253401) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 119307817394327)) (.fork (leaf 119309428007063) (.fork (leaf 119309428007061) (leaf 123317222723171364021371016)))) (.fork (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536))) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154))))) (.fork (.fork (.fork (leaf 2080612379) (.fork (leaf 1946378251) (leaf 3959660571))) (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 6107127819)))) (.fork (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))) (.fork (leaf 10537361555) (.fork (leaf 10537361547) (leaf 12550643867))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698127515) (leaf 10671579283)) (.fork (leaf 10671579275) (.fork (leaf 12550660251) (leaf 12550627475)))) (.fork (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))))) (.fork (.fork (.fork (leaf 15944730714125) (leaf 33537051025429)) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)))) (.fork (.fork (leaf 121506840682651) (.fork (leaf 86322065875085) (leaf 103914386186389))) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797)))))) (.fork (.fork (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935)))) (.fork (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343))) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 88521357615255))))) (.fork (.fork (.fork (leaf 122606352326811) (leaf 87421577519247)) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 122606218076303)))) (.fork (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945))) (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293649))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106113677910169) (leaf 106113677910161)) (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 1335331)))) (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54429248413699))) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))))) (.fork (.fork (.fork (leaf 1351717) (leaf 55528357404677)) (.fork (leaf 88255274414891845003001860) (.fork (leaf 95119098552453) (leaf 125905692598437)))) (.fork (.fork (leaf 125905424130181) (.fork (leaf 125905692565637) (leaf 126945623585573977877397636))) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724199943)))))) (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 56628003266567)) (.fork (leaf 56628540137479) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)))) (.fork (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343))))) (.fork (.fork (.fork (leaf 127005338427527) (.fork (leaf 127005875298439) (leaf 127550160291364786691915910))) (.fork (leaf 127550160291368085226799238) (.fork (leaf 128104447402149) (leaf 101716168319113)))) (.fork (.fork (leaf 128104984289417) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084))) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128154696997159993552961672) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261)))) (.fork (.fork (leaf 59927477723179) (.fork (leaf 90671650296583557193433100) (leaf 90673421184014633310388236))) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 130304812884133))))) (.fork (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647)))) (.fork (.fork (leaf 61027123585067) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122137102))) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)))))) (.fork (.fork (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 1450033) (.fork (leaf 35737416622125) (leaf 35737416622097)))) (.fork (.fork (leaf 35737416605713) (.fork (leaf 106114751783081) (leaf 132504104607919))) (.fork (leaf 106114751766697) (.fork (leaf 132504104607917) (leaf 132504104607913))))) (.fork (.fork (.fork (leaf 132504104607889) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))) (.fork (leaf 131177380490087439629828242) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568025198314593222676) (leaf 1499191))) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105015642742935) (leaf 135802505322663)) (.fork (leaf 135801968320663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)))) (.fork (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 1515577))) (.fork (leaf 35737953558581) (.fork (leaf 66524816023607) (leaf 35737953542169))))) (.fork (.fork (.fork (leaf 66524816023605) (leaf 66524816023577)) (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 136902151184567)))) (.fork (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537))) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))))) (.fork (.fork (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443)))) (.fork (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))))) (.fork (.fork (.fork (leaf 68723839311901) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735)))) (.fork (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270))) (.fork (leaf 64) (.fork (leaf 192) (leaf 4362592317))))) (.fork (.fork (.fork (leaf 4362592313) (leaf 4362592305)) (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575921)))) (.fork (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153))) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 8657575985)))))) (.fork (.fork (.fork (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575585)))) (.fork (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559201))) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433))))) (.fork (.fork (.fork (leaf 17248559289) (leaf 12953460897)) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))) (.fork (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 1613893) (.fork (leaf 55531042086981) (leaf 97926681079912863791333380)))) (.fork (.fork (leaf 97926681115941660810297348) (.fork (leaf 117111747322053) (leaf 125907840344261))) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765))))) (.fork (.fork (.fork (leaf 125907571875973) (leaf 117111747289221)) (.fork (leaf 136617030286623793684693124) (.fork (leaf 1630279) (leaf 56630687948871)))) (.fork (.fork (leaf 98531217785703672605851654) (.fork (leaf 127007486189767) (leaf 113812943986823))) (.fork (leaf 127007083520135) (.fork (leaf 127007486173319) (leaf 137221566992414602499211398)))))) (.fork (.fork (.fork (.fork (leaf 119310502125765) (leaf 128107668906183)) (.fork (leaf 128107668906181) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)))) (.fork (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544))) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498))))) (.fork (.fork (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 59928820162629))) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827939109294114947084)))) (.fork (.fork (leaf 100344827939109294114897932) (.fork (leaf 121509793849541) (leaf 130305886871749))) (.fork (leaf 112713566560397) (.fork (leaf 130306960629963) (leaf 121509793849485)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130306960629957) (leaf 121509793800333)) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)))) (.fork (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109791426989293708) (leaf 1695823))) (.fork (leaf 100949364644900102929465414) (.fork (leaf 131406606508239) (leaf 131405666967695))))) (.fork (.fork (.fork (leaf 122609439695047) (leaf 131405532717255)) (.fork (leaf 113813078204559) (.fork (leaf 131405532684431) (leaf 139639713815582235803861190)))) (.fork (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134))) (.fork (leaf 139639713815582235803828366) (.fork (leaf 1712209) (leaf 53331750412305)))))) (.fork (.fork (.fork (.fork (leaf 53331750395921) (leaf 114912858317001)) (.fork (leaf 132505178595533) (.fork (leaf 132505178595529) (leaf 132505178595473)))) (.fork (.fork (leaf 132505178579145) (.fork (leaf 132505178579089) (leaf 102158438020455122562727954))) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 51132995625029))))) (.fork (.fork (.fork (leaf 64327672045651) (leaf 64327135158341)) (.fork (leaf 64327135158293) (.fork (leaf 64327672045589) (leaf 102762974726248130400632900)))) (.fork (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (leaf 102762974726248130400518164) (.fork (leaf 134704470204565) (leaf 141453323896930263275028676))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896928613806145684) (leaf 65427317907539)))) (.fork (.fork (leaf 52232641470487) (.fork (leaf 65426781003799) (leaf 103367511432038939215151174))) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638))))) (.fork (.fork (.fork (leaf 103367511432038939215052822) (leaf 1777753)) (.fork (leaf 53332287348821) (.fork (leaf 66526963769431) (leaf 53332287348761)))) (.fork (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 136903762026697))) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136903761928345)))))) (.fork (.fork (.fork (.fork (leaf 142662397308512430458568904) (leaf 1794139)) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811)))) (.fork (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771))) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 53332555767885))))) (.fork (.fork (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741))) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 105181121517887267174711324)))) (.fork (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053652125))) (.fork (leaf 143871470702081848601378972) (.fork (leaf 143871470702081848601313436) (leaf 1826911))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332690001999) (leaf 69825498701911)) (.fork (leaf 53332690001951) (.fork (leaf 69825498701903) (leaf 53332689936415)))) (.fork (.fork (leaf 69825498701855) (.fork (leaf 140202699514015) (leaf 144476007398866557538582686))) (.fork (leaf 1843297) (.fork (leaf 53332690051153) (leaf 70925010329693))))) (.fork (.fork (.fork (leaf 106390194929471084095537232) (leaf 106389051217826615441096736)) (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)))) (.fork (.fork (leaf 106390194929469984315408416) (.fork (leaf 98) (leaf 226))) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851)))))) (.fork (.fork (.fork (.fork (leaf 6778806307) (leaf 7181492323)) (.fork (leaf 7718363235) (.fork (leaf 6913024035) (leaf 7181459523)))) (.fork (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 876496006111077417330701516834))) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147))))) (.fork (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 16309379299)))) (.fork (.fork (leaf 15772442819) (.fork (leaf 16309313731) (leaf 16309313699))) (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59930430972003) (leaf 64328477483107)) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563)))) (.fork (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237))) (.fork (leaf 107598678076773038304034852) (.fork (leaf 134706081079523) (leaf 130307497681093))))) (.fork (.fork (.fork (leaf 130307497681061) (leaf 134705544192197)) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 146289027247455171178430628)))) (.fork (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267))) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 61029808365639)))))) (.fork (.fork (.fork (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)) (.fork (leaf 131407277777123) (.fork (leaf 135805726941411) (leaf 131407143526599)))) (.fork (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841))))) (.fork (.fork (.fork (leaf 108807456308923179341512744) (.fork (leaf 136905372803303) (leaf 132506789404873))) (.fork (leaf 132506789404841) (.fork (leaf 136904835915977) (leaf 136904835915945)))) (.fork (.fork (leaf 128108608430249) (.fork (leaf 136905372803301) (leaf 132506789388489))) (.fork (leaf 132506789388457) (.fork (leaf 136904835899593) (leaf 136904835899561)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 136905372803273)) (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 136904835670185)))) (.fork (.fork (leaf 1925227) (.fork (leaf 138004616012003) (leaf 138004750229731))) (.fork (leaf 138004481728715) (.fork (leaf 1941613) (leaf 68726792429645))))) (.fork (.fork (.fork (leaf 68726792429613) (leaf 68726792233005)) (.fork (leaf 110016824881924623630630988) (.fork (leaf 139104396091621) (leaf 132507057823949)))) (.fork (.fork (leaf 132507057823917) (.fork (leaf 139104396091597) (leaf 139104396091565))) (.fork (leaf 132507057627309) (.fork (leaf 130307497500845) (leaf 148707174039094307952623788)))))) (.fork (.fork (.fork (.fork (leaf 1957999) (leaf 69826438291503)) (.fork (leaf 110621361578709332567834702) (.fork (leaf 110620845065368920025317422) (leaf 140203907735783)))) (.fork (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 140203907735759))) (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 131407143362735))))) (.fork (.fork (.fork (leaf 132507192107241) (.fork (leaf 141303419363565) (leaf 132507192107217))) (.fork (leaf 141303419363561) (.fork (leaf 141303419347177) (leaf 141303419314385)))) (.fork (.fork (leaf 149916247450678124873580752) (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912))) (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 67627683438643) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (.fork (leaf 138005018599603) (leaf 2007157))) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))))) (.fork (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 68727329300565) (leaf 68727329169461)))) (.fork (.fork (leaf 112434676557187077582389300) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069))) (.fork (leaf 139104933028053) (.fork (leaf 136905641205973) (leaf 151125025727869210456785076)))))) (.fork (.fork (.fork (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255)))) (.fork (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095))) (.fork (leaf 66528440148023) (.fork (leaf 140204444672231) (leaf 140204444672183))))) (.fork (.fork (.fork (leaf 136905775440055) (.fork (leaf 140204310323383) (leaf 151729562424653919393988822))) (.fork (leaf 151729562424653919393857718) (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414)))) (.fork (.fork (leaf 2039929) (.fork (leaf 66528440393833) (leaf 113643749955258445950943320))) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))) (.fork (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615675))) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255266907))))) (.fork (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 16980599019) (.fork (leaf 16980599003) (leaf 16980598971)))) (.fork (.fork (leaf 17114816747) (.fork (leaf 17114816731) (leaf 17114816699))) (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707)))))) (.fork (.fork (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))) (.fork (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732019261))) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789))))) (.fork (.fork (.fork (leaf 139105067245757) (leaf 139105067180253)) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))) (.fork (.fork (leaf 2089087) (.fork (leaf 69827243728991) (leaf 69827243728959))) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204578889951) (leaf 140204578889919)) (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 154147487882384119948886206)))) (.fork (.fork (leaf 2105473) (.fork (leaf 70927023611969) (leaf 70926889394241))) (.fork (leaf 70926620958785) (.fork (leaf 141304358969537) (leaf 141304358904001))))) (.fork (.fork (.fork (leaf 141304224751809) (leaf 141304224686273)) (.fork (leaf 141303956250817) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095)))))) (.fork (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4227337) (.fork (leaf 4227345) (leaf 4260113)))) (.fork (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4243733))) (.fork (leaf 4276501) (.fork (leaf 4210967) (leaf 4276503))))) (.fork (.fork (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4292893)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 4292895) (.fork (leaf 4227365) (leaf 4243749)))) (.fork (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4276519))) (.fork (leaf 4210987) (.fork (leaf 4309291) (leaf 4227373))))) (.fork (.fork (.fork (leaf 4243757) (leaf 4292909)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4309295)))) (.fork (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683))) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533)))))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4276535) (.fork (leaf 4211007) (leaf 4227393)))) (.fork (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))) (.fork (leaf 4358465) (.fork (leaf 4227397) (leaf 4243781))))) (.fork (.fork (.fork (leaf 4276549) (leaf 4211015)) (.fork (leaf 4260167) (.fork (leaf 4276551) (leaf 4211019)))) (.fork (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4243789))) (.fork (leaf 4211023) (.fork (leaf 4211027) (leaf 4276563))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227413) (leaf 4243797)) (.fork (leaf 4276565) (.fork (leaf 4211031) (leaf 4260183)))) (.fork (.fork (leaf 4276567) (.fork (leaf 4227421) (leaf 4243805))) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961))))) (.fork (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4243813) (leaf 4211047))) (.fork (leaf 4227433) (.fork (leaf 4276585) (leaf 4227437)))))) (.fork (.fork (.fork (.fork (leaf 4243821) (leaf 4211055)) (.fork (leaf 4260207) (.fork (leaf 4227445) (leaf 4243829)))) (.fork (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835))))) (.fork (.fork (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523))) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4292989)))) (.fork (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4292991))) (.fork (leaf 4325759) (.fork (leaf 4407683) (leaf 4432411))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))) (.fork (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))) (.fork (leaf 4424069) (.fork (leaf 4440453) (leaf 4407687))))) (.fork (.fork (.fork (leaf 4424077) (leaf 4440461)) (.fork (leaf 4407695) (.fork (leaf 4424081) (leaf 4456849)))) (.fork (.fork (leaf 4538769) (.fork (leaf 4424085) (leaf 4440469))) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4424089)))))) (.fork (.fork (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (leaf 4489627) (.fork (leaf 4538779) (leaf 4424093))) (.fork (leaf 4440477) (.fork (leaf 4407711) (leaf 4456863))))) (.fork (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4473253) (.fork (leaf 4407719) (leaf 4456871)))) (.fork (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440491) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4407731))) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4424125))))) (.fork (.fork (.fork (leaf 4440509) (leaf 4407743)) (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897)))) (.fork (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4440517))) (.fork (leaf 4407751) (.fork (leaf 4424137) (leaf 4456905)))))) (.fork (.fork (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4424141)))) (.fork (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4407759))) (.fork (leaf 4456911) (.fork (leaf 4489679) (leaf 4407763))))) (.fork (.fork (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533))) (.fork (leaf 4424153) (.fork (leaf 4424157) (leaf 4440541)))) (.fork (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4489695))) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4424165) (.fork (leaf 4440549) (leaf 4407783)))) (.fork (.fork (leaf 4456935) (.fork (leaf 4424173) (leaf 4440557))) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713))))) (.fork (.fork (.fork (leaf 4506097) (leaf 4555249)) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4407799)))) (.fork (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4456953))) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257)))))) (.fork (.fork (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259)))) (.fork (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4407807))) (.fork (leaf 4456959) (.fork (leaf 1204235) (leaf 1138707))))) (.fork (.fork (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))) (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880)))) (.fork (.fork (leaf 11677319179) (.fork (leaf 12080021515) (leaf 12080734260))) (.fork (leaf 12214255627) (.fork (leaf 1531915) (leaf 1138747))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1532043) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 13422362635) (leaf 13422911560)))) (.fork (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 14227767307))) (.fork (leaf 14228217940) (.fork (leaf 745483) (leaf 1794059))))) (.fork (.fork (.fork (leaf 1138779) (leaf 1794187)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))) (.fork (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 16107266160))) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))))) (.fork (.fork (.fork (.fork (leaf 1990795) (leaf 16643981323)) (.fork (leaf 16644137080) (.fork (leaf 286739) (leaf 1335315)))) (.fork (.fork (leaf 1204259) (.fork (leaf 11274616851) (leaf 11275493416))) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 483347))))) (.fork (.fork (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))) (.fork (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867))) (.fork (leaf 13691412556) (.fork (leaf 14227767315) (leaf 14228283476)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 745491) (leaf 1794067)) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 876563)))) (.fork (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))) (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099))))) (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616)))) (.fork (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11678277678))) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 483363)))))) (.fork (.fork (.fork (.fork (leaf 1531939) (leaf 1335355)) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363)))) (.fork (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883))) (.fork (leaf 13691543628) (.fork (leaf 14227767331) (leaf 14228414548))))) (.fork (.fork (.fork (leaf 745507) (leaf 1794083)) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 876579)))) (.fork (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 942115))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688)))) (.fork (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176))) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056))))) (.fork (.fork (.fork (leaf 13087604776) (leaf 109962437656616)) (.fork (leaf 112161460944936) (.fork (leaf 116559507521576) (leaf 11275034664)))) (.fork (.fork (leaf 14698217512) (.fork (leaf 11275165736) (leaf 15771959336))) (.fork (leaf 131952670539816) (.fork (leaf 11275231272) (leaf 16308830248)))))) (.fork (.fork (.fork (.fork (leaf 136350717116456) (leaf 12550783022)) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126)))) (.fork (.fork (leaf 11677687854) (.fork (leaf 14698266670) (leaf 131953073193006))) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 136351119769646))))) (.fork (.fork (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 112162266251316)))) (.fork (.fork (leaf 116560312827956) (.fork (leaf 12080341044) (leaf 14698315828))) (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 131953475846196)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080537652) (leaf 16308928564)) (.fork (leaf 136351522422836) (.fork (leaf 12550848566) (leaf 12214362166)))) (.fork (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 12214558774))) (.fork (leaf 14698332214) (.fork (leaf 131953610063926) (leaf 12214755382))))) (.fork (.fork (.fork (leaf 16308944950) (leaf 136351656640566)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))) (.fork (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 14227767355)))))) (.fork (.fork (.fork (.fork (leaf 14228611156) (leaf 1794107)) (.fork (leaf 1531995) (.fork (leaf 876603) (leaf 1925179)))) (.fork (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 16107044923))) (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715))))) (.fork (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772))) (.fork (leaf 14227767363) (.fork (leaf 745539) (leaf 1794115))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))) (.fork (.fork (leaf 1925315) (.fork (leaf 16107044931) (leaf 16107724912))) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))))) (.fork (.fork (.fork (leaf 1990851) (leaf 16643981379)) (.fork (leaf 16644595832) (.fork (leaf 112163608428616) (leaf 116561655005256)))) (.fork (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 13422649416))) (.fork (leaf 15772221512) (.fork (leaf 131954818023496) (leaf 13422714952)))))) (.fork (.fork (.fork (.fork (leaf 16309092424) (leaf 136352864600136)) (.fork (leaf 116561923440716) (.fork (leaf 13690953804) (leaf 14698512460)))) (.fork (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 131955086458956))) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596))))) (.fork (.fork (.fork (leaf 14227824724) (.fork (leaf 14698578004) (leaf 14227955796))) (.fork (leaf 15772319828) (.fork (leaf 131955623329876) (leaf 14228021332)))) (.fork (.fork (leaf 16309190740) (.fork (leaf 136353669906516) (leaf 876635))) (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 1925339))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16107044955) (leaf 16107921520)) (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163)))) (.fork (.fork (leaf 1990875) (.fork (leaf 16643981403) (leaf 16644792440))) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763))))) (.fork (.fork (.fork (leaf 1925235) (leaf 16643981419)) (.fork (leaf 16644923512) (.fork (leaf 16107069552) (leaf 16309420144)))) (.fork (.fork (leaf 136355548954736) (.fork (leaf 16643981427) (leaf 16644989048))) (.fork (leaf 113) (.fork (leaf 1275109379) (leaf 4496334851)))))) (.fork (.fork (.fork (.fork (leaf 1275125763) (leaf 13087334531)) (.fork (leaf 20341837570051) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243)))) (.fork (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715))))) (.fork (.fork (.fork (leaf 110510650499207) (leaf 110510650499205)) (.fork (leaf 118480929112868742923075716) (.fork (leaf 118482109704489460334379140) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (.fork (leaf 1155085) (leaf 112709673787525))) (.fork (leaf 112710479126669) (.fork (leaf 81605370723245044522893318) (leaf 87420906365063))))))) (.fork (.fork (.fork (.fork (.fork (leaf 44533509398543) (leaf 28039358603267)) (.fork (leaf 46732801155093) (.fork (leaf 122108149311589196837830788) (leaf 122109330011296305306026116)))) (.fork (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 47832447000599))) (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717087114120544390) (leaf 13745439023113))))) (.fork (.fork (.fork (leaf 84626873552489231146975240) (leaf 1946378259)) (.fork (leaf 1812094987) (.fork (leaf 3959644171) (leaf 14698143899)))) (.fork (.fork (leaf 10403078283) (.fork (leaf 51129237069845) (leaf 88521357615247))) (.fork (leaf 53330676293657) (.fork (leaf 125736550106432867944038544) (leaf 54428711542787)))))) (.fork (.fork (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 127005875364007) (.fork (leaf 92919941079177) (leaf 90673421238059478307651620)))) (.fork (.fork (leaf 34637770743823) (.fork (leaf 93091568007182266614972436) (leaf 65425170161715))) (.fork (leaf 65424633258007) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855638))))) (.fork (.fork (.fork (leaf 35737953558553) (.fork (leaf 138001394393243) (leaf 55531042021381))) (.fork (leaf 125907840311429) (.fork (leaf 110514274869385) (leaf 119310502125705)))) (.fork (.fork (leaf 130305886822541) (.fork (leaf 100949364644900102929465358) (leaf 46734814781461))) (.fork (leaf 134705007239381) (.fork (leaf 134704738771093) (leaf 141453323896930263274913940)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65427317907479) (leaf 66526963769369)) (.fork (leaf 142662397308512430458568856) (.fork (leaf 70925010329681) (leaf 70925010313297)))) (.fork (.fork (leaf 6778806339) (.fork (leaf 6913024067) (leaf 7718396003))) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 15504007363))))) (.fork (.fork (.fork (leaf 55531981545509) (leaf 61029808365607)) (.fork (leaf 65427854876743) (.fork (leaf 67627280851043) (leaf 67627415068771)))) (.fork (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004481728683))) (.fork (leaf 67627683438675) (.fork (leaf 112434676557187077582389332) (leaf 139104664461525)))))) (.fork (.fork (.fork (.fork (leaf 69826975162455) (leaf 113643749955258445950943288)) (.fork (leaf 136905775554745) (.fork (leaf 136905641107641) (leaf 8255332459)))) (.fork (.fork (leaf 16980599027) (.fork (leaf 68727732019293) (leaf 68727731888189))) (.fork (leaf 4243717) (.fork (leaf 4210959) (leaf 4227349))))) (.fork (.fork (.fork (leaf 4325657) (.fork (leaf 4292907) (leaf 4260175))) (.fork (leaf 4325715) (.fork (leaf 4309353) (leaf 4424073)))) (.fork (.fork (leaf 4473225) (.fork (leaf 4456847) (leaf 4506001))) (.fork (leaf 4424097) (.fork (leaf 4489633) (leaf 4522401))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473267) (leaf 4522419)) (.fork (leaf 4473299) (.fork (leaf 4473305) (leaf 10200743947)))) (.fork (.fork (leaf 10201686040) (.fork (leaf 11678081070) (leaf 483339))) (.fork (leaf 548875) (.fork (leaf 1597579) (leaf 10200743955))))) (.fork (.fork (.fork (leaf 10201751576) (leaf 11678146606)) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 1597587)))) (.fork (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216))) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680)))))) (.fork (.fork (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096)))) (.fork (.fork (leaf 116558433779736) (.fork (leaf 10201292824) (leaf 14698086424))) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 131951596797976))))) (.fork (.fork (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616))) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 11677425710)))) (.fork (.fork (leaf 15772008494) (.fork (leaf 100067638165556) (leaf 12214296630))) (.fork (leaf 13087719478) (.fork (leaf 116560447045686) (leaf 14228676692))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [5, 3, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [5, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 15, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 47, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 55 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩, ⟨extraU0, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [57, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 15 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 1 2 (by decide))), (sz.lift (by decide) (m.bitC 15 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed32Bank.Shared0


namespace Packed32Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x38e0d8e82c7406383a3b068e028e8247402383c3b838701874343a0a1c021d870703074083a081c001de1fec0fed03f686fb02fb603ec1ded06f6817b067b704f600f687bb41dd80ddb0d76057680bb439d819dbe04ec08ed007687db03db6076c1b6d05b680db075b706b602b6825b402d83cdb07360336869b414d804dbc38d818da046d04360036c3f581f5a07ad0dd605d6e03ac1dad06d6816b026b601ac1ead075681ab06ab7e0aac02ad0e56832b012b608ac00ad0f9683cb01cb70d96059680cb43a581a5b02960496804b43c581c5bc0c58345a0a2d01160e16c1858085a082d00160fe6e0fcc07cd0de682f300f361dcc0dcd02e6867302737c03983d9a0ecd03660d66c1598059a1ccd06660266e08cc00cd0fa683d301d361b4c0b4d01a6875303537815302534029a1e4c0e4d819306934149a024c1c4dc1898089a084d00260fc6c1f180f1a1b8c0b8dfc07183b1a0d8d02c604c6c03183d1a0e8d03460d46e0a8c028d0e46832301236088c008d0f8683c301c3786c302c34061a1d0c0d0d814302434021a1e0c0e0dc0c18341a0a0d01060e06c1818081a080d00060ffaf83fd01fd437ea0bf403f5877d037d40bea19f409f5c03e83dea0ef5037a0d7ac15e805ea1cf5067a027af047a007a87dd41ee80eeb0dba05ba80dd43ae81aeb815d025d402ea1e740e75819d069d414ea02741c75f831d011d410ea00741fb583ed01ed4376a0bb403b5c3b681b6a05b50cda04dac03683d6a0eb5035a0d5af055a015a872d41968096b045a005a87cd41e680e6b86cd02cd4066a1d340d35814d024d4026a1e340e35f031a0d1a828d40468386b061a021a820d400683fab83f501f5437aa0bd403d58775037540baa19d409d5e01d41ed5076a81b506b560ad402d50e6a833501357046a006a87d541ea80eab0daa05aa80d507557f83550155412aa01541e5583950195434aa0a540255c38a818aa0455042a002ac3f281f2a07950dca05caf01ca0eca836540b28132b00ca0f4a83a540d28352b82a500a54392a0c9404958225002543e2a0f140715f0d8a058a80c543a281a2b028a048a804543c281c2b818506854142a02141c15830501054102a00141fe5e0fe407e50df282f900f961de40de502f286790279700f20f7283b940dc835cb057201728739419c809cbf0472007287d941ec80ecb0db205b280d943ac81acb81590259402ca1e640e6581990699414ca02641c65e0c6404650432801907e960fa407a50dd282e900e970ed206d2816941348034b0f52075281a943548154be02a41ca5065281290229600a41f25079281c906c9705920192874941a480a4b04920092878941c480c4bc3448144a02250e120612c0848104a00250fe207e2e07c41bc505e280f1077160dc405c50ce204e2fe01c41ec5076281b106b160ac402c50e628331013170462006287d141e880e8b0da205a280d143a881a8bc0a88128a01450f220722c0c88348a0a4501220e22e0c4404450422801107e160f8407850dc282e100e17c3b081b0a058504c200c2c3d081d0a06850d420542e02841c85064281210221600841f05078281c106c1782c100c143a0a0d0405058241004143c0a0e040605c3408140a02050e020602c0808100a00041ff9f83fe01fe437f20bf803f9877e037e40bf219f809f9c03f03df20ef9037c0d7cc15f005f21cf9067c027cf047c007c87de41ef00ef30dbc05bc80de43af01af3815e025e402f21e780e79819e069e414f202781c79f063c023c821e400f03f7307dc03dc86ee417700773876e036e40b7219b809b9806e07ae41d7206b81ab9e0ab802b90e5c832e012e608b800b90f9c83ce01ce70d9c059c80ce43a701a73029c049c804e078e7fc1c700c721a39051c011cc387018720439041c001ce1fd80fd903ec86f602f6603d81dd906ec8176067678276007643db20ed806d986b602b6405b21cd80cd9c09b011b200d90fac07acc0eb036b20b5901ac0eacf83560156412b201581e5983960196434b20a580259c38b018b20459042c002cc3f301f3207990dcc05ccf01cc0ecc836640b30133300cc0f4c83a640d30353382a600a6439320c9804998226002643e320f180719f86c602c6406321d180d1981460246402321e180e19c0c3034320a19010c0e0cc183008320819000c0ff4f07f403f486fa417d007d30ef406f4817a433d013d3807a07ba41dd206e81ae982ba00ba439d20ce804e9f0474007487da41ed00ed30db405b480da43ad01ad3815a025a402d21e680e69819a069a414d202681c69e0c6804690434801a07ea60fa807a90dd482ea00ea70ed406d4816a4135003530f54075481aa06aa7f05540154872a4195009530454005487ca41e500e5386ca02ca406521d280d29814a024a402521e280e29e06281a290514808a070a60c2804290414800a07f2707e403e486f24179007930ee406e48172433901393e01c81ec9076481b206b260ac802c90e648332013270464006487d241e900e930da405a480d243a901a93c0a90129201490f240724c0c9034920a4901240e24e0c4804490424801207e260f8807890dc405c4fc07103b120d8902c404c4c03103d120e8903440d44e0a8802890e44832201226088800890f8483c201c2786c202c2406121d080d0981420242402121e080e09c0c1034120a0901040e04c18100812080900040ff8f83fc01fc437e20bf003f1877c037c40be219f009f1c03e03de20ef103780d78c15e005e21cf106780278f0478007887dc41ee00ee30db805b880dc43ae01ae3815c025c402e21e700e71819c069c414e004e3fc38e018e2047104380038c3f601f6207b10dd805d8e03b01db106d8816c066c609b001b10f5883ac01ac786ac02ac405621cb00cb1812c022c401621f300f31c0e6036620b3101980e98c1a600a62093100980f18f838c018c434620a300231870c030c4086208300031c3fa01fa207d10de805e8c07a03ba20dd102e80ce8f04e800e887b441da00da30d68056880b4439a019a381340234401a21f500f5181d406d4416a203501d51f83540154412a201501e5183940194434a20a500251c38a018a2045104280028c3f201f2207910dc805c8f01c80ec8836440b20132300c80f4883a440d20352382a400a4439220c9004918224002443e220f100711f0d88058880c443a201a2302880488804443c201c23818406844142202101c11830401044102200101fe1e0fe007e10df082f800f861de00de102f086780278700f00f7083b840dc035c305700170873803387f02700470803843ec01ec303b00db082d8406c03ac383580158412c201601e6183980198434c20a600261e1c600c6102308218001861fa00fa103d086e802e8701d00ed0836840b40134300d00f5083a840d403543e0aa002a10e5083280128608a000a10f9083c801c870d90059080c843a401a4302900490804843c401c43c0c4034420a2101100e10c18400842082100100fe0e0fc007c10de082f000f061dc00dc102e00ce0fc138003821ec107600360c3580158202c10e600660e04c008c1006087d003d0607401b4105a080d007507835001504128201401e4183900190434820a400241c38801882044104200020c3f001f0207810dc005c0f80e0076041b0205800981806007a041d0206801a81c150005021c8106400240c110001021f0107800380f0d80058080c043a001a0302800480804043c001c03818006804140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f3b042d8796c2eb61fc7046382e9c5f0125e9860085c243e4a0d130f348a2a47b522a69042d828ec2e4e09090684829c42f621fb10420830bc2cb61e5b0b9d8269c11922791067882d7c135e0b0506b1835343f56086b0639859cc3cd6161b0b8d82fb41bda17e305368234c2d252a69860087e6c10821fb10684858ec3c761e5b06ad8309c14f60d8f17d4c22943fda0a7916e4823643d860c1913e44f6a6114a2829042d834ec2d4e2ca90b1d8796c184e0d8f053c8be024d5308d31d54c30cc2d252aa98ff6827541baa09551c284b2a62e1209090684823c456c128a9860085c242e8e08c705638216c3cb6175b051d85cec16b60909068485ec43f6208c904788210262530bd30b62484a63fda1fbb0fe38c0a26c530c010ba382b1c10b6175b051d87eec16b60d09046c8e0a63d8208409414cef241b1d302984e187b0c7f932dc9046c837744f930abd0b2e4ef2618020a3b0fdd824243e422dc98452829e43eb125c98f92879a47d9217f51e188227a7d930c0113448a3242e8e08c71564c216c3cb60a3b068385cec13aa3c11045082422519308a50ff68e52413ca3c11069d8216c1a0e1fc719a4c27541baa1ec304e1832f413ba165c9ca4c5c244d621e5b0b9d8309c134e38490f2a827543e0e0d5b0f1d8329c12120d091d7088622709317090ff682c4c11863231044f8340c2e06165d05a98255413aa1f0706ad878ec194e090906848b984431308f1049882d7c4c4208c89344c2294621227091c048d2243d862c89853c8363a69130c010fe38309c10b61e5b0fcd834ec2c761707160449c2618021747046382b1c10b61e5b0bad828ec1a0e173b05ad8b02262130c010b538269c174e085b0f2d85d6c14760d070b2d87cec58130dd504208f0446d6138099ff887ff468823831044f4ffc6114a23f104f28f04413860d3b19f8c216c3f8d23f1860087fb4162608430bc182d4c2cba3771042d87e6c10823d8105ca83754160e1f07052d8356c2d0e1ec70f1d8342464621ec1044f820f43da60bb49bb8c341c1baa169515184adc618021f25068982acc2d661eb30b4982d7c1636171b0639859cc1b56086b1bd885c9c154e085b0bad87e6c12763871114885c7a70e309090684829c412621e4d0676822326f63091307098588c10c61f0d0676859327b630c010b938329c154e085b06ad85d6c3f361f07049d8ae026d6309c1068449ac61802163b0b838cac6121208a104ea4f2c63f8e0c27042d8796c2e8e16a704538eb8241631f9b0b2d82d6c10b61e5b0bad85c9c134e0ac71d704f4c6115a1f2d1a98c36241ada16929c98c2c243e4a0a690b34836227c630d130b5582c6c3f6a1e6d0b494a8c6113e32318f92879a47863172d0ff082fb4406216349c18c5cb417da0a351018cb10412d53fd1863982c6a5fa31f0d05f689f461756167304b54af462e4a17e499e8c5d347522235115288e744442125d1842d85a9a73a308cd05af85c7c1bea2ad105538d4442eb6326110c04ab4671a232610484828ec10b617470b5389e4271a33f111fa88e244502208c29fa8c30042e8e0ac7042d85d6c14760b5b170848d46114a09e51e08834ec2e761f3b042d8796c2eb61fc7046382e9c5f020df50b8f4a94644a21fa10b8f4894668a222109e28c2d4c3d46165c9a28c814450a232909c28c26542cb928519ac88c6444f212051860085c9c10b61f9b1b4849e463fda0b1304898384c13460da3153082d4a6b230c0104d38796c2cb6369098c8c3004158e175b05ad8da46108216610b8f4ea46114a1fb31948c233416bd22918fd08598410812c918f63820f26923085b069d8f04271231fed04898384c1b4629609f88c30043f8e0c27042d8796c3f360d3b0b1d8210478222a109a88c30042e4e0aa7042d85d6c3f36093b1708ca844108136118f32898462f8a0d889d08c796c2cb52a11868487ec444231f4d054f4f0462e1208a504b482da41191381199d0827b250230c010ff682c4c12260e13173085b4c3dba0b530b2e85a9c134e16bd042d8796c1a0e165b0fa6821042e3e0a9f0b30836543da93ae199b082c4a55c30b130fe38309c10b61e5b0ba385a9c114e31609470c340c2cb930e18b8485a9c174e085b0bad828ec3e763ba095b0c5ec41191336187098b5847ac3093305a94b5863fda0913070987a8c52c308bd0b2e4c58612262161973085b4c16a52e618ff68244c1c261edd1530c2d8c2cb93261860085c2411e208a10fa685c7c153e09d5068387c1c10b60d5b069d878ec774308c90bd88342267430aad06c448e861a261fab058d859344b430a6d0b494e6863fda0b130b7a85c7c113e1e551ee08bc841086178305a985c0c13861fc706138216c3cb617470b83859747e4316950b6a4bc863e4a1ec304138309c14b61e5b0fed858ec12120c090ba682734179a0931054f82d7c3d660c711310c2c243e4a0d130664830bc160a1f230546836ac17560c730b398382c1636096b0f0d836242fc6166d05318d9043dd93dc1860087fb416260b210578823c43e423f410f6187f1c184e085b0f2d8261c128e174704e385c1c11ea26410b6a834cc2d2a0dbd0b2e4fd062e1208a505898210c14860b530b818270c3f8e0a27042d8356c1a760bfb0503823242e4a0ac50bf24d9063e5a16929320c30043eda0b210478822842eda08f49620c59cc155534418ff682c4c1a06170311804c1062cda0d889020c270c79021ec297c0c270c7d021ec293c0c302477030cf104644ae0610820d0904e0837527b030c01066085b041a120dd514c0c78ec63030d5b0f8348606127609089f40c5e0c3fda0b130b2e8240c10860b529940c210c2e060b529e40c7fb416261f8306218597412060b529840c7fb41afa087d0b2e4bc063fda0b1304e187b0c16061f031180c597417060b529680c30043fda1fe9040c8e0025203175b05634c40612e60d0a9080c5bf42e3d3e01845282c4c1b6617b305a94e80618021fed046c87d643fd208190b4c87a647003165d1400c210460030ac71000c5d6c16b5) (ReplayFast.packedGroup 6 0x9091a5289e442e4e085b041d85bc2736b0a8114dac31cc10e531b58ba387d1c10b60a5b051d830ec2de20908955ac2c4c55aa20b50ba38216c2e4e091307098268c2ec60b52905ac229472322065048485c9c3e4e08a706538216c14b61e5b06ad82bec2df6178704dd87dec1bf60c470603829ec1af20c0d1e1a829e43ecd3c35845287fb4162623d505a98268c54ca1f67046c8b7243c321fdd04fc826342fa617e491eac229416261e930f1285d8c2fca1ff90b6289b543ecd3ed58569825ac2ce6169a936ac7fb41b322a04956ac5a9c134e085b0f2d85c9c118e2064926ac30042e1208a505b282794662a0ce1057082a5c2f2e0b810fb389e54744a29550b938216c2d4e3c5494aac7fb412260e1313c88368c2d4e165d042d87af43f762dc8912ac290c18b13c559d2c8205a58ab16931fe8879aa48ab1f25047c8332c15960c730b3982c6c3f962b1493cac7fb4162617470fa38231c10b60a5b0f2d87eec2e4e17bb067d8269c5b920913070987af413460b530bb1824cc15720c58964ac27d472f134958f928344c19e61ef3063982dcc16360c2b19dc85a4c178a1e64958accee43cc933158ff682c4c62ca33251e08834ec2e761f3b042d8796c2eb61fc7046382e9c4f220dfd05fe8330a442b1fff04ff87a5c183e1f7f19928ff9479ca3ee51e084ff96180208a5058982f9413660bb305a985a9c134e0ba7042d8796c2eb60a3b0b2d87cec58893ee58b9d87cec3cb6175b04638d09255cb17471b148216c77913ce594548d11259cb1fff14728253c19fa178e9472c7ffc15fa1efd04ef4fd962e120909068482bc419e217b118cc8232246cb099906cc8eee25acb1e5b04634d596114a1e85054285d3a52cb0ba104204c5963fda0b1304118cc94122536658be282aa24ccb096d05544e99618820a809532cf1941149326586838d2445c893c658f81833142c71346586f6825b450c938658f2d8309a50cb0bed132c837b240cb1fed07098ec94122537a586008342412120bb1057882102474b0df51d2c827543caa348892d2ce2443d8539a58fb6826541b4609130b9387c9c10b60a5b0bc38311c3c8e0c0d0fd682632594b0df50f614d2963fda16a70f538216c14b61727061d8384c122616f11d92c368c3ec6165c9992c30042e4e0aa7042d85d6c3f360d3b049d8f04458892125860085c2418620a3107044989616e20aa89d12c7f1c184e085b0f2d85a9c114e27909a12c2e9c4f2124258fa687cfa704b1f4d0b774a09616121f25068982d142e8a30989be2c216c10cd27c5851587992778b0af30b398592a678b0b090f928344c1b0a0b850f32497162dea0b3e9ce2c25b41b1129c585a282f842fb121c586fa8fb16528a1fec9762c5fd444f136c58589837d4498a348918848f6c412263ae110b08230a498b1e551358827543cb61f0705c382d1c184e09a706ad878ec194e09091d70899045cc208c292a2c7bcc16e60b6a94a2c375413aa09951f22c59542cb92e4586008341c3e0e085b06ad87e6c1a761e3b1622cb2a4553134459bcc8e464608a0c009422cc604194d30459d8c8aa62408b082b0f324fe1645220c0097c2c7b0c11ea278597fc87f1a770b0b09068987cb4115a368506c48f0141c160c33063987fcc2c360bf10b8685f8a6d0b0b09068985ca41ada0df10b498ff443fe52c85840082c243cd60d6b05b5831cc12e60b7304398382c18161ef306f882fc42e520d89069882b244e7125058b538309c5e01290586fa89de2620b1fff06f58246c74092e058fff827ac2c363a058bde82f8a540b08d9040c85972440b17dd0b2e4f016161225f906894d0163fda0b750fba826f46882165d0b4a826d25ff3085b04c34dfe65b9227f99adc8236277f31f250ff082ee42da123f98bf085b427bf3377906134b7e63e8a0ad29afcc7a54108125f98f96822b4613129f98fb985c2a63f30d070b838fbe610b61e5b0b538309c72f13af986ea8aaa465f30d95042048be63c6a0b41064a4b3e63f2208409a7cc341c2e0e085b0f2d85a9c184e2f809fbcc25c415012f798f2d85c1a6ef31e5b063d49de64252085b04c385a9c5f020c270f2d831ec2e0e31789cbcc270c68821ec298bcc7fb45b9208d91e3c8fee4157a3a798b6a87f742cb93279952c87c9244f30a9506ea4f1e618022dc9046c8fee42daa08f506e085c8410813fb9860087fb42caa1e551ddcc59741832084099dcc7c941a260ab30b5985a4a6b730c010ff6820643fd2165d05cc821027d730cf30f79831cc16e60b1b05b58d76417d922b986008798410c208409a5cc2c4c122620b110b08330a61731ecd142c482e62fda0d130f0e824742d25273985408588411a12b398bc782bf42fbd233985db85bf42eed2d398fff87f942fce1ed705bb835bc3d3e179f062f8797c5472210106c74a8e62e3e0c0106c78798410c2084105ad85d6c158e0c0104528363c14f21e61042087e6c2cb6085b0f2d87f1c134e2cd89aecc2c241a26096d0f368c7661b1216ad0b494fb663f36165b05ad8216c3cb6175b0fe38269c158e2cd99f008e96269b31f9b0b2d82d6c10b61e5b0bad87f1c134e0ac717c049d66180230810b308a00266b32001042048d6616120d13070582c6c1b12169304568248c5fa1215993e887c327cb30ac71d2c4b9663d22365985f0836224cb31e6d1a4c4e9661bea2f80952cc2ee440b132598639825cc1c1616f306b58916617da205906f64a16616b629011bcc4816616120ad11ecc85b426f331f9b0b2d8216c3cb6172704d389e427b3308a90f64836226b3308c714548e6663cb6173b1e084c66618020d3b0b9d8216c3cb60a3b0b2d8aa661a121fb1042048a6610b60d3a9e4cc59b414da349985848344c155a0cad184cc36242d26170b0fb98326a6e330e11046449c663cd21f249d8cce46412122ca90478834ec61c2085b0b9389e4272330a3b049d8216c2eb616a7055389e426c330b090689879ac12d60c730b398382c16360aab06c485a4c2d5a0a34980cc22944bd209e51e08834ec2e76)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x32429f21c229416260807041385f943e660cc29921ccf143f960a2b0b3987dcc2cd6176b0f5682fb260870ddb06e84810e13ea178305614be0e3fea091106da49e0e2c723e0112e885dea67073d83056848e0e11e20c089ec1c33cc3de60c7305b98382c16d63eb906f64860e6f8a1fc69f41c220c2fea09c29b41c200417e2328306a08234265070b0905f8837c41a620d2906c44920e2e1208c90bc88a40a61070c7304b98382c1ad60bed06f68ec0e155a30409581c200416120bf106f88adf42c42311c9281c2fb450060dec9481c5c24114a1fed0fcd834ec11f6174704648d6e42cba09250fc185ae2580717ed068982f0c2f8617e29401c22b43e5a3abc9001c22b460813ffd8b2e8bff62e8e08c7042d8796c3f8e09a71f0085b0a7bfb16b90428821026bfb0a8106988e7f63ce20d8894fec7fb42d860ac31f0082df45bd936fd860087e6c3cf608fb042082b6461e93cfd8f3d823ec15b20ab8927ec5c24114a0d690bb48232241fb16d90b1c4fdf63cf608fb12664ddf6148616b893bec28943ff13b7d842d8276a56fb0bf11e8e837c246fb0b131f008b9325afb161b14de8246a4afb0d130b9682fb43cd60d6b0639825cc1636091b1d3ec7f8c10260c63049185a4a78fb09091bd28ee0268fb3e0117c0491f645f20a349c3ec31b418aa164c983ec7fb416260dfd05fe82b0a6f7b0c0106308a592777b1f9b0b2d82d6c10b61e5b0bad87f1c134e0ac717804a6f618e6097306b582fb41bda0aad06568eaf616120d13070582c6c6a613cbd858485b4415a217e1045483622517b0ad30b494c2f614c6094c905ec344c3ed60ceb0639825cc3cd61f1b1a9e4ccf618e60973058d835ac6a7b0bed06f6832b44b41293d85f68f2641bd9213d86398586a7c7b08730f39831cc12e60cf30f358342c48b1223d845285d1c118e085b0f2d87fec2e76303d9e0885f92407b17d50f35831cc3e5537dd85848344c3ed60ceb0639825cc3cd60d0b0f8d8977617da0ded0556832b46a6121dd86008298465d92edd8b7a87d7a6dbb08a50f428244a75bb08a5058987a1462c122dd862882ae279bb08cd0bef4b3762dea083e9a6ec5bd43f1d24dd9fe687f1a71bb325d1a324a3762cb630dd9ac68f80241bb170b12ae4fd763cd62b5d06b54dd762e4e09a705638d97256bb0c7304b9821cc1c160c0b12ae4d57612460ad292aec200416120bf106f885cc41162391c972ec26446039365d845285a1469713a5d8f6e8597254bb09250b5c4c97610020b090f3582dac18e60b7304398382c3de616d10568837842fc209910b488362414ee1e6f05404f67612da099104f68951411a1399d842d85c9a533b1f6b0639827aa433b08a50b428c2e44571369d840082c241a261693160682c6c19360a81063987dcc19e6170b1b1682b42413b0b090bf6836c4155a0ac9049a8325415ba0b5d04094f47610020b090f9882cc4723b0a810b3883622623b08d10564836c27c3b0cad05694b87610b61747130ec5a9c74b13a1d8b4882a02543b1fed04c687b7417453c1d8f928348c1a8a0ad2920ec7994703b176b0fb9828aa603b16911ba6480763fda0b1305fe87b7c2fea3f851cf682b0a67db0a4304fa82b0a7bdb0b5316f6c59745aca09a692f6cc534136939ed8fe38a7b610b61f9a98f6c229418860d25066185f94144e0d5b05034abb613ea0bb49976c5e84108122ed8b818b63279db0c010b84830c4146217d7041b8375c4eda298117624bdb610b6174718fc49db6114a0e090b728282266db1fed0589837f417fa0cbf0b1f8bb142fea17071c3282b0a7cdb0ad9045c4b9b61a0e085b0ba385a9c7c0231f89936cc9944389226d8bc787dbc615a346d8bd08a6b248db0b090f928344c3fc21e451656833cc3de60c7305b98382c16360c2b05b585a4c3cca163304128e042535b0c010ff68205c1bae1f1f0fbb87b7c17be178f063e82df414c238009656c20042da21fc106684e2b63ffe262d04ef4c2b6114a1fed040b8375c3e3e1f770f6f82f7c2f1e08df063e82a1416fa2ecc9296c7ffc18fe0a4f0b7e82b7a425b08870bad859ea5c5b1fe904204d8b619220d889316c7ffc3d2e08b7060f831fc129e08fd1de64d0b63e4a0d130652835143df2202d8b3185a4a7f9b085b047d4bf361bea37cd99328d6647d893bcd845287fb43ffe09ff07078297c3efe094f055f8277c150a0d610f3e8bb366b32165c9b66c216c3f7526cd8fdd8216c2df52acd840082a041b4208730639823ca699b0c7307054933615b21f389c66c2c6c2d2528cd8f8d8cee2619b0cb106e448336198a0c389fa6c216c2e8d2f4d92e88f8026e9b08010584879ac16d60c7305b9821cc1c161ef30540836243dc216d098a6c270c429b1687052d8209a5c9b0b53042185b0a4c9b0a4316524e936155208250b494c9362e1208a50b54836a42fc9344d8ff682c4c1b4609a311804c1362e1208a505e4858a42fc9378d85898244c1c26389104d1824cc118e2d8d85a98d6363cb609a692c6c2ee43e49398d8f0c82362531b172706538216c1ab61f9b0ba38ec324d1b1f250bf68344c178617c30fe18373c18de0caf04e2838143c8a0af90bbc87b2c18e60cca9386c382c1b113b0d853d8dfe2561b1e910b398352c2e713d0d85848382c1516266506c44e43610022c0d1a4a82a0415a20a4106684d83615060ddd046c4e8363de6349505b985acc18561e649606c7c9410e61e730639825cc2f961f1b158a4ffd61b321f630ffc4dfd62e8e0c7b1bfc4efd63fda1ebb0fdd87f1c11b20cc31afac37743c3125f5860087d1c158e0a5b0bad833ec16b630f5042049bd611060c389d7ac7fb42e8e1f47042d8296c2e4e0b2707098e3d6117a1ee2947acbde4184d30f5860082ae42e4208b897bac935476ea179718b24edd6114a1fed05898d1d41bfa0bfd054b836742f26332507098d9d419862e75853c8793a6ceb1fc706138216c3cb60d270b1d8fd943dc52c7584bc85de268eb0c010b848f39411c20ae10f4082e043f121649155a8c6d47232) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fe111b18ef142fb1385b845285a846156205b8b4287a3a7f3708a518cd8325c166e17ef0bdf82bfc3d9a259b185585a142c9d259b90ce8593a73371ec315598270a633708a51e4d82f442cce1f57051b826dc3d9a329b8f428f4ac5ee93c9b993585a8477d60857058f82dfc1b6e09cd13358270c4636174f1d8dc2a1411492b1b840087a8454d5231b8ff685d3c40363c1b042d85d1c2d4e244b178082c1c110e0a5b0bad826ec2cf608d917d48d7d278370c010fdd8341c3eb20dd504ea8328465f1201b8fcd82d6c10b6175b0563884a277d70b130f6688bac2e2e1e3706c9899ac3d8609c315758bbac10b6336b05274bbae3f3617471c488a11448952aeb845285a14149d22eb845282c4c7f960de7066b82e4c4cd63f6b0b428263a7ed7098f0f618270c66d6085b0fcd8b4aa66d70c010ff687eec1a0e0bc7046c87d645d8a09d506ee82af419422d010541499ae3f8e29ed14e54a9ae13420a809935c30042e1208a51d55830c43c62094906a485e241b6e1ecd0f4282c4c3eda31530f618270c6f1a17270f938216c14b617470b538311c3c8e39791a2682e341ba61fac9d55cd4ac172e1e1f0f3f82ffc3d9a08a511958c2ac2d0a0d4e9855cc54c3d86378d0b938329c10b60d5b0ba387c1c7d89232b90ce8353a7a5730b91fc24b4ae2e8e368a9a95c5c2467722c0d058d85c6c3e360c9b0639859cc12e61f730679832ac10d609ab0b85820347b960b490ba48215c3d9a3fcb99658bf2e62a61ec31bc685c9c10b617470b538be027b970801058489b2c2ec21f610fa84a72e3f8e0c27042d8796c2e8e1707122549b2e6aca22ca9d65c5c1c70ca09c29965c7a14114922cb860082c4c7e163c8b1d2585d1c158e085b0bad87eec1a0e1fc70b9382d6c3d862e4b0f668de3410a63f8506ea83654131e08411d7a826643eb12e4b858f827347f0a35989d25cde2c163e384b04e68b12a78971e7106f84b12e7f0a34f91225cebe41801384b8fcd8596c10b61e5b0fe38269c5f01378b8f668f62c3d86368b1c488e6743f353d8b86138c54c3cb608a707098819410c61eaf05b8859b41299368b8f618e244194e0d5b0f838fe147d893c8b858987e4c16fe1ecd15f987b0c7016390b06004fc2e18020b09058983624199233f30fc982dfc3d9a2bf30f618e02c7217174705638216c2eb60a3b068385c9c16b609131fc28375413aa0d950f468210411420e089c05ce2442e4e0ca7042d8356c3f361f071f6288ae4149d2bf398f987fb267e71fed05898bccc4f661ecd103982e4c71e631f38fe38309c10b61e5b0fcd85d1c1a4e17070453881941c261ee30b5e8fe1413a938f38f618270c3ffa31730ba382b1c10b6175b068382d6c7f0a2ec506ea833bc2e2a16f50bf08d264126931739c4885c9c3e4e0ca7042d8296c1ab61f9b0be3829ec3e0e387304c78db0c632538738ff682a541a0629c29039cc54c3d86378d170e85c9a4f670b13058f8d2cc138631b304638796c134e0b530b8188d8c167d31b39d2c85a9c134e085b0f2d8596c456635929559c7c0c16062f429159c8ae442513cb38b818340c5e8534b38fe38309c10b61e5b0fcd834ec782230329799c5c24114a0b13042987a4c686637930fe38209c184e0a27042d8296c3cb60d5b0fcd834ec2e8e0dfb063d8281c119236c3059285b146079343385db8ff4c6f2634910fe34c0ce139a3f851fa14ff4e2e120b130f6c8a34c63a61ecd185c8c54c3d861f331bc68fd4c2e4e229904644c74e2e1208a51e698de4c3f8e085b069d82324164a279317294f34e3f360b5b042d85d6c3f8e3e589469c5a9c10b61fc71bc94fd4e114a2793172987b3462a61ec31bc687c9c114e0a5b0f2d837ec180e16c50bf24c54e55c23a251e588bff25ca717cf04e68e94a4ca7163d044e4e94e10020c0111b182cfc152a379306138796c2e0e0be110e187d4410820a911d324de4e10861ec293c9c310c3d861fc7042d879ec11f60ad9116e4d64e2e9e1ecd185c8d48c5ee931939cd282a0a4327361905f64fa4e3fda16a704d38216c3cb61fc704638a38413853c93840082c242c360d1b063987dcc10e60e0b05058362417e20df106988fde256270af519c14cc4e1a261693058d831cc1836161b0b518204a52270c43045c4c44e2cda1eec9089c7f8c1026092319094d84e113a0ceb04b987c6c64270a630b494884e113a16930675825cc3e3524138fd089d6270270b090f928344c19520825162a87bb26fc70801068985d041182168d0491896827bc70b090f92822b43e5a280306c4882e4104a2f229f71c5fb41a261fe3040982c8c1246089d0fb5833ac18e609730f3587c6c75521eec9871c34ec67e2173b0f9d8796c2eb608c705d38b58a66c70ba71cbc48d8e2dea3bf89eb1c7a441b112d6398408e5e26ac71e7b047d8f9b272c70b090f76859b41b120be10fa84b98e3f360b5b042d85d6c3f8e0ac718408270a78c70b2304098d18e2c360d1b063987dcc10e60e0b18514fe8e2fda29a3063987fcc2c362c03044e833ac15d609730fb98342c2ee6255c94d1c5fb410e60e0b0fb589574113a0a0b160187dcc1a3532a384fa8210c11853ca39ffe87fb25947167515914d28e161220a30f924e28e18e6161b0bf14c28e1416255c9051c382c4c222f23868982c6c13361e330b494ac8e2e121f6d0b5a826d4145217ac9a91c5edc12ae3f849c91c7c6c150209730f394848e3f8a16929f11c20042fda0c15070a879bc2d3e23a09911c29b4417122238521832e278470801058485fb410e60e0b04a587dac15020d89044e85c64195217389de1c5c242d6a09b505148d70a7b870a43055c4b70e10522aec9ae1c2c4c3eda1ed30bd64a70e2cba0cbd066a4870e18022ec50690833526d8722b91bfc49b0e2e221e289d61c2c4c2e220bad19a182d4a79870cbf100e8273466d924c384d38796c2cb63f8513588c4227e8726b11a444bd0e3fda0b13042185e0c7bd92b438450823d2668731ed1f218296c12f61f7b107e4950e16120d1304c4832243e26) (ReplayFast.packedGroup 6 0x228f8b8485f243e212c8f85ad8d3642eb60ac71447c7fb418fa26969047c30042e1208a50ff682c4c3f8e082705138216c14b60d5b0fcd8336c1a761e7b04c385d1c2d4e1f7b050382104119216d91f008a03c2f0608430b2e82d4c103220cc9407c3004114a0b1311fb8239412ca0cc505a98f29c16da2b4291fbc5c24114a1fed061c820646b72165d06aa823d43f521ea905d485f942cb20aa0957bc30042e1208a5052189ddc3f8e085b0fcd834ec11f60841046487e442d322a5c93bbc2b0c18fa29fc95bbc229470ee176506728f8047cae16a70f538269c174e0a43042d8296c3cb6175b17fe85dec19f6165b0f9d878e465ae35b90b5c4e1de5b6e3b9710cb85b0c1386085b04638290c16fa177b0f2d8bd0c1af6298696dbc3004114a1fed058987f1c104e085b052d87e6c1a761e7b047d8241c130e17470b53832ec3ef60e070b4387e9c61ae3ed717eb8290c746e1e390ff4820646b7208410b2e8920c2d720c7d06b28349475860b5305da87f4c4d861e8d0fca4e8de2e1208a5058982594118a0cc50b5c8232416a616990f4c82db416aa08f497ebc30043fda0b130b6c8939c54ca0a3905a987fa41032084305b6821042cba0d55047a4fb5e180232d70b6c8939c14721f9117164cb5e1802170904528214418a20841046487fa446cd30d786008229416ca08e50b1c878e42db21fe91adc8290c7bf93d57842d8296c104e3b9692abc276c17b6085b0bad8589c772d3e579f008ea5c1b4e16d906ad82dea54af1747046382b1c10b61e5b0bad8276c2e760b5b18cb4c15e134e0ba70f2d85d6c2cb61f3b18cb4ee5e2e8e16a71f008865a472f1fc70b138216c2eb61f9b069d82f6c632f37bd14434865e3fda16c304e187cf44d2f0b7d0b2e4ea5e114a0ce513c14ca5e114a366705894f25e19421774964bc5fb41a2608130ff185c8c1a46166304b18884a5e2f17ed07058342c18e609730b0d833ac10261fe30b918258c113939178678821a2522f1f2d1f6a87bb2422f1f6d0bd687c441769361784008344c47ce3c170b49832c472453c1784008344c5bce0a6d04088e48c2d2530179a66879aa402f1eed0f358bf9e18e61f6b058d8bc8c113a1e830b4948f9e16123ae706894b79e16120d130536859b42d260b1b064d831cc3ee61f0b0b858c11a75cf0a6d0b368c26265cf311306c448b9e1a763b27042d87ef46c0d24e78b84822943f8e0827042d8296c1a761e7b0fbd823242db208c50b1c48d9e118a1e389eb3c5d143fb12d678f22879926acf0b090f76859b414da0d891412832c410220dc89b33c2ecc13660b529d33c2c243e4a16c9045687d14128a31869a33c2c2416521f2906548c49c3dd920678ff682c4c1a0617031ef649e9e16260b530fd182d8c142523a78699823d27b4f17090589823242d8a0cf10f498274c3dc60a129f53c5c2416261f6d0b1485f4c2f592aa79e0883022654f1e5b06bd82b62794f0b13055d85a9c10d20b6d05a94a29e3fda0b130b2e8f28c45da08c69b93c2d144e4f08ad06e44ec9e1a76173b042d8796c3f8e08c712934d49e11461f0c9293c7fb455f6097d0b2e4c49e16121f250689823b4115a1f2d1d2683622544f2df90f924c89e16121f25068985a4c3d5a0a3304e487992504f08a50f428284a404f086b06a64ff1e2f6a17d497e3c380c3fb137c7840089c1c16113bc784898a5ec1c2533c78439879cc18e609730f358971e3e360bed1d23837b2638f0b1b06b58bb1a7d8f1f1b1763c2fb41bda26c785848344c14da166d18ec48b1e110609c310a68be0a698f1fd50fba4931e14862f849c63cdd1c3fd928c78452828e43c7216d904b28ddf26e8f1fdd0fca49d1e161208730f39831cc12e60cf3068585b445cb20ad09ca3c2c242da20ad10f708861a7c8f0b0906898cee44bb9264784b98a332748f0b091e988344a648f33b905f68cee46bb20dec9a23c2c241a26082d061685bb2608f0dc906c44811e2fc20aad0f1a4be1e179a39869bc3c27347f0a0dd49dc3cbdb41a0d2b8785ad8a404720d2387854882a027b0f17d50b1a4b61e3e4a1e651c0e82fb2730f3f8515dd4a61e2db22a6498c3c2a8c2d19218784c8836227d0f388710944ba1e161208730f39831cc12e61ff306858821a790f080105f8837c411623f789c43c216c4c39288786008cc1c2e11208785f8837c43ce2173106c449c1e17e20df104b88d7f2660f24fd06e8827441b220b911b8c82102720f1f9b0b2d8216c3cb61fc704d38e5e26c0f1fc7157d4981e18021fed0fe38209c184e085b052d8796c3f3609bb063d8fe145b9208d91b6188fec2cba1e1904de837042da923fb860085a5418323bbb0b6a497ee180223650ff64a7ee3fda0b13068185c0c2cba1fa305a982d8c18252afb8f618f2cc138522fb860087fb43f8e0c27042d8796c3f3617470b838375413aa16950f4a8597412aa084099bdc7b0c650209c29ebdc8eec16252d7b86b08d48a6af716d104f082f846d39297b97dd87fb262f71fed0fcd82d6c5cc6085b0bad87f1c2e4e0ac70f618244c4f760e129a3dc7fb412260e13189d85c1c3cb60c2717ddc7b0c138627bb845e8e97277770ca104204aeee162626bb11ddc5d1c118e085b0f2d87f1c2e4e09a718ddc7b0c13860913070985b4c7ac126bb8ff68a0ec10b616a7185d8229c194e1e5b06ad8309c3e0e3348985dc244c1c263ae1189d8a3d43d85273b9b1d8a0ec10b60d3b0b538f0445c76091307098eb747596313b8ff68375477b609d4971dcc8ec1801363b860085d1c118e2ac913844c8ee194e0aa71ed88356c2eb61f07049d8cac250771fed068385c9c1baa09d504898384c77b70bdd0b5e8597267b70d6104a748f6e3fda0b130bb187d8c78a125db845287ffc141a3cdb0f4b822dc183e0c7f06ff87b343d0a32db985c8fe1444293cdb93ad85f9c3dae0d6f0f4f82d7c3d9a0d8f0452886742d0a30aa93adc2c24114a0d131fcd826143f0a1eef068f87b3470b6205b18a987b0c1386378d0ffe85c9c10b617470b538e5e411de)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x56c18f668e27acd832e05192c8c412f58308a50b6f85c7c150a1f6f056f9c302c58327850fba50b06767e0ad104489d30441be1f4eba60c290c157224dd0f615130619e61ef3063982dcc16d62502b860d83041bbe5940b060c22943f663e010b538269c10b61e5b0fdd8596c118e177706ef85c7c3e4a17df10ee8b72411b2345f12fd8333c2c5e0daf106f87914160a794184e28b17ab2837e410bbb837d4591e22b939208f6fc11ed7e41b1c0835847b7e3b3f3520837d4591e6240a320c273464ca363b10e25a9062fea2b873920d1e04c8815241854a8de1ac4835c81106f90404159e086d13268a4147e9a1fc6b220cee1c55f61fc704138309c10b60a5b0f2d85d1c13760c7b16e4823649f0323fb1fdc878643d2a16d4a3c0cfa0c3f8e0c27042d8796c2e8e0c7b1b6158e0610020b0938c08b6fcdb0323f9056885b441bc20a810648836241c160c730f358a4f2e3033b3f0faf8837c13ea0ccf164795a0455f54e818f359cc02ed030e0b2e4055a0643ba1fc706138216c3cb61747063d8d17ae5033b03058454a06159616730f0d50a0658be20debe40ca7143e495c81858485b44a9023658ba40c27d456ed5481840082b442da20c9104f082a02d1031f250f328b61c2f960c2b0515831cc16e61f73070587bcc2ed6327906f651c0614f217b6bd80ca16443b95b01870582c6c648d4b01853c85e3ae6030bed06f687cb4115a23e6be80c342c1ad63ec6b680c2fb41bda1e6d2280554063ce6310119e35140612da3c04bc80c7fcc18160c7304b982c6c1ad633b91281504061c16170b063987dcc3cd60c9b19dc837b2cc0327a70b2e518063fda2d6f10a7568063fda0b13043d831ec14f60a5b0f2d8356c2f8e0c27065395002e803480106615500690020cc305c1824ccb003165d0bee8284a90031fed06ee820e4150560018f4c87e0c1ab236cd1ab14dffe3fda0b13064e82af43d7a27a7066185b4c142535ff8fdd8fbe418f539ff8b938229c63ff085b0f2d85a9c184e3c2e9b7fc31cc12e60e0b058d835ac648d22ff8f1e8227279ff0c7304b98382c16360d6b1f234a3fe114a0d2506218f5fa7eff08730f39831cc12e61e6b068587c6c7c8d237f8ff087d7a7aff36fd19f88330a6aff08c71953897d272ff1fed0f5d85e9c3c3217dd0fe94b9fe135a17031576499fe2e1208a505898259416ca1e250b1282d4c119217031b474a1fe19321738983fc2c143f9d207f8f9282acc2d661ea50bd2831945dbd2bbf9b418ac0c150123bf86e68f77a7b7f3bf916dfc33cc3de60c7305b98382c1636226e90dfc7c4455d93ebf863d8796c6d7f0c271a3e49afe114a0a990512822e2657f1f250b508ac6c2ea2345f0fac823642c5e0ccf12fd834143c8a0daf04e28b032767f0cf30f79831cc16e60e0b058d82dac5d8d253f8439879cc18e609730f358342c3e362c3e9b1fc33cc3de60c7305b98382c16360b6b161fc27d47c8e1f5e921fc2f841b91383f85638d664607f175b05ad887727fbf27df0fa68af7c11bd27df845287ecc79b92bdf91ef8cc945bbd23df92af8f3727bbf255f17ba4b77e6b3229551e6e4977e43ba3a1104d34a77e182230cc98efc200c11460ad29f6fc798c70f92edf986f8d5ea6dbf16d111fc837846d392adf86018a89a65bf1f25050882d141b912cdf8639825cc1c1631c69c6fc5bd455f61f5e986fc997c3e4920df840085b4415a209e111c349d7e114a172704538cd7e10b61e5b069d8301c6079355f84e2836ba4abf21dd0fcd8596c16b6085b0f2d85d6c3f8e375c932fc33cc3de60c7305b982c6c18562b14962fce8343e49345f860087fb43eb208d90f4c85a6477713f9f84898384c3d7a220493cfc220c1802170904fa88b9c55f6229f1c3b8ae1c2e220b1104648b3e4411d3e9f85fa8b53a5d3f0cf30f79831cc16e60b1b05b58d4f2453f09f51c3b85c4416222af6924fc269415a5389f9ab78ec7a513f266b0f618bbac10b60d0706ea83654575d3b1f85898987c1b261f9305278d87c6fde09c30f618b87c15bd311f8ff687eec178e360c970fcd9bc66d5361f915c82b7a4c3f221f1fb788ae43ede2fca910fcbf2c2e120b1304228311410a63dee940fc5974194e0abd06ad829ec3eb137ef8fe38309c10b61e5b0ba38349c4edd3def860087fb43ede2f6f1b4587b0c2e8e1f47042d8296c1a0e17270f7d82c9c1baa09d5070983654197a08410650822845cdd30ef8fa585b2c58e93f6f84c78bf2a5edf315314e587dba4edf1fed063d8229c3eb20e1310328b5be3d7a1ee29ab7c7e6c16b6085b0bad87f1c2e4e0ac712d24b9be2ff21ee29b37c216c5dd5266f989482c4a74df0d410b684a9be114a1e8517c3489be16d63e469e37c34ec2e761f3b042d8796c2eb61fc7046382e9c68f92faf8b2d8c37469b127af8b2d8c37477792baf860082754438a1e5514004b6be18021fed048a834542da929af8f9285d1414060ad29f57c344c10e61e730639825cc2f960a6b0f358586c3e3608130ff18788c164616931913830cc3dd92f2f8678831626e5f17e90fec49cbe16263c2f05a98209c2e060a5b0b4385ad26a5f0d130f5587eac1636164d0b498248c10192e2f840085fb43ce60ceb054082fa41139222f9fc787c92785f337b05894b0be1612224f0f92490be2fda0d13040e8318c2d263313058d87c6c19360c7304b987dcc3fe61e73106e4b73e2fda0d1307058342c2e160c7304b987dcc2c360ceb064d87f8c10260d231b2748b3e3e4a0d130b0d8ce3c18e617451c664a33e1476163b042d8796c2e8e16a706138a23c68f92b4f868d8f53c3ee60a0a9ea7cf12c79252d4f952b88e5c511e347d0b538edf460ad214f845287ecc15fa0a129b27c5c8c2d260c63044e4a93e3e4a0b0505574893e2c36244f063982d144e19244f8f928246c671e09730b34881127f1f09c5164b8bc5c1236393104b988112671f0b090f928586c12360c7304b98382c105639311b084863e1b821e189f47c2a1c7aae16869b47c30041a220bad0f148270455d9) (ReplayFast.packedGroup 6 0x98f067782f341ac2317b1ef788d8c2dea382516df519c6d8e27c710f1b830fc89620a0d11b185bd4484a2dbebe38d2ac4591e2d7ab638c255c149e4be0ba38c22943fda0b133dd885c5c3c6e0d930527829e41ac20bcd22188a27c45f609c3068197ac410b61747140f8d1eaf7631709045287fb4162672b13b5882114188a0cd705c98214c131e0bcd053c835848862317b1ef788bec13860d030bc1859742e8e085b2f58c789c2e4e1fa31b6e5dac6114a5ab104f2829e412ae6d60ad58d08c45af64ab185e68aeeae5631709045282d243ece0bcd053c8358457754cb1936683012e963274722608837ac9632c8f115c512c6ad821f3ebc58c2c6c19360c730fb987fcc2e167e90b058c5fb43ffe0a3d04c157cc6b0625030b798c344c14da16931b0b82c6c15220c73067987d42d6630b130fb687ad4136a0dd30bd650cc613aa0dd50f2a8d7e2da6317090452834ec157608c90b128e45af26308a504f2996447821493194ef83622e26308ad0f76544c610b60adb05438591c422d5e31845282f9461c63c10bb18c79ac16d60c7305b9821cc3de65c80b518c22943ffe0e0f0fd98223ac4630cf10bfc508c62fea2b86be18c5c242d4e0ba7042d85d6c14761f3b13c0510c662f670e10f61560c61ae20aa8b418c20046ace23871cb1540c6150209e10fa8500c63d221738bfe8c7ffc115d5fd18bad82d6c7f094fd18ff6829f42efa165cb3e8c33f43eed47d18f7a878faf7a30bcd1fc28b8ead7a373d1045252f4617c259d0b9e8c7ecc97c153d184a283622c7a32dbf1f1e9b602fba308a50f7282f9449863e00bae8c269c74223f84b2e8cf044e3a21ee3070956746156262d0b4e8c22943f66329ab8e8c5c24114a08851e3e5074610020b09058d87c6c19360c7304b987dcc19e61e730b8582b4447f216d130c883622c5a31f2504a289c9af9a31fed06ea827542d2a3e44ba68c7fb41a061703330051346114a0c85070988f6c122548d184598860c3d8550d1840082c24797a0d8904f683244736a1e6abba8cd28c191d57518fa283722cea316f52da851d462fc67b5186ae87f8ab6a31f2539a892d4617720cd0b9a8cba7c1a2553519ccd87f1c184e085b0f2d8dfd2daa30b090689825b43cda3098b2a8c994c102545518bf687dac45fe4950b4a8c288414a949518f5582034474151518b7a8fdfac2a30b09068987ffc68ca1e6b04b5835ac18e6167304b98382c163609f30f1582aac1bd60c950bde8204c3fc60a630b498348c195a1f53104e824d413e217e11cfe521462fda0d1305318798c2d261e23044e57e463fe63cff060553e461a0e3f4d1a7c55e4616120e0b10c38f432f7231fed0f3e823f42cb94b91868982fb44d520decb1c8c35f43e860b430ba1821f479454d918fff8277aeb230ad11ca38e872cb230d3b0b9d87cec10b61e5b0bad87f1c118e3362b0c8c324483230de105405fa46199a37c6af48c358c2fc56e918594836229d230c730ba5825e2ad23080104b5835ac590a3f5d0b39825cc820209f306058aefa8523088317c15f246783a2a27049a835043d61749184638e66455c964918fdd831ec14f6085b0f2d8356c2e8e16a706138329c75c23add06615bc467c7a7c60a788c7dac19d60c7304b9879ac1a161f1b19235ac464afa3ee2a588c27145acd73118ff6897ec6ffe1ee32c005f44615321ee2ae88c2e645b916d11856a830043caa0c0d042087ec42f1a0d8d04d682e8a922316f539708227aa22316f5044f8f1bc55f61fc7042d85a9c10ce5a1106b18e28ca7c17a118f91830bab4230b090b8482294162617532af08248c3e5a0b530436859b43e1a084306d582eac18e6167307058786c1b1217e306648218c11920b2504595bf86153e4fe186899cc043cd60c7329f09ef862e2655e10b3688d6297c308a50f4293b02a7c30d13058d8c84c7c457de18b7e8363abbc316f516df82b429bc3092311f35d78615ea6d00aaf0c7cb4124621590f765e7861646089cacf0c7e3c2c9e0d4f0f2b8d3747b7d61e1845287b947c0216a704d38216c3cb6165b1e0d59b86160e0a5b0b438311c124e2a1d0b5a5cb86152a46412870859847f0a1f9b04ad8216c1ab60adb042387e1c3e22228f0606836b41b1970e19fc288beaa1c31fed058982a54139a464112618fe143f360b5b042d85d6c1a0e0a870fe382b1c19aa2e7f0b2a82d4c2cba0d0319515b586179a24c32f308fe143f360b5b185c882c410b6175b0fe38789c2e4e0ac714fd8230abcc3363b1b625b9863eda5a610bd6836d4128620673d30c59542ee95a6184e68bb12d4c308c7046c8b7246ff24f80b130c2dfc8c8209bebe30c5c24162660610422829141bce0cd704bb82dbc3c3e091f283085fd485815061bd608263ac0c309f50ff69368410ba0c5d06e185e5c3d6e0bdf1d9f976843f8e0c27042d8796c3f361707292092f043d7d5da193268837c179d4da1860087fb4ad421ee904f482c3c3eee3b3f05688224441be1fb713268937444455ea1845282a141ab14ea18fdd8c7fc18f556a1860087fb4e9420d1504af9ca82d5430d0718ff85c1ae5433b3f056882244b90220df20808233c10da24c6ba50d2284f14154a18b8b878dcf5820a4ebc50c205c1bae7ac10bc7522862e127e21319085d24172e3b8715c38abec3f8e082706138216c14b61e5b04c385d1c2d4e1687063d97882c643170905899c4843c5a0d2d0f3f8ecfc15a220df044887b3c148662c1132652486160a0b2eb890cee1c570e63c106a79e082fc4316b72810578861802170904529e08411c20ce10b709b0843c2e44c10fb382a141ac22dc91a02821b482025c80b610c7fb4139a0a95066a897b42caa28e0bc10d8f04a4823b3f25e08213ae0431f230bf1540862e120d49157d8309c3cb6163b1d9f8255c114a0a8506b088494139a083725e0dcc043cd60c733b4058f06114a79c1054285c24162659410422829141bea42c0a2e0cb974da0179c18bf68344c178617c30f0f82874123a3b1b336082ffc1bea4ec1953782f3462f5)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25fb1aaf59766114a7859042d87e6c1a760bfb1e0899b64184e0a270f2d8356c18f60a073e2c87b142fc966d984529b3642fca275f04038301c14b61e5b0493831ec5b925e99046c5b366161217090f92822943d8a7c59043d831ec14f60a5b0f2d8356c3fb60cbb0b438249c180e1e3b06539656412520b890b128c9341b5e2aa70b17831c43c8a0e0506209d9a4559a33b916568326c17c21f730b8583622b2b317090ff682c4c11920cc9360c8300416120b1305a985c942ea623e72080836243d220cd104f087f84559a1f5f0be0899fc10817c598f928b72411b225fb0b17836bc3c8a0e053a8c5e16618021709045282c4c2fb60a3b0fdd87fec3f8e1e270b938b72411b25e99062d8596c14b61e5b061d85cec782217e524cc82e24f3322aa70f60820a477ea0d430f998e5fc16a57999860087c8413f216f0a4ccc30042e1208c9192690666554e1ec1063857a6610020c010f9287fb44bf6162f1bff836bc1c0a1e450b2e82714ecd20c190b598cee410820b1b0b8d8326c2f820c730b3987dcc559a1f0b0b4585c2c14821641316897862fe331f250b538269c10b61e5b0fdd8596c118e2dc9046c8d17c425225fb0667833d42c5e0daf070287914138a7519bb3485acc67720b1b0b8d8326c18e616730fb987c2c2d16170b25e897866161223e706c487a444c495619958d914a4a2a2178f067a8e37c3ebe201b0fe393a8410b61747195f570663f460a12b60cc7a4c16661f3305098330c3dba1fa2bc0cd77a419ea253f337485e3ae0331fed0fcd8316c16b6085b052d85d6c3f761727059382b1c5b9208d90f4c82a642cba0ddd0bee8306451fe1ee31413577a683d2178f045285a14f3d265e98b7a96ba43ebd79e9a29499ba2b3d31fbb063d8216c3cb617471282587a6eb220800a0f4cb53c2f1d7ee98b2087ac2bdd31e510bec8376419ba0e02ab74ccee4fa0166e98f9282ee440fe7ac0ad74c30043fda0b1304fa93a8473fe2afb2bb487f1c104e0a61042d8296c5b9208d90ba385a9c2d0e092706e082b041832165d3a6887af44f4e2aed0f698a09aaed30c010b84827d49d4239ff1e378abec4f3e28cf15c387f1c104e21dd04208216c14b62dc9046c87c842e8e16a70b6d87f6c1c0e168704938e31c554e74d1063888a3c5b8576698f9289074e6016669866f911a419ea1f6f06eb8205c15be178f045285a147af663a926548796c184e38deaa34c5c8416e964698b538dafa88d30ddf04529fea417a216670fab828dc3d0a7ba90f2b5fea66596178f3bd487d34b75177a985b08299c3dce0d173dd4c957cb1515ba9a35490ea41bae0adf040b98ea63ede255ea1d4d4aa4cd526aa924d487a7c2f7e45290f92966a4177254a0acd4c7c9414ca207ea4d4c205c3ede58a8a8d4c7eec18f60a7b042d8796c1ab6174706138329c778d66a9bd5485c228d5316a12e545eaa612920d4938545aaa613ce1eef04c2962a2a5530d670b2b859dc13ee58a8ae54c2b7c3ede44a8a654c31ec114e2dc9269482362895370a9040b962a6c9222dc9339482362e15321253248828ec12762dc9046c8216c2eb617470553934a2ce530c013a48934a42e4e0aa7042d85d6c3f360d3b049d8f0441a1253090484534a67f3e1fecba94c36ac10d6275f1bd8514a63ce626472a80564a62e5a23f906f082fb4602e50d0b094c5a4c63be089cbf14c7ffcad920cf533149a8a41bea1f7eb314c7ffc59ca174f0b7e837fad4531fff3e14837d413fe0e0f063f9b0a2f8531fff06fa8297ad8531f25045287ffcdb921ee506f2837d43d2e08b7060f837fc129e32970b538269c10b61e5b0fdd8596c118e22b91a2f823643eb209cf0457897ec3c8a086f04e283814581a4280b6e4c7ffc9d9265c906fa8307acb9308a50fff837d43d2e08b704a785a14179a1fff2f648f6fc8fa15ec98fff87d34b2114ec98fff837d41bfd56c9845287ffcb492088f0baf82dfc10ae174f06ff82c7c2dfe0db70bff85bf414f2356539a4992c4403650c90ba69c904167e25c51edf543263fda7b490ba38216c3d761fbb068387f1c11b209c306ee90bc2f6932129042d85a9c9f2223a4b9a4c7c94114a0cb305f28f8042d4e09a7042d8796c3d761fbb06838596c118e22b90b57823643eb2345f0f22897ec2f9e166f0702827148c92174d126151926d1024f8112e256926114a1fff16729a42413fe1e97045b8383c183e0a5f063f87dfc129e1685242482f94652e0bcd126152126114a1fff2b4482794809317b904e7830043e4a1fed0fff82f341ac2363b171d8930c115e283b04898384c89a21e45042d8588c6276086f05dd87c1c110e0e0504e28356c2eb61e3b0b3d824241a120931122a837a42eb21ebd0f9083162ad130c010ff682f341ac2363b31848216c3f360d3b33b88f04412260e13189d82c1c3e0e0887052d8356c2eb609bb0f1d859ec1a1208d90f6085f743c317f0991b185bd4767d6f09845287fb44d7e0a9905128590c7efa165d04ba8fc82961308d90fac94c263e423828b184c30043f760d07141d823643eb20dd504ea82b1c1b820ca119ac5642665b60abeb484c3004114a1fed0fd9960242dd21ee904bb82fdc181e170f04ce85edc14f2168506ac821ec18f60a7b052d8796c1ab617c706138329c13864ea1058982a0c2da60bcd048956026180208a50ff6957c41b021e9d05c7829e42d0a0d6131f853fc616260cd5068385c1c3e0e7bf1842d8796c1ab616a706138329c637563f196d782c1c110e0a5b0bad826ec2cf6398caaf8c22943fda0b132a78837f417fa0a970b9b82a743c9e08c3053c85a143f8e082706138216c14b61e5b0fcd826ec18f61707115c82364179a42f186008863c1ba95cf18baa87a54108217210bba553c6114a1fed058991dc410460c2305298594c2f2e1eb705a785a14429e6f718b938216c3f360d3b33b8cf044f7a147718b848cb2ce8e273710ba49cac2e6e308a532b8829e4131e0957052782f34b3c269d10fa68213acae317090589919c43e92084506228335c10a6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x59290b6859c56591e22b939205ec568b822b12ad8ac5a84a82a0cf5288a5cc563cf216f8a98ac2c243e4a0d1319dc9e4543dda166d0536836242d2617312ba85e456922a0b08ac8ac7eec7e9a35fea48ac22b473fa3126a88adf854179a16f522725f8562dea4e15310a9f0529c2b08a50beb87a14179a2125051d878ec10b60d5b0ba387c1cf9a16215845287a14e5617c15b5e88229413ca0ae505e697982a82b0801045285fb4bbca0815060a828541c2a17e70f6b835bc173e165f0f4282f345eea33d1054f8972467722b71058d85c6c16ca08e504f2831cc2ce67528aef2d0794172e16b70f0f822943d0a0bcd06fa89cec13ca5e60a4f2c229414f27ba8a8f2c2004148273a4a0f2c7c9417726ee4af72d454456356ee5a07282f3489ca32cb21b29b3943f1e1f670bfa88becf26224c3171d8d8ec75ba3ae104615b396114a0a793dd48aeec2fea0a16a272c229419ae098f0b42829e41bce0cef0bfa9e69281cb08a53db28325c166e17ef0b2785a1414f20bcd2c545ed9696ca2b1b06668fdfa96cb32cb2cb282f34daca436584528255c14f24264b6b2c2294f2ca09e5053c8263c68ea084ebcb2dc994b8c95965840085cb43e9a2dbf363287f84595a2acd04a09a99467720b1b044d831cc16e60cab04558f61ad4cb0bed101e8f0c2e4cb0de704c782f349749426584ab82f34cd515c6586fa8aeead8cb53a52a528d1943cd6096b0639859cc1c160aab050d87f8410020b090bf68b2b419a243a51566826442c82094106c485a34126a1f5d1d3352e961bea79a4b9d2c25042c6953a58f9283194ee4943a58f35825ac16d60c730b3982dcc1c16088b0f7991492f34b1fed28d495a9411b21f2706538a63414b60d5b04dd87c1c85e21fdd06ea55a96c6123f4d1a3d51a9614220ab106e456a9610b60a5b0fe387a9c68f952a58f9287a942f4a33b916068c37c193629f930f4552961b560bab0639859cc12d65b00b452c5b347efe2b1b2b1285cb42d9a0bed1fbf8b6fcad214f2586fa9cac2ee4b1f250b5987a942f4a0a6519dc8c37c1636171b064d831cc2ce61f730f8585a2c2e1645250bf09b544e2494525858483344595a099124988ab32e24b08010584879442fc20de106c48ab3410420aa8bb12c328c535d56258f9282acc2d661ea50bd28299461be36deb912dc094b849522585e285a4ac44b1e190b4088952f84b1f1b2b7457096114a1f6f159c82f7c1bae0817056f8237c2f1e1685053c88efae04b0a0d05ef9ff1415fa178ebfe2c2294960266690ba682b7c2e3e1f6f06eb8205c2eee16df0bb78337c3fce09d706ef9e0642d4275c51f4f85e3aeb8b08a522e285a142f1d45c58f9287b64177256190bc787fb416267f193fc28806ccbd24f452262993142e8e1f47042d8296c3f761fc70b9382c9c5b921ec304e182af43e660b530b698a09c1bf21ee2b262cfafcbe8944c58452888f44252085b069d8f0442fca0c070f2d831ecbe8b345f2eec8333a9e8b08a505898591412ca49450ba387d1c118e085b052d8796c14761fbb04fd87f1c3c4e1727061d85cec5b9208d904e182f4ce0f20b52a4a2c2c4c4252085b041d834ec15f616fb06939d11416a65a450667881047bf2345ead22d776410f60a7b1aff8296c1ab65a01046d837ec3c760ca7269c5d11616261e9304e982f4c13860c270f2d831ec114e2dc9046c897ec8c017f858b848229416260cf51b1f9b5e412727019288282594c50a1e9304e982f4c158a76851a2f87eec18f60a7b042d8796c1ab60d3b057d85bec1a4e0c270653823241af20cc3141387e0c3dc60a9931185da162e8e1f47042d8296c3f76172705938b724504e1e993e8858a1616260b53062198c14be0a2dc91a2f85d1c3e8e08c7042d8296c3cb60a3b04fd8789c2e4e0c3b0b9d9c1e2be0b1fbb043d829ec10b60a5b06ad820ec1a76356306fd8249c3c760ca7383c58c163fda08d9300087eec18f6085b0f2d85d1c79fa0c270b2e8224419860d0311bf83342a20b08a505899981416a60d25111e8d17c3f76335f063d59816161217090f92822942fda1fff0ba9957e411b21fbb063d8216c3cb60d3b06038f0442fca1ec50512824941b5e08c90664858bc47ce1e45070290404ecd20d8919dc82dc41636171b044d831cc2ce60b730525879ac17d6168b062585bb415520cd90b9697ba2abf30b090b8487c94114a0de9207c8d17c3f760c7b042d8796c1a760c071e0885f943d8a0a250492836bc11920cc911f3904041b120b710b17879141c0a766919dc82c6c2e36089b0639859cc16e60a4b0b458312c15520cd90f288376281f30c01045285d1c3e8e08c7111e8216c14b61e5b0492828ec3f760c3b0b9d8b7242d327999042087b04554d6d79860085c24114a0ccf26dc85d1c3e8e08c705638216c14b61e5b0bad85f6c147608bb0fdd827ec3ff60a870fe38789c2e4e0c3b0b5d85fec164e173b05ad8b72411b23c11223c85f94b2b20da905c49066288f308a50589825948f721e93383cc30042e1216c505c487f24554e1f21042085bc4183217632e0c51ee62e1208a5058982d4c158a0bd31bff8232419863da7043a831d410d14db9845282c4ccbb2164504728259491721f9b062d8596c10b60a5b0f2d85f6c14761fbb04fd82f1c3f8e1e270b9382c9c2e762dc9046c96ba43ebe1fe116568ab34188278b905a982b146ffe0c711ed38aa9af1730b130f498210ce80148b98589977643f76087b063d829ec10b60a5b0f2d8356c10760d3b057d85bec1a4e08db06fd8249c184e1e3b0653900e4d8721e93269cc2c242e121f250b17835e42d8a0b890664830a43f922aa72d1c836bc2de209c5070285f04ecd216b311f38e43482023d62ad1cc30043fda3ff50bb182bc42cba0a13042082f7417816c39845287fb416260b5305628274c17a628270661822f43dc60875063a9b4c280735ae937ec835e4efb16fd9858987a4cb40177d98b84822943fda0b1305a982b1413a60bd3398882324504e0cc331188e3d2bbb31f2516e482364f8b2) (ReplayFast.packedGroup 6 0xd130fb5833ac18e609730f358586c3e361eed0b36829b41b1216930fa28248cb85a17e2a896dfba41001612d85ef83584169d7e2d85918204abc5b172d35885b8b63e4a0a8f058285d3aac5b08a50fff837fc3d0a3fe52d265a8b6c86a16fea516c7ec42f19722db21a8215aa45b09cd1acc8c2046f997c2d86a285a4ab85b1f2d37e65b0b6b49a504ca616d90d42ffd742d85e69e0b4652e75d12c165e0b6b09a504cac16c229417ca329704d382e9c3cb6175b0b2d87cece3a16fcd840085fb42c560dab0f3582a6ce6021eed0569821343e1a0c8d0fa082374186a0894aee6c5de4a5020812a6e6c7a0c113975cd845283494522565cd84479a8c48c9a59cdb3e89d532d39b1723069191b32e39b1f250bf68344c3ed60b1b24a8822742d260d3d0fe2829b45e4546cd8bf68344c3cc63612b566c2c242ea61f2d11be87bb43ffa166d151383622d99b1fff24668277ae99b2a271973553363e2a1f0cb266c7ffcb69a1696bc66c344c2c36333d048d52336c86a17deb866c5d2c3d967314b066c200416121f250bb087d84b69a1eb30bb387f9ccea26715060b56d36c86a1f96b5a6d2e443fc54b4d86008ae1c770e5915115c8375413aa1f590f4a8eeeaea9b09e33726945343e4a564d060087fb42dd21ee92f265453616261fbb063d9efc414f55e4d86ac85edadc9b0df50f9287ddcac9b1e69321a599364e326434a326c22942d0a17b6ad26c7ffcc86a0a5f2e265c936114a08793e2658936114a17b91a2f5f1364ff21f58ae26c22943ffe1e8504a78e0fcf09a7b01110a5e136a51a1fecac26ccb6c9fa20ac72fe88d662a09b1fff29c682afa809b2b1b04a88354410e60a730f39831cc2ce609730f85879ac2d160d0b0f8d94c52a71b08a50fff87bc43d0a74f53b4682d9411ca3c1113af888f41a76173b042d8796c3f76165b374697a3443ba094eaf46c7ffc99e96e8d8ff687ffce519768d8f929fcd417722ce521465ea362e120c710fe485f243c71728d84a794a362cfa1f7d0b2e50a363ffe1f4d2446828ec3c76093b042d8356c2eb61747053d82a9c99e9488d86848242412620a712d7a914a4f84a09730fc58372c19d61fff04ef830043ffe5d0d0ba38216c3f76094f1b1487c843eb15d0d8fff9943410b61fbb0b93933d2ca1b1fff0fcd820ec11f60bfb069385a9cd0ea7e0d043750436f7aa7b14bf06c30043e4a1fff04a7822bc1c0a6ef525068329c1ab60a7b2584528363ffe0e131b6e8eb8410c61623260691fd481694c0d8b84822943ffe09cf380685bc4124a09a90f6c8f3f2e01b0c01045285f0416421f210b5c87b141a4a1ef90f71830f4113147f58400830043e4a08a50bf687fb4127209c50f7c8246416320d190fac8227415020c7b0f2e831043c821e5b0b2e8210448aa0c0705b1823c42c8a2bd0b77acb8ecf2aa0e13189d8221c2eb6167b2baa56bd618021fff067a8277c6c766d35042d934d4164208a1279a533d6aeaa094eba7ac22943d7209e50f92822943ffe1f4d379a9f09412e61f4b0b658372c18d67f3504a7821e42f7209cf26c8998a4fc525eb5233a821bc138a4d750684824c4e0ea0e050457535d610021f250fff824ec2eb608af0553879141c0a0e133b34976d410c616b30b2082ac4559a23e704108288416994675b13a828ec1276085b0bad85a9c154e44d0b13ac7fb412126875042d87eec2e4e0e131b6e87d8c17f2165d0bee85d62d0eb1f9b069d9c742e0eb1f250fff94ed410de09790457879143ef21623048985c9c154e085b0bad87e6c1a76093b38e854ed63e4a1fff04e2822bcbb6b1f250f229d9a42d6633b9058d85c6c19360c730b3987dcc3e16168b0b859786417c262d0af5ac7c943ffe1747046382b1c10b61e5b0bad822bc147617270b9d82d6c3c8a0d0904848384c6dba71d10498829c410c616230437827141c0a1ef9122a82c641a322e2ea05ad92548fa17f358fff8cf6c13bd6f35867a94cd29e6b0b1304c38251c2e8e16a727e88b8ec1c263ae111d389902a66b08a50fff8277c59ca404904a75b4d69fa2283aa69ac30042e121f9b041d834ec190e09870ba385a9c10824fd13caa99dc47b023add1d70913441c26313b058387c1c14b60d5b0b438791c3c760d09048482704176216f11ae182ea413520bb51a63590d6180208a50ff687eccbbaa0915068a82dbc1b3e085f06af93f54dfab0a7905c753f5697aa0df50f8f55f562fda1fff051e8360af7ab1f25063282994a5494bd5845282e3c15fa16850f8f82f349fe15dd5845287fb4162678d50bce837f417fa1e5304a982a5c2e6e0d9d0bc99fb542d0a1e4ebf6adbb5415fa1e4eb76addb54179a1edebb6ad7354f9aa0cc30fe38309c10b61e5b0fcd834ec1a4e163b045399742f9ab2e75045257356114a2e75066187f1c10b61f9b10ee8793af1ab7225067e92d542e2e1e3704bf82f348eaa6f5506b08293adeab0a4f06fa96d52eeab32df06c455d5611b24d290fac51d56114a7b55853c8293ab6ab08a50b429e69296ab1fed05899c554104616530bcb87adc1bea7954a6aac229414f222b9046c8fa0c85e17955845287a14179a6f711b6e5c556ccaa0bd10b3387d5cecaa6e54af2ac5bd417ad6e5585e6927943cad7655845285a143cad6655b12a82d8414ce1ee7045287a14179a49e50bb358956114a4455058b858dc13de1e8505e692794189d645594da8ac6a88ab405504c28279c11ae08a50f4282f3493ca1e8ea02adee541ace16570b3b82294176e1685053c82f34f7517b95845296c54bb2a0c97059b85fbc3d0a0bcd24f28593abb2b08a5196594a54f32a098f06b0829e4e4c97995b8ca82e5c1a9e0bcd24f25c6564b1a7a94a8cac2004dd2a17e114ef8e87411a16e95840082c24af220d8906b8906447b397a95a79290a54179a49e534e88213aa52b095706b090d92852b549505e6927943f1e0d8f0fa699252a92b17f53dd8592562dea41d12ef08b6fc67725714a44ac7c942fda0945055898b4411f2168d0f7085d7411297715855883622ae2b))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x50830f808220415121689052b87cdc196e70832441d90d4136d70838b7a9c1f2a1071f250fff9dc0c1bee087f21ae82c141a5d77038b7a9740aae071fff0f7f85a5c3d2e08b705078383c103e0c1f062f8297c18fe5e5cae81deff4e1ba41fd370187ffc92061eff0b4b8317ccd3a4e02a481c2294d80664cd3eae990d49c060b5f334e5b80e3ffe58dca701c7ffcf80609ff0b4b822dc1c1e0c1f062f8297c18fe1f7f06ff9080efeba094ebe01c2294a0066c0384bb82fdc181e170f044787ddc2f6e6a31057e9200e179a0a793aa65400e985a6a2d321a9b3342ebe0db705bf82c7c137e174f0b7e93772f7fb08010f9285fb4160a4dfd05748799c14ee090f16be97e449df94dfd8fe7830bc195e707cb2fec5fb41a260bc30be182874123a3104b8fec200410421f70b0fed90d416bd41fd8fff87da4141e64350f8753bf6100217ed0640823a419d21e670700824042c3a0d1d297eca4f4975a7c250f35825ac12e60c730b39837cc2fe616cb06e5824ac13560c6b06f587cac15567d7d21be821dcdefb1f25068987c8c2fc6177905319f0b2f6fb1f2506898358c2fc60af9049194892c6fb2113068950df6eafa1f24bebec7c94101a627d2abe9d5f6160a0876aabec7c941a2608773d3e985f41a8a09450b498298cdbd9617d85848344c16f2177904d88348c3e1216930fb8829b461797a7d8f928344c1ac617e3057c8348ca449627d8f9285c141a261fff0bde8325410261fe3053185a4c195a1f53051a985442fa9707d8f92936f412ce0a571fbf97e445b7e293d25d6879ac12d60c730b398382c15161f2b05559c8f4fb7a17053a6e5f6f63e4a0c77058291bb29b7b1fff28de85a5c3d2e1f37045b8307c14be0c7f38deda574129d51bd8f929aaf416c216671fbf97e44527a4bad0f35831cc1c16453d2d5ec2c1415cd6abdbb6e980f4e57b1f253c5e8299c7efe5f91149e92eb43cd60c730705914f4160a0b56bc5ec7c94e67a0be71fbf97e445b7e293d25d6879ac12d60c730b398382c15161f2b0555948f4b47a6b3d8f9282c14145d733d8f929e4f41a2e3f7f2fc88a4f4975a1e6b06398382c9242453db21e968f2f27b543d0f738fdfcbf222dbf149e92eb43cd6096b0639859cc1c160a8b0f9582aace47a6a3d2d1edd3748dd96a3d8f9282c14105d723d8f92948f62e5a4c3d3a3687e94154a09a5264e530f63e4a170524ae550f6e6a2783cb21ec5cb492ba746cbc1ec200416121f2534ae85d843ec24b50b01ec200416121f2505e885f443fa208310fab85b5c146e0d37055b8275c2dfa675d3c66882f4ebba1fd7045282a149bbb0d612b4e5d7762fda172d2f1682fb43cd6096b0639859cc3f560b1b05d583234a13a4851044e878f41a9976dd84ab8793c149e098f05c787c942ece54dd050287e94154a09a50b8282c14120a1e573bce5d376bdca7e90aa6ec7bc43cae671ca26ec248c2fc578dd8f229e502b1bb1e77040f990d41a3d70dd860087ffc3f02722d0f4b5fd763ffe0abf06e69b0b4ac5a25df194b59d76160a0d56a3aecc1fc3e497b5d85848586c6106091aa5aec9ebce49a1fbb17a6967a286bb643506bf5f576c86a0bfeaeaed90d415fd6d5dab2682dfa9abb643505bf5d576114a6435053c85d3a8abb0a4f04c782e3ce4b9695db52e8229292bb16f534525c57618021f9b04e38210417320dbcaf2ec2814e4b96e5d9d3e8344a9cbb170704438796c2eb60c270b3d8bea2b4bb0ac718405a976150a725ca52ec36549459725d8f789c174119a16f50f9292eb43cd2585d0b969d1b43f4a0aa504d291a72b0bb1f25237682c143e5d705d8f9293c743f4a0865055282694160a09053bcec2004161208cd35ce85a842dea63d0b5cedff44fd3a0b4f0bc785a3cc33a30810ba38231c158e085b0f2d85d6c1476173b05ad8f044e3a209cd334e8213ac33b669d2b4e8213afd3b2a4f0b1785bf4ad3a669d049755a76139a2fccb34ec5cb48d3b16f516df8fdfc527a1e6b04b5831cc2ce60e0b054587cac15564c9d840082c24c92a609d0bea9479415022cad0bf08c104e249509d859195332c13b0b09324a90e942fc239c5389253c76119a671cbb8ec7f8c90a20812b38ec200416120d130fff9f1b42dea4bad3c0e8df745afa7d01149e825cc3cd6096b0495826ac18d60deb0639859cc101a1f2b05559c8743fc617e32f769b7b42f7a45510f8482ab47dbe17130fa985f5445f22192b90ec5fb41a260a630f31921442d26089d0409832b412ba0b5d1fe3828d2f03b1f250bf6859a4174a393107058242c1a160b0b0639859cc12e60b730b15832ac13d6161b054d821ac13560ceb045582034dbda1e63377682272dbdb08010bf68344c3ffe1fe30bf197bb42f7a1e3d1f6f859342faa3c9911f387d4c48f95eeda3a885fb2dddb0d130531921442d2608031f0e51bb63e4a17ed0f348df745afa7d01149e825cc3cd6096b04d5831ac1bd60c730b39820341c160a8b0f9582aac2d366d6d0bea8fb7c18da089d27b692144f6a14f6d8f9285fb41a2617e304098298c12ba0b5d0b498f874195a0da50652824d4e24a38dcb6b6c5fb41a26616d0bf18204c14c61e630b4982274195a080305ae828d2c2db0b090bf68344c3ffe48510ff1835742f7a45510f1e87d4c2c9a20471820529b6139a32651c1f8912cc3c2201abe36c5cb42dea746cb636c33ac62024b2cba36c5fb41a264bad35d68df745afa7d01149e978b412e61e6b0635831cc1c1647ad24288357412464cad044e51eb62fc60a630f319b6b2d75b65ad0f9252eb616360c9b063987dcc3cd6170b1c988a4f2db5b1f25068985a4cbd5a65ad8b3482e9472620e0b0685831cc12e61e6b0b0d82a6c19d644acaf56c20042fda37dd16be9f404527a5e2d044e825cc12d6095d05ae837cc2f5616730b4682aac2d367c90a656c5a4c147a1e3d05369fcb2895b172d34569378415d968ad8bf68344c2fc608130b1e8298cc2517f2d858487bb42c9a1e6b04b582c3418e6167317918222c70267754a596c2c243e4a) (ReplayFast.packedGroup 6 0xa630f3185a4c113a1f2d06a28257415a54bb3860082104cb661fbb0b3d8216c2eb616fb0ba38349c110e50b2b2d9c30043e4a1fed046c87d644b1a5d110b4c826643e421f4f0f5782714d966085b0ba39c9342cba0d030b4a88fec3c8a0b0716c38296c165a16db0b43886fad96708a50bed828ec3d760d072d3088fec18e21e19060482f948f0150b3b399902cac1670bd53ad1502ce3fda1e550b6a82b8c2d2a165d0bc19c572ce670999057885fe2f66717090f9282c4c9526162d0496834b413ee1e9f0bdf879fc1b264d5d04f187acc119a252d0f78990cad2670c010ff687e6c16b62e63042d85d6c11060d030f5d87eec1a0e1fc70563859743d860abd065e82d64431e16d4b119c2a1c2d0e085b052d8261c2e8e087b05838c5e2c86708a5054295f4c15bd58338ff68340c3fba16b4b819c5e0c1ae95033860087aec150e16b50f5a8220c1a060ac10f0c55f4e2fda0d612349820d42fea66930f9f91304f84a730104b9879ac12d60df30fa585b2c1256172b0bd5831ac19d60deb048d831cc2ce60e0b058d85a6c9aa670d3044e82c8cbea67f53040087c942fda0d1331be85f8c12ba175d04268358c14c609790b499bdf43e5a2a27148b85a34b1a70da528968e9bc3d6170d38f319fd4c2fc61f2305975fd4e92421f24afa9c7c942fda0d0d070696d4c113a1e63249085f8ab6a71f250bf68344c103a0b5d046e8fb8c17c609a505318a2f29aa708010f9285fb4aca61715272993a4c12461f2d064687d04112a081d05ae82374493e3ee2a729c21548f2616d4ab29c7c942fda51933629822743cc61e3d069e87f8c17c60aa504918c88c5e456c53858487c942fda0d13040e82c8cd3260a8d0f8685a4c115a26c7053183624bdda094d0fd282c141ae2512d2086829528f271f250bf687ffc1a0e0887042d85d6c165e1f9b0ba3859ec160a4ac3046c87d643c7a17bd32e1897ec3f5d69938f9682fb44fa23526a8c9c344ce6021e6b063982c6cf7c24e93868985a4c14c623a0b349c2734f5254693a8de830faf52717f5176282a54cdc14a93840087c94114a17ed3b89820541c2a0b9f0b2f987f43d66171f0b7e9a24c150a33d0b449c22945a720a8527f082a7c139a7491193657c4e18d6164cb789c7c94160a0c2ebb89d344c2e9a7b13368982292f62716fd0466990d4ba2617df045282a14a50543138bfa9f74496995d1386b09b332da270a8526615344e3e4a54a33a09832cc156616b30f5987a942f4a0c65053297574c86a6ccd19dc85bf416360c730f85879ac1ac208a506fa93e444bb609bf05429ca8c167e16af0b9691a9447ce16ecba09dad8cbaba41fd321a9b3342dfa7fe30bfa8b9b4b4c622b91ab29ca8affc70b3f1fbf8b6fcbf22293d0f35825ac18e61673070582a2c3e56088b055585a6caec60d6104529d374150a0df538f15578e2d4e09a7042d8796c3f76165b046398932e3c71f2527b185cb4d9c63e010b538269c10b61e5b0fdd8596c118e08d90fac989342d5e25fb12c685f3c2cde1e4504e293272d9c708010f929c38c2faa16af3f8482ee4ec4a51e5123682a02e1c71f25207182ee4d8c940e38f929f9042d4a0da528ca53d8e137e09cd1be655d8e3e4a0a050fd282a94134a7042b5b1c20042fda79630474833a415d217f70700824042c3a0d1d0bbb88ce4fcc67d22bcb1c5fb4acc60c1d0f0e85b7cfc8616fd051f9f98e2fea2e6d3d319398e114a766385429ca8aacc751bd3e315998eaa02790125315e98e45725a63946e908c2d4c717f526d15298e5636255d1fae90404770a0becbe31c2294150a43a30faf85bf41ac278632b4e87f7af0c717ed3e809cc0412e61e6b0fa585b2c19d6091b063982c6ca746637d0f1787c8c2fc67ba386b18798c12f2089d0bae9bdf2a7471f250582878ba87474d230bfa85bf41ac24da397369ca8aeb471f250bf68344c18da637d3ae182274bdda0b2304ae82d7414c616932af087cb4522e0a4d151383294af2146a38f9287c8c3c8a17e306b18c3bae5472faf39208f8042d4e09a7042d8796c3d761fbb35305528e16121f253eae8377c3d6665fd0b7e825cc1a160d6b06f682fb4e502093f0bfa8b9b41ac25a61100185afaf6470d13040987f8c1a46202cb991c38041202161d068e9f48e11ee5d2396be97e44a5f94d238f9282294150a64c33e6182ee492455923845282a644ef94923b6618377c2eee4e22b091c344c3ffe0bd906ec8334c1c054e23ab119b332ec476b4d04095588eed8646c337619a88c18e64822b511c7c942f96162f0f228799413ea2afb1647964543f8e08d90fac8216c2e8e624d12fd8d57c199d4823870582c6c2c5e1f250f2287c9413ea2afb1647964543f8e08d90fac8216c2e8e2ec73126897ec2ed60ccf06d787dcc138a27c4b6e1c586c59be091abae1c5fb4147a51c2b2e1c5fb41a265eed059182d742cc636410f865470e2fda163d0f1e85f8c12463e30b761c7c94160a162ebb61c5a842f4229ad378851b0e3e4a0bbd0b1782c1495877d0104b98246cc5871fe334e68204af9871f250f599b332d987174d2661db334159a226d1fef5930e19663e010b538269c10b61e5b0fdd8596c118e21dd1447989343eb208d9048c837a44bf6268d12c692d0c2e9a3fdea5a1c7c942c5e0daf0667879141c0a09c50f3285f2c14560c730fb98382c1636176b17635a50e10e61e730639825cc3cd60d0b1f635f90e9c8608a505428593a9c871f250f3482334f48566439fc28904c7db17a438b2785b7c3ffe16fd06b09a10c2dea7b5d0b9795a74117e172d0f9182fb410260d6b0bde825cc1bd568438f9282c142e5d70438f78822943ffe42830ba696e0c12ee0bf706078383c2e1e08cd238099732b7071fff21c19b60c183e08cd31c1d90d4163d43838fff87a5c119a722cb6c1c7ffcad061eff04ff85a5c3e6e08b705078207c18be0a5f043f831fc3efe570306ff87ffc129e1f4d3fae55a0e119a435d20fe9b80cfaba643504db87d349c05528386fa87d34c4c14283840082c243ffe)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc8b0f45835ac3e3668310476822b41b1234670f4897cc2aab70a4f04c79d574f2b709e305a796e6cd355495baf2d82a5c3e4a1f67040b96af4db355e5b8ff682c4cb7360dfd05fe85ff42e6e09933e6a9896c3c9e1edf292dc5bf47985625b85069f354114a1e4f054287b7c18027b9b183e87f1c104e0c27042d8296c3cb61f9b04c385a1c3c8e0c7b0f278ac8c5b921e95042085c84792d7b9b8b7e8793ab7371f252ecd82c1416ae08a53ecd90e6e14f26e2cbecddecccdc595d9baacd9a66adb3708a5053c85bf4d835559b84528255c14f26c1b0b7e8375ad33708a53b8d87ae415ca0a790fdc87bc4191e69430bc78200416121f2529168213c898274b13980879ac12d60c730b398382c1516088b244d8278417c21e511566836241042166d1b325226e10020b090f9283344595a1e910540836242c823726bb8ddb06cf6660bbd0bc78c2041afa1747066382b1c10b60d5b0bad8341c108e1e270fc382d6cc236084f228ddf094e60209730f358246c18e60b1b31be5846e152a09cd36885f86e2c3636ff048d5b86e18021fed27159b06c3ed216e90f74825dc16ee0df705fb9706c2f6e09f5362582d62b837707d067b5b06e18021fed27f587f94122a0d1506bb82dbc133e0d9f300d9c1f4193d601b84fa87c7c2daa0d07322585c1a9fd70c010b84913ac11c20ce10b7082d242e921f890b249842c3ece09f517368205c763664eb050682294d8964f6b3e6887d64add60db30bd98f8042d4e1ea7042d8296c150e164706c39b982add70b130fb6884a455f6085b04138261c128e16a7052d85a1c3c8e3405359885db42e6617550bba593aef8d61e16a275c5c24cad60bd104a4835242cae1ed70b1b8255c1bae556b0bfa9adaa9ed7174704638216c3cb61fc704d38f80455f56b6b845282a14f8d6083736e19b12c11b20de93e12825cc8d460b56aab5dcaf42fad656bb4b587d5c13de62f304c75a5ae82d61fcd051b9eccc149d616b86b58971a82d76c6b2f355f9aebc560d8eaf35c2a3cbc560d2f38955d9ae100217ed383e97e445afa0ae9277e5a9ae14c63640a535c344c12460de30b49829b416997c6b8bfa8b9b4b4c16c6baf558313c1b1e59ab0bc785fd45cda08010bf696984b75608e905748315c15ee7c253980825cc3cd616cb048d831cc16366f7cadd5c795c2fda084f0f919f0949586730104b9879ac3e9616cb06758246c18e617e3058d9ee8ab35749ab34d5dc1f43f1d49ab840085fb411d20ce905748315ce6455eab85848344cbc56712b0416828b4186e1ef71a23825ac1ad6176b0b39825cc3ee60bab06f58246c14565f2b041f8337c9156173f045282a14ad3948ab8bf687ffc3e46509d040992d2c2fc55f2b845282a14a6563e01066f85fd4862609cd2c8a85cfc11b20de9235154cae3e4a16a704d39578c10b61e5b0b6787eec2cb608c706dc823643eb225fb258885ebae2570801254987c04dc967e2bb83e82f5abc570ad70b4f9ecca9c5708010584834042e020b610bb087d843d120a6704b387b9c17ce0d1704449ba2c106a1767067387c94114a7dcb0f8285b9c96a20d13067982bcc2de61ef30639859cc12e60b73058d859ac12360b6b06f682fb4e79608d32f485cf2e1a2616930f56830cce0417dcb840082c24e59662f30bb087d843fce16fd0bfa8339cc19a3e010f9285a9c134e55e3042d8796c11ce1fbb0b2d8231c1b7208d90fac833444bf678dd0b735cb2e2ede16fd353158b2e161208a5068982a14e6960d8505c285e148eba1f250fe782ee43e4a17ed0fff879944a861fcb041587c8c2ce609730565837ac123617790bf18204c2eba4b4b8b1e85ef2e6970801058487c94c5e617610fb09d52c160a0ce6baa5c7c9413ea794b24a592d42f2970bbd17369ca8c3fcd494b867985bcc3de60c7304b982dcc1636624ab725c7ffc17a21f57051b834dc3e6e0ab735255692edcba79e0b525c2294150a7c4b0b7e8275ac497091b05b59d88af89755f335318275ad8971fbb17a693a82e8971fbb063d9912e10b61e5b0b538309c7c0209f51e175c12e114a0d130fff96e2c1b86089306498265c172e16b7067f87bfc14f262f2adc5c7ffcf5161e59334587ffccb1609ff0f4b822dc3efe4d91115c8c004f721658b8b7e8205cc3160a67044b8365c511e303f05635862e1bae0bdf066f94bccc5e56e8b840082c2416021e89298559a2e103e16fd0bb75ea2e114a1fff3b059842cf6166c8b046b8207c2c3e0a7931855b22ef11616570f6b858dc166e5f730beb5e22e114a0a8506b0823343fce0cdf169c9142c14f2630b047f87ffc1a1e167f04ff946f41a7d7b0b84c2859dc1ade09ef0bf79fdcaa617707d060b58c2e114a0a8506b085dbc5a721fe7066f9142c3dbe710aa285c7ffc141e0c7f0bbf9c9743c7d710b8ff38337cf665610b86b38279c2fce0b17064b97dcc142d760bb40585c24114a0b130fff82614108a0c450f738379c19ae167706b7827bc2fde1fef060f8247c10921e490429829e4c1e5680b845287ffcafe60b6105338345c112e169706cb829e4f4c61fe6abf9dfcd4114a0a792b799f7ccfde61fcd058b858dc2cfe7a63066f5f7ce13ce08d70f778587cf4c6176eaaf9c87743f36165b05ad8216c3cb6175b0fe38269c158e3e01164a5fbcedde60d61040b5bbce1ac20dd705ef98bcaade70a970b9b9cbcc3f36085b0fe3827d460f972f3915c87b7aa5e716fd0f6f58bce2e121f2505899eccc108a0c450b3b835bc2fde1e1f04248792410a663830f599fdccc1e76f732079c35843edd7f73867797dce119a707cb7b9c233413c609f53ab987e6c16b6085b0bad8341c158e288f351e935cc3edd43738b2e87864157a08830561535ceb8e6082ebab9c22943ede16fd05429a8f4180208a50b28820bc976616812e398341c3e0e0887042d8356c2eb6083b0ba3878ec2cf64e5d046c87d6417ca1ec112fd85bc418115c738f9285fb41a265a610b7787c8cf84a73012561825cc3cd6096b06758246c18e616730bf182c6c2d36) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb133ef391e04a02e37f925ae87eec3c5a085b31199479aa02f0c010b8482c4c2e8e1f4704638216c14b61e5b0fdd8361c134e1f59046c8f8043fd21e2d042087954a8d17de7b4739379cebce1746a6f3d479cebcf085b0f5d87eec1a0e1f59046c88fec3c321e9528195479e180217090ff682c4c130e7ae70b4a87a542cba08413e7397442f5cf17090ff682c4c2d6a1eb5068185974d9ce7ce7a0e3878b4f4cd6ce7860087fb43eb208d93063826f43d7a0ac138ae5a39e3fda0a870b4387a1c10b60a5b0f2d85d1c10f60b070413836ec3eb208d911fd878642cba1e9539b3db99c2da95367846c960cc86cf7a670b2e5f59ebcce08a4aeb3c5c24162668670b16824b41a5a17170f1b831241b261f3f056f82a54149e16fd2d3399a4abccf1ee534995b99e114a1fed04de832f45b921ee50f615e99e2caa7032ad33c8ae412c21e610fcd8216c15b60a870b5a87ad411061f10a633c229412224291116385a1c17ca0a5b18215a19e8f8e68270bc78375c3e4a08a5046f82ee4d34e41c727b58bebcb94e0a850f9287d6411b2624d12fd858bc199e0daf0f2282714489e1e650be5831cc1ac617e32f768348ce39969a785de82df418fa288f0ba387d1c118e0ac7042d8296c3cb6175b0fad85dec13f61fc70bd3833ec2e760d7b04d382d6c7c026ca6ae53cbebc43b96ca792c69549c15b221dd0b8482294b64e20670f21820ccc14e7c2706675829e161208a505429ec9c459e1f0906648b0bc3d8a266f111e5ec9ec586162ead93c7c94114a16c311be8290c135a0ccf0b1787914445e0daf0f8292d1aaa4f0b090b8487c94114a08833a4088df4453e171104d683314199e16d90464858bc3fa626f504948b73c2c460de906c48204c128a161b111793a44bb997c2786929d7341572357f052c831442f2a08c904388344417816827bfe38213c12ae51c712099698c5af57fc7845285bf45cda5a6316bd9d98cf8d60836a3e3c30042e1208e1067085b843ece1e17040b82a542dfa71c7068185c0ceb8f1fed27b58bd0c2cba16550bba9a71e130e5aa506c35c71e7d1e09b4a8e3d7b1c2dfa58c6a0e3c7eec5e9a5914af63d3b1cc86a174ea763c278ced8f7c6b1840835f42e8e0cc705638216c1ab6175b06838211c3c4e1f8705ad9846ad98f78c71a6e8bb742dfa58c72263c5bd43fbd78c7a5499e56ab18f08a50542929b2918f643506db5c31e3fda0c5d26165831e7f921feca063c21cc3ce617730639825cc3ee6161b0f8d82bacee397b4785a682f8c427a1faaa5a3c30041626174704638331c158e085b0f2d8356c2eb608bb0f5d87eec150e08470f1385cec134e1f8705ad9691c7c020c0d042085e543f62267f0fc6888f413a60ba2ad23c30042d0209990f0c82562a48f16f5057a8293c191e0b4f1a6e8255c2f1e6e2d3e835911e594616d4a223c20041a261fff23c3829b447ce36170b4982f8414020b1b06398262c14960beb0bf48bf1a8f0f17ed100b8344ab70f17ed0689823b4115a1f2d23669821ceb0e090d05f18bf9c2c357587840085fb41a2652870b4999a1c113a08eb067582bac2ce609730fb982cac10d617730b269a5448eb566878bf687a0c3c660b9b3d83825cc167a5f12a943c2c242fda171b0f8d8326c2ce609730fb98352c10d60ceb0b8585934113a0d89069e82cf4806160878bf68344ca80e093d051e9ec1c3c6616931e028ac342e357b0785848366c2f36167305b98242c1696403106c45f41ed00e08730539879cc2ee60c730b39825cc3ee60dab0f35827ac2c36086b068587c6c15d64e0729168213a9c0f17ed068998df4a40e1eed24ed829b4113a16930f3191372a40f0b090476822b43e5a7f5b06c487a44cdf57407b72e82272a80f17ed0fff82274533a17bcac03c248414a968078f78948b4109e6ffb05de9001ed0760d5104a89daeadff71f250bf68344cd0760d5104a89daec91f608ed045687cb4f1f666fb23669fbec2d261fc53cfd827ac18e61f6b26e68d28af3f717ed0fff85ef4feb60a3d0635878cc12e60b9abf7dc2c6c2e360c730b39827ac10d67f5ab37dc7c942fda0d13040e97bb41ac60a630b498f0142e3617c50b3985a2c2f160d4b040d960c4c162287ebc7dc7c94671e1e450547523ee3e4a17ed3636979ec16460b5d04ae85d74aaf6161b0f0d8246c18e6167304b98382c13e6088b0b2582eac1ad61fd90b468d59c168a1e450f58555ee3e4a0d132f769276c14c60dab0bd5831cc12e60b1b0f258f59c2d255e7b840085fb41a26089d0f31878f4127a0a3d223d85f8c124655db0536859b42d2628250b8d8d85c5bce1673041082c34404d447b8b8487c941a260b130b0d8786c12360c730b39825cc1c16094b058d8222c2d360d6b0b9c87bb46ace0ca50b198271410da3c230b4985a3c19920dc90ba98248c15a609310ffe9f0c416a632a30fe38309c10b61e5b069d9b4c42c7608c904d48aa9aed7708010bf6958ec3fc6161b0f0d8246c18e6167304b98382c15160b8b04a587dac3dd60b1b04458362c2c9616eb0bf5835aca6761eed1ab3829b42cda2acd391d88b3c585e2825051083084103a0dc90b9e82ac41a7217e9309154cee10020b090f9285fb411da08ad0f968c49c1b1222cf19c78d28c104217c505b887a0c15020c99059c822743c82094104ec82c8c2db9563b85318798ce47608ad0f9688b3cfc5a46ccb91dc5fb41a263ee336368586c3c3622cf044e831cc2ce60b23058d85a6c55be1692b41dd1d6c12e617ab0635837ac123657db040987f8c164677db849191b32afb717ed0fff98b6c93b617bd0f31878f4147a17e304919576c14da166d11f38a09417c26f30aaedc7c943dda1e6b06398d4bc3f8a2f22a4edc7c942fda0d132f7682c8c16ba095d053187c34109a1eed0f35825ac18e61673058d85a6c2d261745056958b6e10021f250689823b43e5a7f5b2f768298c2d263c05058d85c6c2f8a1e910639859cc19e6168b2f985fd6e2fda1fff0bde91b343c7a17e30486859328eb70801058485bcc1a16) (ReplayFast.packedGroup 6 0x6baf8452835943eca08850ff8940da875f171f3ef08b9b42da96daf860087fb4a55e0915068a82c541b3e1f1f25579eabc114a17b31f0085a9c10b60d0705438591c2daa0ad50ba18273456457aafb55785bf4171d6aafb5508b6ba955f0d6105c75cabe3e5a355ca957c7c94be5e0a0505829b8b4fea60c010b849a2bc11c20ce10b709b4bc102d68af85ab858bce15f622f0b7e88ae49b4540afb1178fe14ed8d5f2faeb382834af9e5c2f35978205c1bae178f1a369729ad65f0c010b84988bc5af608e1067085b843ece6d2f8ff685bf49ed669c73497859741a06169538e35a4be2f067a60a497d501c16ba0a6306898ba1cf1623c870b498202c3e5a16730f7682eacf45f084d0f86568be16120d131a33858cce2620d88b117c2d6cb4c6175b2d2e570be2e120b130b16878b41a5a17170f1b8312415be0a4f0ff688ae4b4ce0c5b05ad85a5414b6175b06c382b1c86cd57cfa12782b7c9b9e495abde7c5fb410e61e730bb9831cc12e61f730b0d87c6c15d65a4b04095373e102e52cf05de9071c1bae178f27b58bebca39d49cf8b0d99154569d51cf8f9282294150a08d90fac989344b1a25fb0b178333c3c8a0daf0f91827141ac6244f0bf154b3e114a0dd70bc79e63c2c361e1b048d831cc2ce60973057a8382c3d960d2b0fd582c6c2d360d6b146782a149e9e0c7d3ea753d3e3e4a4f6b20e38bebc11b21f593126896344bf6162f066787914445e0daebea7c20043e4a0d130fb682df4511e1747046382b1c10b61e5b0bad8291c3f8e173b04d382d6c2f9a6d8f1e089c7441212169306d7829c414da0a6326c782f14169a58070f7c5093e1a265c8f05de85bf461020d7d043e85d1c118e085b0f2d87f1c134e0a4f3cc78586c3c36091b0639859cc12e60e0b058d85a6c1ad66d8f0b49820cc14da0a63145387bb42d060a4304569dd42db1f092335665363e10660a6d145387bb42d063de2bcc7c7f8c10261e630591995dae31f17ed35478ac6c2ea208730f3985dcc7d5e0c7304b987dcc2c361f1b05759d01ad51f34631e3187f8c10263fa3049187c8c485d5c8f860085c243fda6e1b39878238419c216e10ba48b9b49ed67cd10fb393c3c2caa17550b2e8340ce38d4f0f8ff685b542d2a165d3ae385e0c2e06177513c28810ae61f75d705278b9b4b4c66f370f7885ed49ed63c6f04ab978c4981d450f8600822941b6617b31f0085a9c3d4e085b052d82a1c2c8e1fc706c38351c1b8e620f0b2a85e0c408616d5059a87a54e46e0840b107c7fb42cba20672e07c5a54c88e0ac2a607c30043fda41770420831043d2a16d50b2a859743cba0d0332bb8798cabee08430b3a9afdc7c0216a7042d82a1c2c8e16c73eeb5afde18020b13157d8fa4c4e5e25ed041382d4c15820a5b0f698b242abef17ed056187f1c104e0a27042d8296c1ab60bbb0f3d823ec2d4e0cbb0fbd85a1c3c8e1ec705038f804fbae1e75053a97ddc2d1e40f70439829cc3ce60d732063831cc2ce6097305b9824f42c3609cb0f8d8232c2fc67b7d0f91879e281ef08012bbb82a02beef267f36988c1341a220bb4abbbc5a3c10b26b77058882864518d6b778f928963415b20cb9064782714d0760a912dc383544ed766c6d2f3d595de2fda5407044e87dac19d60c7304b98586c3e36637ca0bbc200418021fed0be085a043caa16d50b8a85a542cba0c3d0bc190adc150258771f0085a9c3d4e085b052d87f1c1b0e0d4706e38810c166a7236ac3bcabec3f8e082706138216c14b61e5b066d879ec11f6098704a38271c2d4e1fdb04dd87dec124e1fa70b1d9c8dc7b820d35059a830249d6e168f06b1916dc2c327a8ca2dbc963415b209e13f9b8323cd07609513b5d9501c91f65eed04569e3ea9d6f1709045282c4c3f320dbd05508238c3f220b53046482b142f461fd2a15bc344c10e61e732063831cc12e6540706d5879ac2c361f1b2f768298ce16f16930f968d49c109a1eecbf9bc21442f320cb8b79bc22942dca1ee506b287d94cb220c01045287fb412ae4f6b3e688abec3f8e0827042d8296c1576098704a38271c1a4e16a7065d85a1c3c8e1ec7049387e9c110a1ff10404940dc2d2a1e950baa859742f4608410bc19c8dc166a6436b91bc30042e120b130fb69e99c2eea17210bd4836f41a66176cb21bc5c241a6a17350fe9878a411921f911e53540de180217090ff682c4c2daa1e550b2a821042dc6165d06819f75c3cea1675053a821a491a208c91b4782d4afbaf0c0104da8ef0c1582083cbaebc30042e1208a5294b830c41462163106a4826042f02178905248b9b4838e4f6b054287d6411b21fed312b94d5ca1ae165d04de87a64157a16d5065a82ad415861fc704138216c14b61e7b04dd87dec3c8e16d90f0c8fa9c2c7150d7845287fb43eda0d030fee82064e38e7357052d8209c13863b970bd98216c2c8e17acb9abc5b6c8f2d5357845287fb416261f35045a834d47d1e25570b6a859d43cea09bd146782b0c3da2165d0fe38209c1032085b052d82eec2df60d270b6d8791c422e1e9306048338c16ca08051e7e83162c4af08a53acb9515c10b60a3b109482f94181154578ff6879ec2d4e3e011f438a33c104e0a5b0b6d826ec3ef616873dcb859741a061fdd040c82ed48f2f16510f885ee5e114a1fed064e826f43d321e190b6a85b64110617350b1c82394181175978ff69ea5c10b61edb04c385a9c7c022d6304138296c137616872c19859743c3209bd0f4c82af498ce0a510bba5ea5e3fda1ebb054387f1cb0664372a94bc5c2416266c9706968b9b49cc56c978b8487fb4162677170fcd8316c16b65a633eb38216c14b6175b0b16878b43f760a8706c382b1ca6cd77178b8482c4cdc2e162d17369071c9ed608a5318b82a1496b96317845287fb4e22e1ee51f0087d6411b216a711fd8216c2cba1ebb04de9a85c2da9711784529d85c10b616a71cbc82a144c0d6e17845282a14d82d76178f5d87f1c7d062d63350b9cd9c7d256a17860087fb42d2a1e950b2e821043c320b9905ac5b05e2e12)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e4f0fc7827d4131e6daef1c0c22943fda0b137f4087e741bfa0bfd0bfe8794c152e173704c9858fc150ae5810bfa87b7bcb030c010f6f835842dfa0ac30fe38209c184e085b052d8796c3f3609870b438791c18f617072df78ac8cb9e21f58ff40c5c24114ac6817b4082a15f5020b492f978285bed030cf504fa830fc19de0a170beb92a4b8d030b6f69408327bf5030b13454098bcd25020cf506a997cbc187d8a818b84825242faed28184fa937bb25031709058998bcc19eaa00104228311410921e4905c98214c19de40f36a4085bf43eddd4818fb7859443fda8081046c87eec10f60c7b0b3d8216c14b61e5b0bad85d1c2d0e1e4706138221d8102da010b2e702061a065c0ec040c3004114a0de96d00a0405120217470fa382b1c10b60a5b0bad828ec3d761fbb0fe3830ec2f761efb059382d6c3eb20ce32df788fedfa02ed0105f285fc44c9a6cb3040285a0418b1fd0186008b4043fd21f2136597b40618021f250417878643e461e450b4087b04181216f1067c8c3bc12e60d0b0f8d9a97b32035b8723c39111c168a23e6c480c7fb42cba74ff040c8377418321fdd289887e6b02031fed068382c1c110e085b052d85d6c3f3617470b6d826ec2d0e1e470b3d859746ff26a1706ee83064422dda01861e85e0c2caa1f6d32bb82c8d18021fbb063d859ec10b61e5b0bad8261c128e0c27044385db4158616d5059a835d318030b090f9287d644b1a09190f4c836643e9e1eaf06b1827142fc6161b1227831cc1c16174b0f6587be415f20b7129e8879e340031f252f978a33c3ebe0d610b7e8bebc78de1e2f0f91993fc11b21f593aff87a641b320acf05d7836e41ac609c50bf187914489d75ffb8ff8f8042d4e09a7042d8796c1a0e08c73a7f5c7fe18021fed058994d449f2274ff0ba387d1c10b60a5b0f5d87f1c2f7609c3132683774623e1e1905e985a043d82223d062c827e4554d74ff8ff68fee474f164ff8fdd831ec10b61e5b0ba3991a291ff0c010ff685ba43dd2097705fb8303c19ee17b733bf85bf43eed677fba2597a828eff092310915edfe114a1eb904f28379415ca0a790fdc8255c2f6e0b8f0fb3955fc8aba1f8eaabfc793c92fe098f34bf965fe2fea178eb4bfd491caab5497f8b508323ce9620af5341d821cc14e61e730bb9831cc2ce609730fb9836ac3cd66a7f84f58586c10d60d0b0f8d82bac9c0d7c7f8ff682c4c3ffe085d062e8370c18460a2306298294c2ca60d970bcb87adc1a1e1e5f047f85a74173a09ff261682d3c114a0a7931df984b4e77e4f1d069f5cefe106a09f5295f58efebb7e0d3f3edfc5bd4ecd55dbf841a9998ce31e49cf202685fb47eba2e873c588f21c3fe60c73070582a2c13364ebf0bf1858f4925d4ebf8bf68344c1646092306f19501c2d260a3d2d17829b43c6552bf845298fbce67e0be505b285b9478220d3b059d85cec10b60a5b0f2d87aec3f760d070fe385eec3df6165b04e187b0c11060b4f046c87d6417be0c0126aa85fc4100a6224b99fc2c243e4a0bdf39f782d3cd7de1ebf28ef9e63c8a36161b0f0d8246c15ea0c730b39825cc1c160a8b0ba587b2c1a560b1b044582b2c3c560bab0b4d820ac1ad60aaf0f91930fc12f20bb90f22879943ef234673b8a530fe16121f250bf68344c1ac667df065283714178a0d890b498f01415622a270f76823e42d1a37e3066e82252cfbf0b090bf69777c1b12166d05b889894f68e1ef9064882cf414a95ddf8f928251415621e6505a898b42cbbf1f25068985d2c3d960b1b0f3c9489415f151df8bf682abc3e467adf0439831cc2c3617e30b1e995dc16ba42b6bd6fde37ca9be75e1057a879ac12d64f113f0d831cc2ce61f2b058d85a6cc16554df86009067cbe3e0840bc6fc20043e4a17ed062087a541502485f053787914eebe0e0b25af8342aeebf1f250bf68791417726d5f058d87c6c96bf0c7304b98586c61de17e30bae970b48d996d5f8bf69a97c1bd2175d046c9501c3f761e63051e8216c2fc616fb0b0d8786cb2460c730b3982f3c7bc6088b0565878ac1756489519c75a97e16121f250f2282ee461de0973064587a2c10560d6b30b587994b45e34671e02836241562243ea42fc2c241ac617710bf18586c3c360c730b398382c3d961fab058d8222c15961e2b05d59567c2cf6175b044385b5410aa0b4d1363859b4912a0d88aacfc2c243e4a08d90fac837a41232342d0f7c823e41b8a7714a0cfc20043e4a17c13ef782a0414de16b106b185f8c2c361e1b0639859cc1c160a8b0ff582c6c15960bab344f823e4194a094506a297864757a57d517915a27e100217ed0bae82304a80e168d051e8f78abe3f08a50fcd8316c2cb6085b052d8796c2fb60a3b0f5d87eec2ef61fc7061d85eec19f61efb0b9d835ec11b21f5906f49247c3c32601f06728fa0a923f0801060085c243e4a1681062087fa43d820a81056c8aa9c3c8a0a71290f85bc418b20da904d48f70aa43f0b090b84833e4b2460cf1187782f3c119209730548833241a161e8b06b587c6cc2d6312719735807e2e121e1904418cfb42db216390b888232418e2238317978aa9ab7df433106005afbeb4c209cd17225cfbe114a0a8505a758fbe169e16fd05ef5f7be13320af126588b7229bdf7eef06b38595c1aee09f73cf7c5ddcc45e41ef119c822945cda766305db507be45720bb6bf77c20042fda6daf0ff282054182a0e150bf387b5c3d3e2d39378985c7cc45e5e3129b782ef4610263910ba387d1c118e30e3042d8296c3cb60a3b06338269ceede43af0faa9c744135e76c72db782a7aeedf0a95046a82a7ce3a209af2db7c358cb4221fe3109e88e82a6df0c01045287fb4dc362e6d3e3582a7c78de4f6b34e39143cf9a22afb0fe38209c144e085b052d8356c1576094704e38349c2d4e0cbb0b438791c3d8e09270fd38281c90de16950f4a85d542cba08410bc18e684e46e0d650fb2820243fe20b350bd1990da90df0c010ff690ebc2caa1e550b2e821041a067dd7053a879d4d75e5f7704d79e844a221) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc9118400822951c22170105b08299c17ce08970bb3829e5dc220cf50b7a9a2bc182dee11b8259ba2c106a62cac708c7cbc114a9211067abe84414f20d8f3b35965fc3f1dfa11f50887f942fce1ed73f357a846ecd609f5047b9842c193e1f8f0beb9f18b242308a521cda0844e08653a2c108c20d49bddfc118600822943fda16e90f74825dc101e0c0f640885edc14f21f770bfa835842dfa6c4b04ac7e046114a09e30fd9990d412ee0c0f6eb072046e0860cf6c408d1c041149f0118f92879a410021fff65f087c0411020bd10b338295c3eae16d7051b824dc1a6e1f37065b82adc9106dbe1067a97954114a1e57053cb058413addbe1bf15a6f86114a1e57053c9b92b97c308a50fff9f1fd0bc2099705cb85adc161e1e1f04af879fc19fe1eff46f0b378414f20d4ee6f0deccc1a9d8de1867a8353c114a0a791d8d85bd4127e70af06ef61786114a1fff5f7087da43cce0d670b2b859dc1aee09f70ffb8283c176e0a793d99833d42dea79ef047b6fb86114a1fff66b09c37576c2ff61045b8383c183e0c5f052f831fc2efe1f7f06ffaa38419ea4529226087a143ffe094f3980879ac18e60e0b4c7085a843e4a08a50fff9b33459ca7fd105e69413417ca32970b539578c10b609cf051d836e4e85a0d090437824c4138a5db4ec70c2f349b2198e18f9282ee4b901a8e1845287ffcd99a2ce504a785a1521c308a505e69e0b417ca24c3194b7fd872ec2097705fb8303c111e6a3167b0c7ddc19fa08a50bdb85a155ac19761b1c193574d99a0df56db061d86eaba62f30ba76ed8612ce64ccedb0cd59506c26a2d3266990d4918e175f0ba7b4d86114a0a793d9989714e15e6cccc1b0c303c111e6a316eb0c7ddc19fa17b756b0d200c1149cd61845285fb43ffe09e37f3082c7413fa1f17064b82cdc101e17ef0fcf85efc2efe0c1d0f0e9f90c147e164f053c9dc4c19ea16df60b0c2a14e15d8161b1178fe13fcc31ef16f306f9862deac680ef30c20043ffefc610b8082d8414ce09670f7382f9c1a2e08970b4baa984dd1608355d30c22942ece0a79382598b2b54c308a5067aac984150a1766d930c22943fcea261053c85d9b44c316f5060b9c2bc2ecdfc61840085fb43ffef861040a8385416ee0d6f0bcf8317cdfc20cf5045285bd4113e2c8926f77e1863ffeeb810f4b822dc1c1e0c1f052f831fc3efe71bd045287ffc3c7e094f0542b4a848982b5a157d085f8cbddad7a0d7d0c586c12360c7304b98382cc2d5d7a18f9285fb41a2609230f9193a0418e60bf3070587eac3ed60b1b04cd985ac113a169304b98246c3fc60a3d049e878f47bc665df05f6829b494d61e330b528e04ce3fa7630dad0efa84efb617ed0689b46841bda0bed061987cb450061693063987c6c2c3609730409833ac4ca5d1a18bf6879ac1ad60c7304b987dac12366550df50c20043e4a17ed0591a2a843e5a0bed04b5835ac2ce6097304f982eac2d36091b040982d7412ba168d39578f074544e58d2c550c344ce6020a63162a74a8619ea1fff04ef9fcd43e4a0af561a082ee42fda0d1359109ef3cf31e161b0f0d8246c18e6167304b98382c1516084b0f6582f2c1a561fab0fb587fac1636088b0b2582b2c3c560bab0bf585a6c2de6082b06b5a5c843cc60a632428995dc2d261f2d47e087bb411ba7a2ecb90c5fb5f242081d0591b1e0410020b090f9285fb41a261fff06c1b94842e261f2d47e087bb419a608dd0b36879942d1a1f0d06c48309415620ac9065883134150270cd0f10830843ea1e521868985a4c14da5a2f17917e48610020b090bf68344ccaeec781066cbd8842d260a6d2d1787bb45e4608ad069e83624169a0d2906b882a04100209e13091879043ea1f621840087c941a261713049187cb51f821eed0669859b43cca3567061282a042ee21f19261f9c33364430b090bf687ffc177aeac15de08586c3c360c730b398382c15161feb058d8266c11160acb0f1582eac2d364ebf5be0a2084a80e0a3d1ef187bb42cda0d89244a822bb104317ed068987ffc103a175d04aea3f042d260a6d2d1787bb45e4608ad06c197864d4be08aec7e0c2c243e5a74ccdbe0c5fb41a26163d05319501c2d260b5d04aeb5b03778317ed0fffa37059b82163d06b19501c10def9c104e782a643eb21fbb0b3d8216c2eb61e7b047d85d1c110e0ad93784737063ffec5c0c6e0c5fb43ffeacc104e7be704a80e163d62e0c5f8c3e4608aefce0c5fb41a260b232f7682d7412ba0a6360e08382c2e160c730fb9836ac193670b6e0e0c344dad821693058d85c6c18e6167306d5827ac10d652073d1787bb3ad830b090f9687bb42cda084d06c487c34544e17ab04b987a6bd5831e6b04b5835ac18e6167304b98382c10961fab0ff582c6c1336164b05d585fac1bd6091b57a06b3062fda1fed1d0087eec10f6167b042d8296c2eb61f9b0ba38271c3d8e088750609501c187a163d0b2e9d3fc2fc6169506418588c1079a0c18ff687974bdda165d0431859543d32164306de6bd061a269341066c95f55ce825eed35359276bce830b090bf68344c3ffe54070b1e878f42fc60923253585a4c1c060a6d3e409ba443c6593418f9285fb5d2820d12e1a0c7c94114a17ed068987ffc3d7217b904e7b1e0592821e6b04b5835ac18e6167304b98382c3f560b1b05d5837ac1236e941a9039276d0c81c941ff20821cc14e61e730bb9831cc2ce609730fb9836acd4fdfe418f9285fb41a26683b04a88354534820e0b0b85831cc3ee60dab0b0d8326d28828641aa03858f50f02477f0bf1669063e4a17ed0fffb810588820c730f858262c14960dab05f5a5104a80e163d43c085f8c194a1fc50be28248c3e463c0507018d59c6e5d9441a4ed823b43e5a66fae220c5fb41a260a8b058d8266c9d7e17e30b1e8298ca80e16930bae825743e5a557af020c7ffc2c361e1b0639859cc15160b1b04cd8222c15961e2b05d593afc115e1f250f228ce3c115a4894e3c0def3c800d87818f9285f8cbdda09230f91a6403d7037b7f3edf923fdc702) (ReplayFast.packedGroup 6 0xe0eca78c7ffd4aa29f710f4b822dc183e0c7f055f8277c114a1fff52a8bbec5bee2fad10f1f82a54139a0a8506b08e2b464ca1ef506ea77dc63ffe094ecfb8c2c4dd5a2f77104a982a5d5ae1f7718b8482295df62f371053cb6dc4169208175468beb44142ddb71d2a8bbec55ae20cd70b77aff443eddf371d2a8bbec42f1e1f6704c78255d5b62084ec1b8c2c4c3ffe0a530b2985e5c13fead71860087fb54aa290d164b885ba43dd216f742b8b52c419ed85718fbba20442f6e16fd06b097a84425a5a60e4b8e9545a0e2ce710f5fbb9c417be08a577d882734169e0a850b7e8358464ca5a60f738e4345a9620d3ee738c7fb4162690d14d38837f4f9aac6716a58858fb8ce308350f6fa9545df62525b0f27669c718e21f2552a8a43443d66efb151389a5743fbec3b10faf689c62f1e1f2552a8a43443d66efb161d887f7c119a44c726de631c74aa2efb14238b0ec42fea084f0452bbec577218471845292c043e4a90d104f187acddf62178f3d99833d4119a8210e838e9544106e095706eba954521a209cd0b7e83585a9623cecf7d8c7fb43ffe0a5d05f385b5c12de099f0fcf8217c14be095f06af89c64114a6fd50f8fb2ec4d67a90d0e5d8c7c9521a209e30f5982e3c1ac208cd5f309b66b8763adb10f478229414f216fd06b0837d4b18dadb1845282735956209e506f282b9414f21679063cbecc56d620bb7062785d9c1a9e08010bf6bfac4182a0e1506fa924443e4a90d10f598cf445a723018ff58c7c953d621e694f9867ac61bea1f25486887acce5c2725d0fc76dac63e4a17ed0689a43443d660a930f8b824dc183a1e1d3f21828fc2fea72e0e558c5fb52562171d0f8b824dd266192b1938ca0ac4122e0a7f591860ac6100290d104f1a02c529620b010b808265dc46290d1060bb52c6119afad0ca58c20042fdaf5310640823a419d20ae90487838041202161d068e837d4f3de08f70b7a87c9521a21eb304669748b016308010f8082204196eab30cf98c7ffd4aa20bd10b338295c3eae16d7051b834dc3e6e0ab76398c7f5db6621e56fd98cc20448263598ed98c229414f209d75598e4344119ab3317d6882f5b666390d104f1b88c326631f250bf68344d21a209e30f59bd4c4152617ef060e87874fc86e231051f7d4c754620d6f0b4f8597dcc6227190f92a434413c61eb304e6a24c4106a17f504669fbbb12631f25486887acc113e57630b7aa04c4119a416ac098c7c94114a90d10f5982ef4610235990442830bc135e9ad116be92eb4f645e6318f92879a502c2089f0f92a43443d6616f52dc58363b5463d43104f7829fc4e32b231c8688278d4462e2318bfa902bb44631f25486887acc107e57633321ad0c43e4a90d10f598b374119a656ada18c5bf4189dd4318f92aff443c3e9031049f879a43e4a90d10f5995d8d21a216f5046687c9521a21eb33dae8b00b20630a950bfa988bdffa216fd06a77ff465cda3786dfe8ebb442fea09cd0f92a954521a209e30f59bef4502c27c6b0b7e9b8b43cd208cd2eb37ef4618021f250452a954521a21eb304c785bf4150a0d612d309a8f41a0e0b070f838221c105e085b052d8356c2eb608cd0fcd85e1c2e8e0c470f1d859ecc49a0c0d16e4823643e9e25fb0f22826e43d5e222f06b182714489e17e32f768588c1a464a5d22a88210418e61f210be58242418d21e64d768c37d43e4aa551486887acc4e329ad17d68833bc3f1e0d6136637eb463e4a90d10f599c20b35a308cd48687ab462e121f250589a95443f9a162d0496834b41aa60d170b8b828dc3c6e0bf70f778367c3f7e097f06c987cfc3cd208a53daa82b7c139a0a4f48688278cf6660d610b7e9ea4c2dea0c3ed468c7c954aa290d104f187acc2fea5d66c868c7c950aa21fff52a8aed443dfe09ff0f4b87cdc116e0a0f07078207c183e0c5f052f821fc18fe177f0fbf837fc4e324202dda8f0d441a3e17ff05bf835fc136e16ff058f85d7c1b6e088f042b89c65caa1c3518452a95443f66d5513326825dc181e170f0b7b87a141b9a47012ce6755463e4a0bf736ae795466acadd10d2a8c28343e9ab950c2a8c259c3cd264ccdca8c7c943ffee851065987acc2cca70dd20feaed84dc06de5104bb82fdc181e0e0f0b87b3d84111dde518fffad1459ca25d5d0bbf73947e4a2c65138639220cc86a435d246385d7d0ec1c6518fff87bfc13fe1f37045b8307c18be0a5f043f831fd88a1f2518fff833d538a21eff04ff87cdc116e0c1f062f8297c18fe9450ce28dc31cc86a4d5d246398e0c2ebef850da28c7ffcd45a1f7eca28c7ffdf0a2087f6228c37fdb1c26c2cfc28d90d42e9e25c57dc885f7bd0a30b090f928344c3ffec39104c4826141b0a0b8504f385d5c11ae1e7704b787bbc1bde0bef040f8287c2c3ee3910f34b6e4419ea16f5047785dbc3d1efb918452aee4614f2c160edc8c22948eba1e8f3825829e5a722172d3165823bba7231f2505dc8b61bc7231f250f349b80b87230b09068987ffdfd22082d0616828b43dee0df70b4f836fc10fe0a7f64c887c943cd21eed04b5835ac2ce6097305d58246de3220d2ee4c8c7c943cd2435cf8c8c7c942fda0b050f9185f8c3e1a081305aeb4683fd231f250fffbc044140a1fa5043282a94134aac910f7f827fc2d2e1e970f9b822dc141e0e0f060f8317c14be0c7f0bbf87dfcaec61e3f6e48837fc129e1fff414887bd413bd82918fff8277c51ca90e0ee48c7c943ffeec918582822bb59231fed5a4883174549e4c2cda48c22941626c09106a98345c2e2e0a370f1b82fdc1b3e17bf0fdf879fc9aba576304f1830fc149e0a793179833d49bddc0918f92822942fdaf8117e08aac4413fa1f17064b824dc166e17ef0fcf830743c3a0aff3f2182c14147e164f053c98bcdd6230cf534576ac46aec6d3110b3385b5d37c20bd6e988f8c44d47a6382f188eb444e1babb610b7f85d7c1b6edd118ba7a1d8419ead360d688c7c94114a17ed0582b24443e3a099705cb85adc12be0cff06a7829e4ee260cf50b7a9a2bc127d))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xddec004e95456fe20b170b1b837dc13de0bbf0b3f85cfd39e20cdedbf8f8fc4114aa55179f887b9c3eae0cd704bb87fbc123e16ef04c7829e5df62f5310fb77cfc707e20d97055b89c655ae1e3f18b8482d242f2e83f1860087c94114a90d104f187acdd5e20a050fd282194154a09a5058295d8d93e21f8105b08599c152e1f67050b829e413ea6daee4f8c20043e4a08a5486887acddf62d6f157788340414ce08970bb38305d74c20a7975886bbc74aa2efb156b882f441a6ec730eb78c30043e4a1fed52a8a43443d6616e90f7485bdd0ae2c810f578c9c643ffea5514f98bb3c416c20a6704b387b9c1a2e08970b4b8365c2c2e1fe74e78fbec55b61ecf18fffa0dc529e20b6704bb82fdd5ae2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa551750485f9c3dae0b770f37835bc3d3e179f062f8797c153e9cf10b8f7a8263ffea5516e048261413ce08d70f3b87bbc17de081f0b0f82bbddf62c3b10bb7770263e4a1fff4868b50243dfe087f0bbfbb245d5e1d409d2a8bab45501209fd064b82cdc101e17ef047f822fd39e216ded404e954500120dc305cb85adc161e1e1f067f85afd39e2) (ReplayFast.packedGroup 1 0x4868823343ffea551670487da41ace1657053b859dc13ee1ff705078343c15ee9cf10bbb738263ffe))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| pos 20 ||| neg 22 ||| pos 36 ||| neg 43 ||| neg 48 ||| neg 76 ||| pos 90 ||| neg 103 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 20 ||| neg 22 ||| pos 36 ||| neg 43 ||| neg 48 ||| neg 76 ||| pos 90 ||| neg 103 ||| pos 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 20 ||| neg 22 ||| pos 36 ||| neg 43 ||| neg 48 ||| neg 76 ||| pos 90 ||| neg 103 ||| pos 107)) (b8 : f 8 = true) (b20 : f 20 = false) (b22 : f 22 = true) (b36 : f 36 = false) (b43 : f 43 = true) (b48 : f 48 = true) (b76 : f 76 = true) (b90 : f 90 = false) (b103 : f 103 = true) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 40, 45, 72, 87, 97, 153, 180, 207, 214] := by
    by_contra hno
    have : (neg 8 ||| pos 20 ||| neg 22 ||| pos 36 ||| neg 43 ||| neg 48 ||| neg 76 ||| pos 90 ||| neg 103 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 40 ||| 2 ^ 45 ||| 2 ^ 72 ||| 2 ^ 87 ||| 2 ^ 97 ||| 2 ^ 153 ||| 2 ^ 180 ||| 2 ^ 207 ||| 2 ^ 214).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h40 : (2 ^ 40 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h180 : (2 ^ 180 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h40, h45, h72, h87, h97, h153, h180, h207, h214]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 40/2=20 by decide, show 40%2=0 by decide] at ek; simp [b20] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 180/2=90 by decide, show 180%2=0 by decide] at ek; simp [b90] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek

end Packed32Bank.L0Data

open Wedge in
theorem coord (q : Word 6) (x : Nat) (b : x < 64) :
    pack q = x ↔ q = (fun i : Fin 6 => x.testBit i.val) := by
  constructor
  · intro e; funext i; rw [← e,pack_bit]
  intro e
  obtain ⟨v,h⟩ := recover x b
  rw [← h] at e ⊢
  simp only [pack_bit] at e
  rw [e]

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed32Bank.L0Proof : Packed32Bank.R0.H1 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  let p : Path := fun i => (s i, q i)
  have g : Good p := by
    refine ⟨?_, adj⟩
    intro i j h
    exact inj i j (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨w, d, h⟩ := projection p g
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
  have ne : (p 0).1 ≠ (p 51).1 := by
    have i := congrArg List.head? sh
    have j := congrArg List.getLast? sh
    rw [List.ofFn_succ] at i
    rw [List.ofFn_succ_last, List.replicate_succ' (n:=f)] at j
    simp [List.replicate_succ] at i
    simp [List.getLast?_append] at j
    simp [p, i, j]
  have dbl : ∀ x ∈ CertH5.ports, Double p x := fun x hx => by
    have lt : x < 64 := by simp [CertH5.ports] at hx; omega
    have hx' : x ∈ ([0,12,48,60,31] : List Nat) := by
      simpa [CertH5.ports, or_assoc, or_left_comm, or_comm] using hx
    exact (h.ports x).mp (Carries.port (has x hx') lt h)
  have sub : CertH5.ports ⊆ d := fun x hx => (h.ports x).mpr (dbl x hx)
  have nd : CertH5.ports.Nodup := by decide
  have r : d ⊆ CertH5.ports := by
    intro x hx
    apply Classical.byContradiction
    intro out
    have a := (List.nodup_cons.mpr ⟨out, nd⟩).length_le_of_subset (List.cons_subset.mpr ⟨hx, sub⟩)
    rw [h.size] at a
    exact (show ¬ (x :: CertH5.ports).length ≤ 5 by simp [CertH5.ports]) a
  have sh5 : Sheet p 5 w CertH5.ports :=
    ⟨g, h.nd, nd, h.seen, fun x => ⟨dbl x, fun z => r ((h.ports x).mpr z)⟩, rfl, h.area, h.balance⟩
  have ph : Physical w p := ⟨g, sh5, ne, dbl⟩
  have m := ph.model (geometry sh5 (by simp [CertH5.ports, List.subset_def]))
  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed32Bank.L0Data.last (CertH5.Sinz.extAssign p w) (Packed32Bank.L0Data.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, true, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b90 : CertH5.Sinz.extAssign p w 90 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, false, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed32Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b20 b22 b36 b43 b48 b76 b90 b103 b107


namespace Packed32Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x71c1b1d058e80c7074760d1c051d048e804707877070e030e868741438043b0e0e060e810741038003bc3fd81fda07ed0df605f6c07d83bda0ded02f60cf6e09ec01ed0f7683bb01bb61aec0aed01760e76f833b013b411da00ec1f6d83db01db436da0b6c036dc3ad81ada056d04b600b6c3cd81cda066d0d360536f01360e36831b408d810db00360fd683eb43ff80f5b86eb02eb4075a1dac0dad816b026b403583d5bf0756035686ab41558055b0e560656812b41158015b87cb03cb40e5a1b2c0b2d80cb074b41a5a052c092de012c1e2d0716818b068b60ffc0a2d011681ff070b706160dfe810b41058005b0fe607e681f306f37c1798079a1dcd06e602e6c3398139a01cd05fe0f66e0ecc1acd01fe82b3073360ccc04cd04660efef00660fa683d340e98369b05a601a6875341a980a9b8253005343c9a0e4c064d8693029340498389bf831301134109a004c1f8d83e301e34371a0b8c038dc3b181b1a058d04c600c6c3d181d1a068d0d460546f01460e46832340918111b00460f86837f40bf81e1b81c306c34161a030c19fd827f007f43df81dfbe06fc1afd057e80bf073f60cfc04fd047e803f07df707be03be86df416f806fb0e8606868143024378043078341c1a060c1a0d828300834381a0c0c040dc1018001a1ff507fa03fac37e817ea03f41d7df877d037d40bea19f409f5807d07bd41afa057c0ef5c0de812fa1af5057a017ac39e819ea017d0f3e027af047a007a87dd41ee80eeb0dba05ba80dd43ae81aeb815d025d402ea1e740e75819d069d414e804ebe1c740c75073e811d021d6067c00750fda83ed069f703da0dda82ed414f8076b0eda06da866d026d7806d009f438fa1eb40eb586ad02ad4396a0cb404b5c1168016a0f35039a0d9ac1668066a1d340d35fe05340935009a878d038d606341a35051a808d070d7061a041a87f541fa80fab05ea01ea877541ba818fbc0ba833aa09d5023e0f6ac0da835aa0ad5016a0e6ae04d408d5006a87d503d5607541b5505aa01aaf8755035541caa0654087d801f0695414aa02541c55c18a808aa0855002a0fcac1f280f2a1b940b95e03941d9506ca81650265601941fbd07de81ef07a57074a034a86a541528052b064a078a81c506c57e0b1403150dde834502ef605140915008a80ef076f70f0a070a868541428042b0e0a060a810541028002bc3fc81fca03e506f202f2c33c813ca01e50f720772e06e41ae5057280b9073960ce404e504720072f836f03d940eca03641d6581590259402ca1e640e65c0cc834ca0a6501320e32c18c808ca08640065e05bc1fa507d2866f06e960ba403a50ed283690169704d200d287a940d48354b05520152872901297f0452005287c941e480e4b0d92059280c941a480a4b804907894137a06240a25830901094104a00241fc5e0fc407c50de280f1077160dc405c500de86710271700e20f6281b1435883d7b05620162873103317c1d78098a06bd04620062c3e881e8a07450da205a2e03441d4506a281510251601441e4507220322f0d220522809143888188b02220fc283e140f08370b82e100e143b0a09841e8583a101a143578157bf05420142872141908090b0442004287c141e080e0b86c102c14060a1d040d05814100af4120a01041e05e0e0406050e5e8281008161c040c050202820100017065e025e87fe41ff00ff3045e0dfc82fe00fe7c3bf01bf219f900fc0f7cc1df0017a06f90d7c057ce02f81cf9067c813e023e61f781f3d07bc03bcf0dbc05bc80de41e783af306bc02bc825e402f03cf3839e019e434f20a780279871e031e40e7808f3fe087800790fdc83ee01ee61bb80bb901dc876e036e702dc04dc83ae40d703573055c015c872e419700973c01703e7207390d9c059cc06703a720d39029c049ce1e380e390d9e818e068e60a380b3d019e0e9ef834f008e438720c380439820e000e43fb207d81bd9c17b007b21dd902ec0cecc13b003b21ed9076c036cf0d6c056c80b6439b019b3026c029e824f43eb01eb381d606d6416b203581d5983560156412b002b3f0f2c072c804f434b038b3062c022c8216400b03f3383e601e6437321d981e3d81660266403321e980e99e1a980e3d031e82a600a661c981a3d064c828f01267044c004c808f43e301e33038c0d8c82c600c67c3a301a320519048c008cc3878187a1e19070c030ce1a180a19010c87060306604180819000c0ff4f07f403f486fa417d007d30ef406f4817a433d013d3807a07ba41dd206e81ae982ba00ba439d019d3f813a023a4087a1b68083d82da00da43ad20d680569c12d03cd20e6903340d34c007804d21c690fee0634f0234043483ea41fb80fbb03d405d480ea43b501b53816a06f7403520ea806a986aa02aa405503953e0ca804a90454802a07ca60f2807290d9482ca00ca70e940294824a4025017bb0d140514808a070a7830a010a407ba1fc80bc980f2077241b9205c809c9c3d900d921ac905640164c19903bba0ddc00c9f87d203d240e921b480b4980d2075241a92054805ddc12903c920e4903240d24c149004921c490cee0224f0424002487e241f100f130dc405c480e243b101b138162006243d120e88068986a202a2405103913e0c8804890444802207c260f0807090d8482c200c270e840684814243c101c13030405048082070278102020243fe20ff007f186fc02fc407e21df019f1c13e003e21ef107780378c35e015e202f01cf1fe0cf004f104ee823c003c61f700f7103b882dc075c702b804b8805c43ce003bb03380d38809c438e018e3c3f601f621edd03d8076ec0db835ba0bb1056e01d8e1db00db102d8866c026c601b01eb107580358f86ac02ac405621cb00cb1812c022c401621f300f31c0e60366202dd06980298c126002620e300631e1a301cdd0518870c030c604300831001887f401f470de801e88774419b80ba3026e0f6883b401b47e1ad00ad10168873403d4607501b5105a880d40754706a802a88237401b802a30f2807288194434a03ebbc14a004a21c5107ae0628c10a03f22075d07c803c8e0b90039106c8806406d760e9006910d480548f80a40724419220490089187c4074441a2205100b5dc122002221e1107080d08c142004221c10035de1d5c0c110408800407f8607e01be105f080f80778706ae06f0817840ab813c304ae00f087b803b87f00700fb083d8402b83cbb072e032e835840ac012c38058069743cc20a5c0e6180970198438ba0c5c0861e00601fa10dd0811702e8603a01da106d081680068703500d5082174154005430e500650812800287c3e401e4207210d900590c06403a42005d06900290e092001210f108388018861a200a2101100fcef07ce0e10830840840104300100fe083f040f80378382f001e74373a1dc00dc181700670413800383f0f60076081b041738158301600e608330407383b3b81300230401820d9c059d83d001d04133a03401d41e019c094100a087900390606401a4105208090071070620042087a741d380d3b002007c082e000e07c3b001b02058100c00740c0d00353a0a9d014e0e4ee0c9c02810e408127032060480008107800380f0d80044e87404120002030f0007008180434001403808007004013a1f1c0c0183c70100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3fc98fe6835344f9137c98b35837ea4f93082d1ef087f3257930801040482e441322098105a98334c2ea60ad30419836cc1062081105444db26145a0aa3116485a8a559331c106fe4cb263faa0dfc9164c310c1b861f6c9664c23c41c5134c98f7d837ec3f56166b0b838341c77813f49857a833d4126d3749857a8299a4e930bfd1da4c37f42d7a378099a4c23d43e7d23498ba8823527a930809072287a8c1a0a0b051eb04a526186608d30fb94852610120e450f5185be43df20bc49d24c892413ea1ef504df489261bae16f5049b4b1261baa09d69a24c3754167d24498569832ca70930d050ff08216260930c2d0f51820f4187a09549bc4c7f544f133d8905164ee26186a3b3095c4c7a8c18260813062c4f6262e2a0b1505b28962613ca1f6c9cc4c24ec2e761fab04b585c1c160e3bc09b44ce604160d26899de882d5a75130c01053087e8410812289870582f1279130833051985d4c15a61eb306598b64261130dfd1044c5b547e1323710f7d4bc2610121ea305268dd845a1217530f59822ac6d212d09840487a8c3e660b4b069585fc43fe21e7504648918412452609840487a8c3e1a088d17f882a2456e21eb30f8985d4c3e660d2b0ff8822d412452ff1840487a8c3f920b4d0bf88318c47e33c210f994f7c6100208090fa58332c15961753056987b4c16a61eb30659838cc2fe21ff10fe482a24196217491e684d3c62e0e0dfb18404e3c63faa29b09478c7ffc2f96172b13b84fdc63ffe0bcb069589dc62cba0a229db8c28743ed92b7184048e9c43d4523718fd585aea7ae32ba116b8c88c41531357187228304417b2083094b8c2044106131718b828284a42e30c01048a82154154209c104204e9c63e1a088d1eb04c9c612760b3b1e38c7eac2cd6170706fd8cac270e3171511308c1c62eca08409038c5a541682166497d8c2544108137b18ba987cca4f63093b059d87eac2cd6170706fd8d6025b630b7104c04d6c6122a25b18b3582cea7363166b062d4a6c670c21fab0b5d85c1c6b020dfb0b358316c16763cb09958c2ff44f020dfc9e58c28b457420a9915988a4c4173a0915070e87db27e6335e107224bcc6128a09a90b88828c276631e650b8a4acc618022ba1054c8a4c4122a16d505e087c84108129318600828b413ca0de51718c7db46c630ce90420498c61c8a1ea30bc987e4c18c522318600828b411d21f690fb682864108128318419838cc2ea61ed3045582b2c6322082c9de8c30042cc20861042048f461812094504d18233417f217f904c485e241b520ca49f68c37d46dc12ed18400820c43fa2094105108260265a308330f998e44279a30981051082f4269a31f0f04ee82f7a71a30d3706ee87eda61a31fff05528371c3fce17b70b3785a7c173e085f0b2f8a54462a12d5186008920414c21fa114004a54644020b0e98a8ce9441a3d215186008210412c236518bd587eac11d53a51860082c3c2cc208610420835ac16d6177b060082514161e0a390b30821042f560a6b0fd5859ac3df6088714484f6464f820cb296c8c20243fe217f1046487f2415113191840487a8c1a9a094d1b48c2a242d1a0c629d48c5eac14d60d6b0fd5859ac16d61efb044385dec51233c0116f04c2461c8a1ea30bc987e4c3d8a09c506318ac4611561eab0ba98374c10661f3305d98e4463fe222110bf84c4462f560a6b06b587eac2cd60b6b0f7d8221c2ef635809108c20243fa2083105e485d2415113811900082102502308090f5187acc11560a890631822343e062c2095f0c9084196933e185c888f863fc20a889ef0c253476c12de18fea8d6026bc30bd91d70497862ea60ad30f598c78614660ccb1f70c20b475c21fcc9b70c35ac7c0222e09d70c20243fa228e1041848b862f560a6b0fd5859ac1c0e08871de04a38618520cc90544483862ea60e4b06ba4bd86158617749bb0c3934149a3b61840487a8c151a0c8d1eb0c2a2418c60bb306e987aaa72c30d1106a44a5862d520e4498b0c2d241a9121618600828b457420aa1050c8df041a292a618ff18c9863e260c629130c28b4162a171505f28df0248c31fe30f464e186145a1f9b0f7d82ff41bfa2fa195d082a64103a0b9d0fb64ae86128a0a39064c48e86162a171506fe82ff41b3a1fed0fb64a68614720b0e98d0c7eac3df521a18f7d837ec3f56166b04bd85c1c1a0e3ac09950c5eac14d60d6b0fd5859ac16d60e07044385dec758120a1844687c345e430a8905a68318a4e4308090722822a419520a889190c253418c53d218600830d415fa1efb06fd87eac2cd617ab059d821041aca17149310c5c341822082d054a8be0411953c218ba9822aa58430cb5041689086189608d304654a08611a60c4a9810c7eac2e0d20218fea8347a7f830de317e0c7e0c3ed937c185b287db24f830ad305194ef06145a09a30b5182a8c10860c4316208378a4b8309a304218344c18e931c1851685a8c15460c4317204db06178a26c184c282a227583354104d14ab061346097b05bd87eac2cd61efb07038221c2dfa16a305518210c72812f4184d187bec1bf61fab0b35825ec2e0e0d071b204b5062d7a1f6c9aa0c2a8c528239418b498378a52830a2d0b5182a8c3f062e4184ce87db26c8316a315208384c1bc52a41851685a8c154617ed1620c7b0c3ed934418f518392c115609751820c293418c520418f868318a7f0317530fa54be0611a6098a9bc0c59f43ed9278185168268c2d7a09bd1d8048e061c9a0a889ec0c2ff455020dfc9ac0c2ff453020dfc9cc0c25ac2e7529818b3e828b413461f6d055e825f41bc5268184be8ea06137a0de29540c28b413461e7d06be87db4157a0de29240c28b411ba095d0fb64c206145a09a305fe837f43d7a0dbd1d80c7db414fa0de29980c200410121fff05f78217c10fe2e009c80c3004145a1f6904748e0027c030b6b0bbd4b80613020a891300c334c74030ad306d94a8062fea0bbf1e00488061bba0d1e9e00c251413460a5304a98378a70031f6d1400c21046003177b1000c2dac1ad5) (ReplayFast.packedGroup 6 0x9a30fed827ec194a09930b7e4eb9618020a2d05d287e9410a93ce59fac8266259cb17d50b3e87bf249cb09591e008a39660421f5a9872c20cc1c6617530f6987acc159628310fe64ad963df60bfc99b2c2ef4186a0bfc9eb2c30d43cca0bbd1ff44959610021ff110b28250417a12165840487fc42fe20cb105e482a2274cb0c0906a483944574922658fe682a3447012c65860085b041ac2365104204a196100208090ff885fc44a8a0a21176c49e96105a2aa50fe64ae9618120945051685eac1c360cdb04bd8352444621f6d0422879f42db12ea5861687a8c3ffa080304914aa96111a1f0d1c4248a96105a1f0d100c8318a694b2c99110849296111a23809c52c28b43df609fb0fd5831ac12f61f7b0fb6823a4564b0c43048e4cc9616a60cd30ba982b4c1b6632d09292c2324151139258fb68a49612f60b7b0fd5859ac3df608871e00827f2744b16d906a882102644b098106588f09612e20a889612c2d4c19a617530569836cc4f8930258516827f43dfa3c01066e8ad624f8b1f330fa58b914105933c5860085eac12b60cdb042087a64675139c584ad8336c3d320ad890e2c3024128a1ea904d4835224d8b099904ac4eb16128a0deb05f587eac12d61707061d8bd12498b0cb11c62c35c4130128c58fd58c31612b60cdb198c4fd162f0a0c7897a2cf004194937458fd5837aa4e8b1e8d05e64ed161a561f2b0ba98374c16a61eb30b59895163fe22c390bf84a5161c8a177905ab4851613463c011df44b9165b221fcc9b22c34ac550a172a9d22c7a8c2e1a082d0fa58332c2ea60ad3045585cac508b0d23059182d0c3e060c6297c2cf0046b0137859038832524f0b0c4d0b72825d2570b0a2d04d1838f4127a1efc96c2c300418c2242892c2c5eac14d60d6b0fd5859ac16d61efb044385dec61013a85864688c82550b175305698332c105a1fcd1a42c2a34191a3885840487a8c3d6608ab17904fc16101208310fe88204418520a889582c5d0c16e933058f5187b2c13961753056987d2c15562e049482c5d4c15a608ab06658b816105a1fcd1302c323460813a0584168dd843f99320585a98334c2ea60ad3041987d2c1b663ee09402c7c543e96175305454ffe61c8a0b2f0bbc85d5a4ff308090f5187b2c13961753056987d2c1b660aab1cfcc20b43f9a0a8d06468bc827df30bdf04fa87b5a6df30af50f6b49be65cb20c009d7cc37542ebd2af986ea87f7a65f30dd5044748be663321efa9e7cc391410a609c5049b8387c17fe0aff1c0c483e614d63f7997b48f0025ef30b450662827144c623269045587aac2ea60dd30f99895e6176622789cbcc30cc5f02169498bcc5c34105a3e798fa58332c2ea60ad305a987acc196622798400820243fe217f10b58826c4507128798bf687db260f308450b6c481e61802094504d182c8412423519066c8311477321e989edcc38cc53d21ed314b4496e62f220d4d18244a6e618020a2d0fea838542e422151066082794126a1f6d0bf687ed279730e4505ab835e4141d24b98f6585d4c179528b984598234c1be520b984a2833e47da23bd09b9ccf0843d1527398400820243d460c631934822ac3d5609810ba98374c10660bb316cc87f427c7308090616821c4151a17490f4a859941bda16ed05914b0e6100208090f5882ac4507309810b3882a22407316e706378235c42920c0b07058242c2ea60ad30f6982d4c19660e331cecc7fc45da217f098ecc2e1c13ea1fa69f6cc9b6416ad2ed985e885d2410e126d984fa87e3a75b31fab04bd8cb662e0e2de0916cc21c43fe13cd987228220c120a0a12926cc5b2c1ba60d0a946cc5e5410aa0d8d05484fd6616fa17d50f7e4dd6615b60c6b0f834ed661bc62b598fb68b0a4110d235997f4821527ab31fab0bd54b566128a0d7d062285bf4194a0bfb04b5830ea7cb317d5052a4b966164209210fac49966137a3f689d2cc7eac12f63270992cc2df4675122598f4c8236278b3093b0fd5825ec2e0e3c0119384a16610020831041085f427f331fff063f85a3c1bba0cde9dccc36f41bc52b998b6d8376c167208789eccc7da410812d998f4882a226b331fff05ab87b5c1bba0c3698ccc7eac19b521998fd587e6a7d331fff05e5834ac2cba0e229d4cc200413020ba105a985d4c2fa52c998ba987aca69331ff704fa8255a71330d7f04fa82f5a61330d5f04fa82b5a7e330801061685a94134a171f060882a5266331e990fac48c66155626309e8cc2ec42d912d198442829626a330c01049082c842db1291986008251413460b7d04be826641bc60885141482964118216e89e0cc7eac12f52c1986f28f4826833093b120ccc08478013819872287b1456222630900cc29343f993fe9852a8bfa617fa37e9865d831ac13f53be986f1825f413f933e998108381a47d308310fe885f84579135e98ba9822ac4c6139e985be8cb2253d30e331e4487b4c15961fcc9774c38a4170a0c629374c28b413460c4304218ec0245d317530bb94f3a61b061f389674c268c2d460aa318e08210c2d260b7b1fb4c378c5ed3166b04434dda617b20e4493b4c7d043fe2382905e94cda63dd20a9891b4c381c160e1fab04b585eac12f6316894b4c2b2c10593169852d8f5c242d317bd040e82a625cd30e331d9487b4c3f26090b05e24c9a61c8a0b53066985d4c15a60c0b0555884a250d3097b062d8f5c240d3081d0f744fea62d7a091c97d4c310c3d7a16a31a1485bf2575325b106fd4cea618020ad90f90823625b530a3904c74d6a61a721f3892d4c26047353175305a94a6a62d460aa304218faa613860de29754c2c4c1bc536a98b838221c3f56166b070382dec6d913ca9851685a8c15463bc1062185c1c3eda1fab0fce87e6c5741372986318f0843e953b29872287a8c10660e330ba987b4c1156090b13188318c3d0a0bc49094c98c417893e298fff8e8a41b1e1edd0f874e8a63ffe09dd05ee87b7a44530819060c8b8c25853166b05bd4d0a66f920d069214c5e84108138298469822ca5053094506de8221412b1)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fab04bd8edf26efb1fff151e830da76fb398914964adf6128a1fff11bec33e41b1d3d7d933e8371c3fce166f0b4f8357c1bea0b0f1f3ec251441720cf91776499f6101209450f518eaf415f20df906778387c1bea3ebd135e89b341bfa0bfd167485cf41c0e1fab04bd85c1c65620b6f06088a434529208589cdec20043fe217f10f588e3127d7b09450f508bbb44d7b0cf904874eaf6128a373d065387a5c13de17bf057f837d4417a2eed067c87a3a417b20b90f474fcf61bfa39cd05fe4dcf610020809149e824c41a6217971318822ac2ea61f3305f88319a527b231d0f5089f743f4e1ff705ff8c9a4747b0937151ec20041342289c911ec30043f36093b064c85c54162a0aa118384c0f62f560d6b0fd582dac2ef6386093eec268c1bea32dd0b938325c12c62a9d06fe82ff475ba3edd0fd58c5742d1d3edd8bd5825ec6382368914964eb76128a0cf90b474cb7641ba0b6104c38269c553a2631045585d4c2ee6326c906ec25141346245d0b638379c1ac62a9d1eae88d7619f20d0e9eaec343c1bfa0bfd18ae87eac2f5624ec98aec3004145a1f9b049d82bec15320c991dc482c54103a0b9d05508e4042f79245d9eb68251411f20cf905c782004185a26311934822ac19561eab0ba98234c1ba61f3304f9838ac14e60bb31d4e85ea418d2172d1e7487cda753b229d05ab4aa763df63d591e3648a7610020e0f05078c27417e20d71144ec36841301309d84008202413e21eb1055882604151208210726838a2463b23ed04c38259c10ae26311934822ac3d56175306e987ccc17660a6712a28239a543b09a3046689b341bfa0bfd16748381c120e1fab0635825ec2e0e17bb053d8cac44dd217b5068987e3247db38ed05d38307c3cfe0bff06fa8251469da2eed067c82e3a5ddb26cd06fe8b3a41c0e0b070fd5825ac12f6173b13c44d3b641720b8e9276c25ec425938ed93188c9a411561eab0ba98374c10661f3305d98b9b416c20c4712b64f5b64d9a0dfd14b68b3a24adb178712a285d1a52db0e070fd5825ec2e0e35809736c20041012306d0bb087d841ba1326d85fe85cf47e993c6d8f7d837ec3f56166b04bd82cec5259306d9816880b47d9a0945047c833e41bea0d3719e68c444455a080106008cab43cca32711caa821041882098105ab895142fe20d7106674cab65e5a0b569156c202412f61fab0f7d837f417fa3d2d05448c734665a2f2d92a285fc43fe20bcf06ea88842665b09d706ea8a5c27a5b0b5712a285fc43ce20cce9c96c25c42fe1292d9c3883002625b0e4d05ba484b61bfa31c107038341c160e1fab0b35825ac2e0e0a9b041d85cec4f123a8911e88d602605b37cd1016c35dc105e25450beb4df367d9a0df51ee687adc679b16cf12a28335a7b9b26cd06fe8b3a475b20e069ce6c36f43d7a281498e6c26f42d7a28149f66c7fdc165e2545049b49b365e8234c910d08a492659b171d0fd648b361bea36a89e66c28b42e0e08870fd5859ac3df60b7b16a082ff27e9b0801040485d8411c208589da6c8e3417892b4d8400820241a561f2b0ba98374c16a61eb30b5982a243fe217f106588b6c26c9b08c30fd6499363d460c63045585d4c1c560d2b0bc182c8a689b0df51de0491361a460b230f818de32609b1fad04e582b4c1556378d8ba18318a4f1b1fad06318272c15a60aaa91c6c224c1a453d8d8404839143d460a2905c28dca41799318d84de82c4a431b0c2d0f518348c16460c830f8187eb43d9609cb0ba982b4c3e960aab193082f32511b0b11042882102411b097d06c94fc361c3631a1048d8346c2cd60b6b05bd82a1c62193d0d8b86830441baa397914864e436150e32b09486c37546ae1310d92408cac2421b095b066d889625c1b080905e68393415122a0d8ff083742641b17ab06b587eac16d61efb0bbd8920417f9280d8f5982acc44f1200d864182c8c5feb0d2b0f9585d4c1ba60b530f598a5d247eb0c2d107a85d4c3e660d2b175287eb413960dcb05698374c51e936f58404839143ea60cd3046982b4c19e60db3054482e44130a1758947ac36cc13a62278907ac30b416a61eb30f65889e43f5a16b317528374c3e553d7584d889da25aeb392505164d5d6710a0bcc92bac202462ea0e4494bac5acc44f131758f5989b047ceb1ea3045582eac15260c629d3ac3024119a1795042a87b242f192c75859b82d9c4d11247585558260415a60cd2983ac2004185a1ea506d2831bc153e34409ddac2df419b12bb58b3e8370c18b923b594a287e3a7b6b0de504204b6d616fa0ad89adac3004119a1721115a4a6d61aaa17c306c9486d618021795052a82304122a175506aa87bc43e5122b585fa85c52796b09a30466821542f2a0c91048985e32616b0c01051687e9412be3ae511ac8906411752b3584a2820bc42aa08a504128cd944b0a1efb04fd837ec3f560c6b0b358386c12b616bb04dd825ec2e0e1e87040d8266c11b617bb062d82cec412a17cf0f328f35477a927d586f285b5277ab0c010604828b41346095906ac8f5941332098d06c68378c1a920b7d0ba6824a42daa37e506f287db415d208409e6ac3004181209a304488324410820c7106a4824a41a52093506f285b54122a08d5148c825f41b2a0de30521821d272ab0c011dc485c841c29215584a285f3c3cca3f1519b2896143df609fb06fd82fec3f560c6b0b35825ac1c36095b04dd825ec2e0e081b04cd8236c2f760c5b061d83294412a3995049a8fa52732b09a31eb28f794131a0de29f4ac3024128a09a304488324418e20d490522821141bc6099904c68296410ea0a430b744825677a23d709f8ac30047802170704438321c3f56166b04b587d6c12761efb053585d6c4c2a0891042083794122a3bd105074985679ca09589d0ac37ec542b166b043d82fd2442b0c9104e44f05613460c9105c68f7941bc538159bd885fca502b0a2d04d1825f42cfa3b5897f2c32842da937e58604828b412520d290b6a85e741b253de596ac8c79418d60d5b046d89b1253cb170706f14c796128a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc451e0a8378c14aa0b13110a82ed419c930ab860482514134617c50f82822142db20d4906f185fa43fd2174d0ff285b524a570c0105168268c1332340b1414839641bc61f690474825f42e9a08410fb685f942da9342b86008ff2c1332340b072c825447b313fcb860083024128a0d5105a8821041a921f6919f94f72e1802094504128389412b20d5904cc87da444620b7d1d124db2e3f560c6b04fd8b52a55973c01162588b2e190e099904b585d6a6997097b05bd85dec3f56166b05b5837ac12360d6b132549d2e110e0a870b3582dac14d60d1b13254b52e12f617071e008e92a72971efb0bfd87eac16d617ab070d85fac4c972d851cf14e92e145a09fd05fe87a7478970cdd0fb64b12e128a092512724912e128a22f304d14a12e185a1ea305918348c150608830fa18330c4f192b8b861687acc1b6617530569834ac13960b23069182a0c19861fac9f45c364c1bc52e8b84008f22c3d45268b84d185c1c3d0e0de304e1882327917270b1c458318c176224749c45c20043d46330b05268284448ea0c629b85cb2643e95270b84048e82c3d452b0b970582022661708090f51829341c9a0c63045587aac2ea60dd30bd982ecc4ca52e0b8f59831cc1c520a889d05c29341c9a3d609905c386c7d661fab0f2e8ee8a68170c0904a287bec13f61fab06358386c12b608db06a4826643e0a095899f9c7c141ab123f38fad8236c3f560c6b04bd827ec7e66167d04fe487ce10120bcd07268293415123d4905d8828442d9122f387298314c1bc52cf38404839143e92088d0b8283814492520f3840485f2410520a291d9982f3276e709330f9988b6266e70a2d04d185af4137a3b589ab9c20241c8a1ecb04e585d4c15a60c0b06d98db026ce709a306f18250c3d860ca29939ca0545ae9227386008239411820a549a39c268c3e3617070f9485d341bc5207385168268c3eda2d75132c82dea77671ecb04e58372c2ea60ad306e987ccc1b6609d312a24a6ce151231b38682886ce111a16c89f59c386c12361fab0b3587bec16f63f329959c28b42f560d6b0fd582dac3df6177b0fb687d742d7a0bfc9f99c28b45c461f5d0fb649cce3f56210c9d99c20241c8a1ea30666822343e1a2ee90544494ce62e20e449c99c20241c8a1ea3063187a3411260ac905e2498ce11a608b30bf84a8ce1562323391a187fc2446708c90f464f0ce12e2312c9619ca08411653433844685ac42d6938338400820cc3e661fd1051085fc25fa708d30fa94df4e10023b6304044ef4e2d46214305514cf4e16a60cd30ba982b4c3e960aab04168b54c3f9931d384558874e19962ed29f69c2aac5da7082d0fe689b4e10121ea30526839346d2122d385f18318a79a70809066482b2418b124d385be8c22271a7080905a98334c2ea60ad30419836cc106233e10fe84ad4e10121ea313188e7e27aa70ad3118c4b54e101220a10f514954e4c62082d13188c6443f992153840487a8c3fea080d06e64994e2d920a889d29c20cc6bd230e49929c2044151a16949e29ce96412752c5386b58f80458c5245384c88260270a71f15054a4a14e3e96259306654814e1c8a0bc5126c820b26f270999141449e4e538626cd06fe8c20467d22ce89ec9c2bd411ad2d938419828cc4b271753056982d4c1966281290c9cfc346cc60deb0bf587eac16d6097b0b8385fec65613c939a498b24e77a21e8e9a49ca24c3d1d249385c187ad27127179105444a24e4e26371304bd87eac3f3633129b89ccf8c70c1271386fd859ac18b63313854c825a42f313d139c89826fc3fee0bff1be14e44e185a1ea318f182eb43ffa0a030b5f828dc742738131509c202416a60cd30ba982b4c3e660db31c714e04e5fc62813840087fc42fe209b116d84bf8e116608d306f9824bc1b6208b899f1c7eac65b123e38bb882ee27bc70bcb0fe585d4c3da6280c9cf1c30044ac60c0898f1c202464d22631045587aac2ea60dd3041987ccc3e960bb31fb1859dc12ae38e38ff885fc412e216b105444fd8e100208091b9188d8c76c71ff10bf882dc464492363866b8299c2f0e206306eb4958e438a0a3106188314414a2396104204b98e2d220dd09b31c3004181221c51798828c41862288d06a44b18e2f560a6b0fd5859ac3df6088719584818e16ae2f2315d1825ec3f563ba38f7d8b88a57473271171183004145a1efb04fd837ec3f560c6b0b3585eac13360c5b13448ae8415322095125187db43dd2085d05e08245249470c0104b2833a47b0609149051c300444520a2c9791cc30c13ad372384a2823e419f23d4305ab8e6f444f217ce9691c28b4134616bd04de87db412860de30f618228a5c470dfd18e682ff24c470c01051687bec1bf61fab0b3585eac12f60b3b0b8a82c5412ca0d650fb682f94108137c39934898c411561eab0ba98374c3e660bb3113c824da4b870dfd134082ff25387258304d14c70e184e3ac317a085af4137a281506fe4eb0e17fa23590f7d88684182a1fab0b5d833524987083105f087f844e7130c38b86837547e0a0dcc97a1c200410120ce105138f434104d33438bb885fc2468728b9045c4f50e199e17af0f5787d5c1b62263111f887fc24287278305164f90e145a17ab06b58c8343f560b6b0f7d8381c2ef60dfd0b518ae0c15453843851685a8c15463c03059d859ac1bf6278386fe82ff45707099d143c4ce0e13020c4104204f60e1542084096c1c268c4506258384bd82dec3f56166b0f7d8381c110e368386fe82ff42d460aa307098e50245070a2d120187eac2e0e3703068382c1c2cd6096b06fd85cec474137038b5182a8c75823c0315d4837f246071fff0f7f85a9c1b2e16f705f785dfc157e26311934822ac3d56175306e987ccc17662279061b4f00e145a17151bfe82c5248070a2d049d8381c2e2a0b150b5182a8c6ffb0c1d0bce87db277fb0a2d04d18270c1b863fc09efec7ffc1a6a3d7d0f7f85a9c1b2e16f705f78217c2efe26311934822ac3d56175306e987ccc1766377d0fff830dc4a8a0e2e987ec82e4447a) (ReplayFast.packedGroup 6 0xa9906e78828c1af20a051c038876c155d3d37872287a84547a09d112d38326415320dcf07278828c1af20a0505578a8de150a3268991bc80dc446f2a3d1e1bc2d4c19a61753056987d2c1b660aab1733480de1c8a094518488c39c48ae0aaf1e6b82f64640a2ed7123387f441c9e16911ec082fa42f0a28c50f7d4bb5e10660e330ba987b4c3d6608ab05658bb4a79af0c0105168c2041bf6166b062d8f5c45cae1f1905908306458ca1f6d0f5e8e29266af1ed51c8b8d55c547a2d969aabc2d4c19a61753056987d2c1b660aab130b4b95e10020c01072282b041b9e084106bc87f04584a23fb0ff84915e1c8a097919a14a15e6dc22cc71a648ef043daa0e07058387eac12d6095b066d8296c6b2d2d979ab88b19a6b2f0e45057a8dda4722e3497054c832644b4e20a306e78393c155e0a0506bc8f19c592f0a851ff34d25e1c8a09450f508c24478ce08310fe88393c2d222a170f4c8b6d44cce1fe1064285e1457ce097905574e45e10660e330ba987b4c3d6608ab05658985e2faa2b530baf4a85e16fa0c01051685bf45f5220790fb6821043fd20ac10f8c4805e3fc216c89ff3cc9a454792fe787088f4626fcf1f3d0f418284a77cf08c313c24af9e10020809072282f1464d20c0b070585d4c15a61eb3065982a2417921e9106f88250413012ae79a338930a65cf083114b885f844e712ce78722824441a0a16c89c73c7ccc4bc20cb29873c7ccc19661753056987acc63a5276784008e01c584a396711b3c5d4c3e6617f10ff882dc447f539678f59822ac4a8a0cb305698874a5ccf263117694d99e161a0b129333c3914140a0dce9533c7b545f09326786ea8b88c2ebd3c679f7d8b19e2faa175e9a33cde9c1c8924678400820c43fa20be112294819e18020ac10460835626f4f0833071985d4c3da608ab0485884a27b4f2e6907224b69e131a084318c64969e18020a2d064c82a643fd217e917184ba9e2d460aa30fce8edc2754f0bbd0600830242faa320b17118f49c66d62c530648822441a922fb116cd4bc9e106a32da9b93c20cc1c6617530f69822ac15962e049e93c5f5466d60c9104488806a724f26310f51820b4750a1fcc9f13c3004145a32c70fd5825ec73123ca9048382c1c18d6096b0bdd85bec14b60a9910b082074108217bd06e085d944b812bc786008ab04731234c91e5485bf4120e0b0717c3831ac12d60b65062187dec14b6091d10b08d8c2658f0e071b238210c2d452cc797038f51a698f3d6d06b78ed1c3f56097b109682fec12d6169b061d88f42768f0c9b0bed88f42668f17150bb2883ea7a8f09a311238258c2ec6168f19238f61c17fa0dfd15238337a6c8f0a2d0fcd82bec42d12a4796038c572648f3bd1066f4891e488e33071de8835bc7ad924479eb68e11e181209a30bfc87fe43ec6318697c3c28b463821f6d058382e7412d60a5b064c4f61e3df60dfb0fd5859ac12f60c0716834c61e18020a2d06b788c1c425a0dfd04bd835ec3f560c6b049d8381c17b60a070b8a82c541546176506ce8210415420ca11e034ec1e2de60bf31ad44cc1e1a1e3d6c9183c9b3478da0d6e9683c28b418b60d07064c82a8c6d921f9d0fe14f81e2ea634849703c5eac1ad61fab05b587bec1c0e177b15644f01e10f21fc29603c7eac7db934078fa589cec19953807872282d14198a26311934822ac3d56175306e987ccc67f70bb312a248fee3d6209809efdc82ec1c892dfb840087fc4498a17f09cfdc5a743dc929fb841687f34191a2ff09f7dc375447d12efb85658ad4a6df70e1b048d8346c3f56166b05b587bec16f60a8717c2493ee14d63f7918884a3ee14d63f7912c2483ee18020b151bc4837945001277b8600828b4174a17a5048a48dee185a1ea30f65822ac7eb5257b8f5182d4c19a6175305698302c16961f4b069582aac16460d230b818320c18c639330f8982f3270f7094504928f00451ca0a589fddc2514184a3c011bac8236277770d49045087ca2677709a3185d8378c13f609bd06358e6ee1976179494ddc7a8c17160e4b0455825d418c61f03071a4eaee6ab60e44955dc2004185a1f330f3985dcc3fe20c590ba087bb42ed130bb92e18268a41770bc519348302c1c16273b8ba982b4c3d660cb312a248cee1c8a09d910ed4b4ee1c8a0b05068287a346ae9293b861687a8c1c5a0b4306318993411560aab0f5585d4c15a60dd30f998334c4af1243b8604825142f8a1f85058982e341a912fdb861687a8c3d660db305d985d4c15a60dd306958272c3d560d2305918220c41b521db872282a1470b52edb860c831726db71f2b156d8374c2d652adb9c968ad3265b734cb1ca588e6c5f0a17071ba289d2a71b7094506a982774194520db85418fd6e18c60b430fd64dd6e77660d2e93adc391416f20d2e95adc39142e563e5b0569832a44511355b85428a12c5716172b139082b4c45113e5b8404839141a56172b0ba982b4c3d660e0b13908db0258b70bc10f744d16e117636cb065d4e16e178a326907058912473793f9b86b58c44416d6177b11cd4ee6e18021f2104908226247370a2d06ae8f12a5b370c01060482514145a09a30f7d827ec17f61fab0635825ac2f561f6b070d8256c2d76097b0b838236c1876084106a4826647802231b0b3e825f43eda0de304748b46246370c0104a28268c5c360e250be2822141bc634730ba68bf925c370c0904a2828b414b208e9111887db42fca16d50b94834a416520ca5058c85a8240370c0106048251416fa29eb0f7d87eac2f560e1b066d821041a9209510bf48c1e253d71efd06ae8c09243d7094519b583094124a3c01156585c1c3e0e0887054382df43f560c6b0b3582dac524a1f5b056d829ac1a360d591fe5888c42db1336b93358b52c749609fd05fe87eac16f60b7d066e87d6c2cd6281505ad8de4a4cd70c0104a2828b413461efb04fd87eac18d617ab070d8256c19b60e3b0b5d825ec2e0e171b046d828ec197616871ee58d0ac4a560b7d1855835643ed208e91118821043eda3a650b6c835743f8a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8f5057a8375aeb033dfd1e895560667fe0808b2c0c279419a9458186d98c782f3030b7b054c8ae847ae23c9eb8c0c39142ef22d5eb0c0c302413467c810bfc820142d8e0de706db879bc183e0a1f2140830d44dbd4a818fd5859ac12f6628186fd89d228503203f06875f2062faa5c8185168268cae0217fd07018240c1bbe2ed7072293c041bf6166b0683838dc5abe17790b3c8328c2ffd4f019cf48919c3e9d57018600828b4aa0216690f3482fdc10ee7301976b87f442d2224670b9b8e7a445f23bb4a680c7e6c725e0c5aaa80c3004145a56010bd28797ca2016901870a924061276392f059d544065dae1fd10b48887bc48ce26af05278213449a556018604839141346680112bf960041c1a0d0d0b93879fc2fae500116af85de449be167905bf87cfc63be0df51ea3560064efe31feb400c95fc3f8e203f0f87540063fa224670b488353c16fa25df1cf449ffe16f2082e9dffc34ac4bc2172a99ffc20cc1c6617530f6987acc1596082d125287f3263ff0e45157f8ebfc3fae2d5f06bc830ba75ff257f1b3f4abfe171e1e8f17118d4bc3df61fab04bd85c1c41fe23b51bbf483fe5efe344d11bf4bdfe2cf2377f96af82d5a4eff0e450bc38b57c1af2174691bfcbb5c72fe0c8e96bfc2b0c6aff16830491495fe42fe0a669cbfce9bc3e96175314f7485fe1c8a2d5f06bc8239a6cff0945179f892fc2cf20cf916af8335c3faa32cf1e298b14c77a22e230f7d827ec1bf626230fd5831ac2cd6097b0bb587dec10f62ed70466820c41bc20bf510dfc3004145a1e65048a827941bca29310fb6821042f8216bd06da82472497f0c0904d18d57c2ff208050fea89b7a5e7f0c2d0f5187ff410060c1f0696822b4787e323f05ff87f54627e0a36949fc37d4598d313f87228fe6c77a22d8306fa85afc50260d7904974c8fe7ee225e114784f0fe128a1679067c82ffc146e092f1da28248a407f0945056f8347c5bbe16790fbc87edc3dae0aaf1cde8373a5bbf0d6f066f8fd7a4bbf3f09056a4e77e17fa37e9062a4c77e2f5632b30fd5859f43df60dfc936fcbb5c3fa216911e6f8919c189d3cdf85be82b6445f20dfc926fc20cc1c6617530f6982b2c4f493f5f9baf8277c6abd375f84a28354c3f6e0d1f11af4cd7e150a3da691afc7b5c6f5e2d5f9edc8e7626abf2e5f0fdb8e57e3faa3f9b1de88e97c6f1e0c76972fca97c4e3d365f861a8997e58a63a5f9c4f8967a54bf378f072287f547f363bd117cf8e27c13ae2ed718738e7641af20bce97cfc967c5dae21ef123389abc129e084d1cf48e3c478321efa92cfcf14c5c461efb04fd837ec3f560c6b0b35825ec13360c5b15d082a64793f24a3149887ba41aca09149c4fccd943df60dfb0fd5859ac12f60c5b104a49c7e10020809170f89e3c52e21fd1041885f8413021e91054487acc2ea61f4b1d024b87e5dae1fd1041885a441bc21ed70baf820041c8a09451cf785f545c4621ef123382f843df61eb30727826043f56175305be8e0cc738a09790bc282aba73df26ef0baf4a7be3d6621ee98f7ce1241c8921ef8404820c455de23e09b77c5f5443d526ef8bea82ef443d52aef840087f4410621e911677c2f84130134ef872282f1440a60c0b04858342c2ea61ed306e987acc1c6616cb1f9887f3246df0a390f474f5be14720b3696b7c7acc1156255292b7c28d46cc5396f8722835e41a5d316f86bc828ba42df0a390f874f9be1af21fce9737c5fc43fe20bd917684e9be105a1fcd0f86822344e153c6f86d98332c7da5346f841687f34129a27ae9437c334c740233d29037c7bb43e713faf939987bea5f5f0bd910a44debe7b9e0e4493d7c353456e13baf84d1825ec16f61fab0b3587bec110e3a8105fe4e6be3e660cb30ba982b4c11560ccb131889e924d5f1eb305d985d4c1ba61f4b0f55898c43f9934af9b3987db2495f1fe90f3e87c644332210c9057c20b4584a34069797c39141af2097906674ecbe3f363c71062d4ccbe5ef20e449197c268c1bc6098d19dd4d4be1c0e0d071c97c7eac2cd6170706fd8c2ea7c5f1fcd1f0387cca6c5f1f1d0fd6498be1af20dce9d17c37547b7235709917c5d4c15a61eb304558332c56a5242f85418220c46f5282f861082fc2605f0e45045e82c142f312fcf85a98334c2ea60ad30fa5836cc15562b529ee7c5de417bd2dcf869585cac3e56175305698374c3d660ccb0b598d33c5b223cce9d67c39141af23ff89967c319c17ae304e9e67c3914719e1fcc9a67c3914105a38cf90a98214c14ae3cf89067c2634137a3e5897a7c37a42eb1374f9174831624e9f0b7905674ed3e1c8a08d704fa85de417b2203896a7c7ccc196617530569822ac1996392690a7c37d441723ed116c1830d47c4e2bc69527c39142f261f9305a2833143d8a2ae69227c959450ca09809427cf6446ae1304f8feb828dc170e09d71bc7cd5c44f1f0833071985d4c3da61eb304558bbea5b1f09450bc289be24b1f348f07224e63e1c8a1fb7068f87b5c2f8e096f04ef82b7c11be0c1705548a15c3eea2f2711874d23e168a0cc50f62827144c623269045587aac2ea60dd30f998ac3e176637d29987c29041301230f930785eac3f561efb15338f83c3d422a3d1aab8e1827c1f3091176b8b65c7f35260f99ab8c8dc54ce0dd50f7d827ec1bf6175f0fd5831ac2cd636fb04ad8336c11f61f7b0b438316c1a0e3d371d53839143d320bd91cbb887dc1c9e2177105b487de1c8a0b7d1d7b82abc12f222f69d7bc251417d21785046c48bde10120e45122b87ccc11660cb30ba98234c15a61eb30ba5828cc1c160ccb169d82f14190a1685056c82a242d222a0c9cbbc39143d8a380706e7485de18020e45175b87c64158208410b908348468ee0aaf04bc8eeda68ef0a2d04d18aed43eda16bd06218328c573209c3121d8378a776f0e4505428915c3e6608b3065985d4c11a60ad30ba58382c19962d3b05e24bade18020e4505168346416422c65185b87db418320aaf04bc8373c516f0a05119d4c2de2d7a2b24905bc39141932) (ReplayFast.packedGroup 6 0xaad0ffb8d26418ee177906ea8d914d26259b11d028f1bc3e9608cb056985d4c11a6170b0be582a2c1156098b0b32859743e2a0b23069185d0c18c645b1864685f8c192959b1840487a8c3ffe3fc90fa58232c19961753046982b4c3d6608ab069982c2c131617cb0b328597416460d230ba18318c11060c8d0bf18f8e43d2a0bf104088f092c96323b5048782c3c1a6e0a8f0f478fb6465f20a4706b38223c171e1f8f17e789e3c547a57111a6787f3453f62f08b598c30b43d46174304618318c2e061facbe98df4443d9609cb06e585d4c15a60dd30f99836cc13a64030b498c7ccc645e0cb2b898c24ec783227b0b098c32cc80614131872287ffc186e177906ff538c6145a175d0b6e87db2cc631ea304168a9843f995a31846e833f43efa08fd04ae8b5d2c4630a572118c27d418cd7c3184fa91d02b8631fff0f6f5b0c61c36091b068d87eac2cd60b6b0f7d82dec721968318f4885f84130170318f6b8fbe48e81603190338210280630af51be95ff4610120d2b0f9585d4c1ba60b530f5985acc2fe21e7116fd82a2297a32f27072282514c5a21679067c87de417be0aaf06e78214c768a3bb314258b5fcfda169d186ea8bf3c4f1e20af2b888f8bc73797ed1861682b0c48ae1771049187ccc150617530fd682e2c1c961f1d071a8bd82a5a30ac3049158b461c8a262f12c782024a6a20a5d1a689bd446ed20dcf1da2912441a460b230504890bc2d0608830ba98bfc4d0c16f518f51837545f9e278f1b2295c443f9a082d14fd8348c3e263b60a9a8dc94417be0dcf040483914a4a217d5171187bec3f560bd90502825ec2e0e5c111efd90c447cf20db10ff887ccc11661753046987acc18e608ab0fd9883cc15124a518ff09a702e4a36c512928c5d7cc4a30dd517e789e3cae223a04b628c3914112a17d517119340458a61efb06fd87eac2cd6095b066d825ec19d670910f4c82f649b220b53066985d4c15a61f3306d987fc42fe20dcf29c8c20241c8a0a051efd82ac42f920a88a6c8c39149d220dcf1da2836c42d060a051efd8248c3fe232330f9985ae42ea60af3069c5ba46776e0aaea748c39141b9e0a051efd96a4443ee0e4ead48c20041c8a21db04c28361446ce4291840487a8c3d660af3045582a241a7246a106315124610120b2317ed8220cff420a88b848c300473de0bbd1e938f5c4192208c106b0824845b35571184008232c19963df11f3c8234c15a626af0699832cc489d43119cc787d7afa230c2d0f518db6c16460d23046185d0c3f5a17030631822ac15561eab0ba982b4c1ba61f3306698ac3adc2308091409839343e6608b30ba98234c3d661fb3054485ac459cd52119e6c894cc3d2a09410bd857046640a38e730c0530462ea60ad30fa5836cc15562552bc08ce91443195811850c8ae82d0230801061682a942d4a1ea506d285eb41b8e1fe70bdb859bc153e169f06cf82e7c14be165f06809278415ad53e18722834143fc231ef383082f12dbc3089f0f518e9bc3e96175336308368ceb820e4d140852786128a526106af8354cd5c22631045587aac2ea60dd30f9982ecc3fe208093f9090182d5c30e4510108347cb6c21edd3c7085c142d1a1ecf055887fc4116608d30fd98805af1c35f610b8f9cd84113e0df50f3290d042e2a20b9058757d86191a0dd504168f6e471ce1f4b0ff88d2942fe15b61bcb093584113e736184049008415121eb30ba991702bac30945071c944829ac30d3532b08e8bc2e3d6561844a90084a8c17961b9609c5841baa3db914b85c5863d461ecf055887fc43e6608b3065985d4c11a60ad30725822ac2e960e0b06658318c149a50a0a930c3914128a085330908a684a0c16c618f51822ac6f1a3074aa30c20241512270b0f5985d4cd0c30b4b0fa589d12e0c30b5906e85418652a243a0b030c3774161d4061a01082a22ff430e450f5182ac41c0a1ff10f99832cc2d66175305698374c11560e0b0f958ed3418c543a1872287a8c1a3e1fd5127d92c841baa171f201097c84f54217f10f9985d4c15e60e4b04558bd842eea0d390ba18318c2e0a1ecf2350c220c54657aa1bf9087fc43e6608b3065985acc2ea608d305698374c1c9608ab0ba58382c19961f2b2850879d460ea0923044187b3aa1430bcd04ba85a3472657f21855887b3abe430809054487acc2ea61f33122b822bc82420b0ead90cf0044596387aa590c20247b7238e722c08effc10621ff10bf882b4c2e9222110599821c44d5e270b0f3a8220c124571218b2e82c8aa24377c104a258486e5826220a090cef44dc417e2186ea89e3c3fa16e2184a287de474be3c010b838221c3f56166b0fcd82dec153220a315d05888610124021054487acc1366175304698212c3e96094b38108982456e2174304ba5c086196a0bcd3010c7c0c4e15402184b88e4b41c9a20e10f9953f0613aa346ebbe0db704184a09250b928229478023ac5044382a1c2cd60b6b05358346c7512256eb6e0cb14cda822192bae0c7c343e062be105e6517063e661ff106d887b3ad3830e450b588c6cae3830809072282f8413621ff10f99822cc19661753046982b4c3d661fb3051983744172229b2b960c5ac4111a1ff1161982ad2f9830be11eba57306521a0dd513c753306664a6380ba60c223c1baa48c105ab87a3c171e2fcf151e523061002080906ea8cb3c8e820931142787fc2de83088f0f4782e3c1ace32f91bc751d06640a38e738c056d0618020a2d0420881a4773553418533827d41cad434184a28f14c1a4a7d80b6a0c25141c722c531d4455506621a0dfd06be8eebaf2830a670f7a82c5ad2833ed136c05250618d61f7ab8a0c2d4479bd51418600828b4134626232fc08b48cb8820e1506b28259410821f6d049082c842cfa0cd5062e826542e461ec317545710618020a2d04d182794182a0de50fb68854411820ac111ac824741aaa0b550fc185c8c7d155f8186008268c3cca2da7070a8e55453720de304f28854412fa2d7505608c2dac70330911c738b57afb03093b1e0c8e622db03)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcf91c6d8381c120e0d07058387eac18d6166b04b585eac133616fb06fd8296c2e763bd105fe82a642f7a0e371cb7971643eea0df512c79bd243d7e3e7921948e7a4e3821f4eae2cc5c541aca1ee8a62cd1664b7324b990bc382514fb320cd705ab93e64192e083f284c834d4521a0dd519a489e3a9f3357991fcd95662af332d830fba8275c1baa32ceadccc251419f20b56a5ccc5f5ce7331787066b82514bb327d99851c82d5abb335fc92acc82d5c14ce3a5eaacccb1d414ce3bd0a2ccc3914f932167906bc820bce33308e70ba3825149d320a391e5c57a6671a624df123353a66b5321f750f7a8b31c11de4da9064756a66797216cf394c52a667f363bd0b94cc93ec77a23a5f2e6082f3af9330c0904a28268cc6320e0d0b938325c2d1e0a39067c942643dea332f304c54266527e1f3eb04cc30047cf22a131d379d0a48652083f06209c70463be084106a7837941aa20b7d10448e7a2c6330c01060482514dfd21f3104588212418921e8905b3828e419f26119058b9e504665e4118b08cc37d4543941199f3c83914de923a2f048b8b88c3df62a1316c990ca43f56281338e082f8412b60cdb0f99832cc2ece0dd10f4c85d4c15a60b7d0b488ebdc15b20e0b1dda82b9c190a09e90bb882f14140a73c8b7f4c2514d15245a9057a9a9a483d20d25051c87f64181e6f491d179bd04dbd27de99f3c9c70486516de98600828b4191e3bb706fa8db84fb021e651caa8ee241c1e0e1539948210283d34f692074825143ea26f491d1782754de825fc91e298b88c6a5e1efb04fd8988c3f560c6b04dd825ec2e0e17bb0fbd85a1cc1920e0f122b832cc15a60ccb2db48323cf19234c6a074c251419f22d831f218ef429ed30df537a48e8bc13aa76691f3c96da610020e4515098b64c8652281305009c70417c21f330659837442ea60ad30fe987acc18e608ab070587e4441e60bc505028283c128a0cf93d3482f3aecd30945064785f7c19f27a69afe48ef444b3d6a69860083024128a0ae10b7087b8413c20e47051c833e4bb520df507138a84c7cf228131d379d0a43e6608b3061385d4c11a61eb30fd993ea6128a09a321949c70443e62e2306a382c343df63cdf1cef87eac188a09bd14f2576a65b063a2f18e1536a6128a0cf916c19a50477a145a9860482514134617f9040285b1c1a1e0a39067c87d44768e1fab0bd58336c12f63bd1255487dd43dea3847047752aa6de923a2f0bb7972a4708636892664572a618020df504778f9e486520c4138e08210464b20c4eb454c3914168a0cc513188c9a4815308ab0f5585d4c1ba61f3305d9900c2ae530af5061b59ca63fa208310bc88364417c21fe119805cca613ca08c1056093b228653080104048a84c502609810f99822cc16e21753046987acc18e608ab0fd992944151220f3072687a4456156e29861687ffc163a087cab14d9f24d79166298f518293418c62e8b0455826442ea6083306e8588a610120c090722832142d0a70c91e6f5d0a62e1a6e1105e6590a6134608cd0fca821541a26178ca414cbf9c15117029844682f32a05309450fff87bdc1aa6080eafe4c30d458a56fc9872287e4c168a0cc53ac059f263ee20e28a3e4c200443e6245317065af2613020be106e85cf2615e617f3049c826e287930bd5071f5f726126e0df506eb5b7261a4a7130a6e4c2004101208ab055587aac2ea60ad306e9820cc19a60bb30fe88a5c41062683105445bb26535209a2a764cdaa4b59260c90fb68241c928230b6ad64c268c12f61fab045d8381c419e3ea905515f3265aa23662ae64c39141c0a21b2a664c28b42e2a0b1504b28962289930ad305b95e326144a5f80ac64c28b42d7a09bd1a575c32615120b5118b058326128a08f905518eff42d456f49961298e029e930c011e2c82ef477121e651caa88fccc0616b49845582aac3d56175305698374c3e660cd319fd5b5263faa2cc6a6a4c200410123f05054485f343d2225a90fa55a5264aea0c0ea4a4c5c142d9171498400949c413020c47069b87f547cf96e498722830b4c9620ddd3fc487b1c17ce0c6f054f8367c14be0b2d06568357c6132171f0bbc837546c8a1fff1d0287d2c19961753056985f2c2cba0b230f678220cd8c17f898722989c4bb1208c70b738387c16de0dd50bbc8ed3c547a0b530ba98302c5f5d6389922b82b0c702a23e2aec4c3914185a1ea3384487f74187a08630f9382a5c125a1f2d057f830fc13ea177906ea820243ffe0c2f324485d4c3e661e8b0fa582f2c1a5632530fe6859741c9a0d230544879d41b6617f13a44c2b4c19a62a3cb244c202416a61eb3151e8d01c44ca20aeb844dac24124e1717157c87f7c713221530fa582b2c2ea61ed305a9838ccb6132a3d14865ac261c8a79090b3c82b142ef20a5705ff87e9c68920b3f04338fd24a4e22a3d152f5e426185a1ea3350487ff4100609a70bcb834b4115a0bff049f8fa641baa09f50ba98ba9416a62a3d16e75a826100208090f519902412620d31070b988c417e20dd50f998a41419656409840082024efe217610fb08209c63b2500986ea9ffc2c013092305768348affe30e4527f89bfc617b217d0a7f8cdc9c3d4577f1b4788fd24c4a20c27059f820041c8a09450fea8fe6c77a20bcf3e988db6c77667ed10b5787de495e2094f06ec828147bf6098506c290a442ea61f330bf887fc416e21eb129c889804130166f19f9e87bec1bf61fab0b358a1a295e339e905f4837ec73622ba0a178cc39c584a3db92b88882bc725a2f090fe6593c610121ea306a6825347ac168f19fa497dc291e332cd05915c3c6185a1ecb1b17903c617160e351a2057dc6185a1ea304d08a8f416a61f53066985b4c2ea608d3056987b4c13e60bcb06958222c12960aab0f7987e2c1c6a5271059f8f1bc13aa5e71063185d0c149a0d2304ba9f9c63e3a1ee4af38c3914185a1fff05e78220c120a0923059185c741586165d069c881baa4e30dd517e7589c610020e45061687a8c3ffe1f870b3385adc12ee1f7704fb824042e5a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8cb0ba98234c3d66098b0495830441002080906168a1642fa255e51d4c85e4414820e41054487ad43d2a09ed1679537961c8a1ec52fb2557963e9608cb056585d4c11a61ed30f5987ecc1c667564b0f2c28b4844a72e5054c8241c160e23690635825ac1336173b2a6c838742e294ae593118cd92e5cb66791e0c8e10ac5cb3c531dc450b963f560c6b0f7d87c1c5f094ce584258312c2ea608d304658b5baf1cb1ef517e78a8f4bcca170d0f7a820b45f9e278f2b8857d961c8a1f9305a283314138a26311a33822ac19561eab0ba98234c1ba617b3053982ecceaca0811327896592eacb08090be88a1642f2248291d4c56596100208090468820442fc20a891d4c830841c515e65872285e4c3f260b4506628271468ce32e6bd32cdbe4d4c95a658f428318ad4cb094529d287a8442de0ddf060b835bc19be3e2904ef87c3c142e0945067c85f1c3f8e08df33d287b54607a0d1f0fdb82b7c12de1ed706ea8c99ca64a175eb3d2c347c2f8e096f0fdb82b7c446e1ed6b9d2c2aacfc4953a584a2926943d8e0dc705f387f9c153e169f06cf8297c2cbe0b0f051c9289415ad49a584a2835bc1bbe0a170fe38337c3f6e0adf04b78237c2f8e0c1704ef87c3c14725a24b552c39141bb23efab952c391417b22a4f2e0850a963eca0b110fca5729610120c2d0f518268c179a088d0f8682a2418c620f30b898378c2e0e1fab0f7d82bf43f7a28150549823b42d861facb392c28b43f364a81062d56c961012270b054482e44599153258f7d934043f56097b1e9b574963f360c5b0fd5859ac12f634f0b292d60443ed945259da48e92af24b0e4515d082a642d9e20a306bc82814546e1f2ebf12c98c478dd5e259fcd99bc2dc4b1f33065985d4c15a608ab0665898c445495a25a5e887b5ad44b1f21046a528961a3e0d6f0fdb825bc97a142258fcd8316c14b61fab0b35825ac12f60dfb05838ef4af04b2ea705165609619a63d531437520962e1a29710bf0820b46e164d48bfe2c318c6fce1facb7e2dcf143daa7bc4bbe2c7ffc7c521f8f06ee837faf78b1fd50fff916e46f1e43c8b9e2c30241c8a0945051687a8c13461fff26228203c16be0b7f043387e3c1bfe091f0b7f8395c2ffe0ddd051c94d142cf217250fe287de4126e3f49043782cbc868a0a0535a48f7ec43b61e8504679bd2418c6344905f18f16458a66c311de88e7a416fa1efb0fd5825ec180e17070f4388434678a39c506f187fa41aca0b510fb6824541a9216bd14da87c4446b15345aca292a64ba894345872287b14df915d45981e8fd24165e09371d678e01c745e3a5f059f565161c8a0b931e0085c1c110e1fab0b3587a6c3f36093b053582dec77a20b2f054c832644b4e0a0510518233c10de1e7905428fd2469de3c9f1a2453116128a1fff1f149e6e413fe1ea705cb87bdc2fde0c5f063f87dfc1b1e0cf92ac282e4c3e4a244b0b838221c3f56166b0fcd829ac16f63bd13ec287dd48ef20c36bec2c7ffc447a0abf061b87bd48ef1558584a287ffce50a17d90ba7830dc15ea0e450fff8963ca10a0e3f2742882e4d5094e85872287ffc8d0a0df5354251a161c8a1fff25429aa16b3f20abea542df604766172858fff902141c7e0c370fff992143eea69410f7a8c3f4157d64858722942143f260b45066287b147bfa2302a842ca4341baa2ed6a042c39143ffe08953adc94de43eea0df5055f830dc4b1e53f904308ef442f56086b0535879ac3f560c6b0b35825ac3f360a1b056d82f6c16b609db0f4c988143e32096938fc82ebc1c5e0b390502835e44ece3dfb1f3c832148652087938e085bc42e9e0b510fac588161c8a1fff04f493014d80b0d7907175301610021fff15098b64c7cf26f49140990ca43e660a0138e082f842ea6174f06e887f4c3d660c73045582fa43f220baf04b8883cce3f20d6939e454fe61c8a1fff3a7c87eac3f360a99064c825a4e3f20baf05f485d3cb3f35e990717835e4fbd171f9872287ffc48ae09790f99822cc735e3e790ba98234c86521eb306b987ecc3ee6082b38e082f84f98221f30b4c87e6418ca1f0d065e5d3e63ffe17ab0717830041c8a1fff0502835e47bf63e7913b38321486520c4138e0821042e9e17e906a88c3128ef30e450fff82a64193225a710519b9e2a6f31fff061b839143ffe0af512c7971e4ccf21fab0bd5825ec2e0e4cc90b9d87cec12d60b6b05838396cc19225a7373cc38bc175e2f2f145b85d3accf30c010fcd824ec48060a99064c85c54162a177b05e082a8470215c79872287ffc77a220b90bd5821ac14d60d6b195082afc3f560c6b0b3582dac1c0e0adb05ad8221c2ef61e993064838bc175e2f2f050288cec5b263e7913b38f7ec2e9e4329064282b6417c22e62badcc2754ce523a5322dcc7ffcae5179b9860082514145a0d533f9c829a42cd20db70bbb82bdc2fee166d059b828e419f21f19042d8316c14b60c6b0b35825ac2df60dfb058382ff49a020e4504d1829dc2f7a0e130b5187dd41bea08b70f3b8355c1af2258f246c5fce618020945051693764174a17a50fd282f1c3cde099f0fcf8257c17021781053685c3c14720cf939ec879842dae5fd90fba837d4193e258f389c973043e3d71398722988e43f5609cf0502835e47bf62d931f3c9bd24190a432938e082f84149e0dd105be85a4473896239860482bac11760c7b0f7d837f473d230bb04be87c1c18d609eb0f5d879ec807216890548990a2807308cd0fa688d22bfb309a3070a824ec1676173b33ecc7eac2cd6096b0b83837ec160e3682b9ecc9dec1a761f3b063582dac13360e5b19b453766128a0a2d04d195d641c7a093d069e82a9c132e086d04c782bf414720cf90f7d827ec1bf61fab0635859ac2f5616bb04cd832ec18b60b3b1de88ae84153260d9051f95364106e50d9226c5536618022c5b0b8a513663eea0df512c7832fc91b32a131f3c9d0a2a1b3316f072258366180221712e2c820541aca08410f9083352aeb3094505168268c98b20e03048185e9c18ae0c6d0b3185e3c1472) (ReplayFast.packedGroup 6 0x1f7704fb824042e020aad341687a841c8a0945069b833e414720957057a960b41baa278f34989ccb417b2632cb996c59dc1bea7148b196c5c34f85a3c6f1d3782b4c3e9608cb06458352c2ea608d30f5987ecc3ee65e2d040483044f4aa38930be8578b610120e450f729105418227a55181785f4417320a891c4282f242e8a0d750b9a82fc2f85b0e450fc9898c4115617530bd987d2c1b9a7a551385560b66cbe0c76b416c25141a6e0cf9051c8255c15ea4fcd063b9bf36186a4274a7e6c375472bd77cdbeda9c7343fae5b9905338335c146e37690bc39b734fb920dd705ab882e49c296dcdb2e682b5c13ae08f522e659736186a7398a2e6c37549b927e2113c7898c4bd1971cd857a87d44f89a66cd06e387f9c2cde089f0587882e4b1a966cd9bb482514b99a0ca70f4b827bc117e0df50fea87a3c14723e7cae66c3024128a50cd072482e9c1c4e0e4706fa833e414721fd513c99cf12a19b09452da68379c183e08ef2c3a8343c4b1e0df5051c91e343daa2cc6ada6c7f5418020c0904a29a934b3ea434522a687cc411621e89058b82d9c19f26118a2a6c2514dc9a0c8f06fa8cc1c2cf20a2537a48cbe458a64f493e4c5b936128a0cf9207491e341bea0dd5254c8997c2fbd6a4d84a28215c2d7e0b8f06fa828e481d17c4d84a2830b43d460d352e3a9ce341b5a1ffd050182e8c174e08570fea96e34171e0a3921a282514171e0cf923c68375484ea093ea3c6ce39c640a367eadc6c39143e8a0ac51d095ce36185a1ea32e4687ab43fba0a3d065387a5cdd1a1fd50722825143d1e0cf9051c82f6484ea0c3f06ea956043fa25e8da412820c2dd1b0e45066287b14138a2a131409822cc11a61f730fea87a3c128a0cf9051c8fe6c79255c8d8722825143faa4f0d06e387f9c161e0a39384687b14138a6810b846d42142e3e2c5304a282c3c19f23bd1241a53c361c8a258f3d86859e41af27198bd86c202418120e4504a2828b43d4609a304668f9e454263a6f27e08a04c1baa1f330459832cc2ea608d3056987acc18e61ecb045582eac3f660c4b07059a9d4b3ea7df505c48245c16ce2e231a97833e43df609fb0fd5831ac2d76167b04bd85c1c19760a7b040385a1c11ce58c906d89e5d4179a5ca50f868223493aa0a63063182a242d220b910fa682e142ece0bc505be830142daa70f504f28bf02fbeb0c010604967d493ea0ae10b7087b8413c24fa90613567d6128a0c392622527d6128a7a7504478f14c58a62e231a9787bec13f61fab063585aec1376167b04bd823ec2e0e1e87065d85eec14f61f7b040385a1c81ea1fc5051294504141e1f2306d89c3d4177a5b68b87ade5d4179a36672e52503d610020c0104048268c119a0a0f06d896324f2ea0bcd2e528223493aa0a63054485a443d220b9106e482604181e1f4d062082df44faa0840bcbac20243d4608cd136983934149a0a89063182d24b9920be304c1837842f1a1eb504328f962f4eb0945067c9c9d2d4eb1ed105689f752e4eb24fb1de897894b6d142759fcd9f1d677a23a5eae3ac5b1c1bce166f04f78307c4b1e58750fea9a1d2b0eb235d04a25a1d61a1e0e4504a2828e4768e6eb50fd58f9e42f563a6f06ea85dbc713e0bd9318c5eed64b1e0bcd0fa58332c2ea60ad305a987accc2617db58f5092b543daa5ed53b5a85b1c1bce166f04f782bd41a1e0945067c828e4c3ca0df52e1a823babd6b09390bdc5bad61c8a0d790b675dad618020c0904a29acd49c6a1f31045887f9c3d2e08570f448dd2419a216d1151e82d9c16a61f530669833e414721753046982b4cc23217b30fa5829cc1b660aab3eea82c5a9e6b16b105f85dcd610020c2104f8859d413020e41055a5acd61b8e0ca705d382bd4128a0cd10b688a8f41c8e0b530fa98334c19f20a390ba98234c15a62d830bd987d2c14e60db30555837d4fbaa0e26a71ac2514946a0dd5274a837d4191e17df067c99e52946b0945047a930d419f21e8f0587970d619a216d1301a530d6128a0dd5066885b44906a6035061f99e543d1d483584a285c7ccf2a0b0eb01ac30b43d462a3d05a987d4c19a61753046982b4c2f661f4b0539836cc15567dd50ffe8200c18067554beeac20241c8a1ea3131892754179a0e4d052682a2418c616b124a45275683aa0808b8eac5dc417e151d58fcd8f064765d41d584468f09476655ed5866b8375414ce1787356a8275c49f65b991d2f82d5ad5ab7d9904a252b5610020c2d35aa85a94134a0dc70ff3859bc1b3e0a5f056b82bd4c1aa089f2c6ac37d4d1ab09450fea8cd1cdb927d80b06ac25143faa0b0f067c828e4607a3a5f0b8f85c344c423f191b9c898c2d6ab0c2d0f519f1543ffa0803060182e9c10ae0a37057a9d55610120945151e82e3c16a61f530669833e414721753046982b4c1096094b06d98f0cc151234330b5f837d4da917a5584889a702b4ab080106e68adc412e20e2905f882084661d7c55872282f6498a96c55a9388a8f298ab689521ca96154f0aa08f5302a5e156832a0944ac2ac7dd4c0aa09ef066b94156b04a2a3cb02ac25148f2a2a3d2dcc8299c13ae178731ca82d5acf2b0a39132f51e56128a5825065387a5c3d1e0c3f067c98e561472365ea1cad8a54547a0b53066985d4c15a61f4b06d982aac3faa51950fba837d4117e2e66a8cac25149d2a419586f38343c19f20a39224a53a56128a5a950692833e4191e62e5044756a56128a2d83051c8323c950a088eb14ac2514fb925b99053382d5c1472449516c1830d413ad44958b6385dbc186a61e4b44ac30b43d4651150fee830f43e5a1fd72f8ac202413422a3d057a82d4c3ea60cd30b6985d4c11a60ad30f6987a2c3e96088b06c58252c1b661f8b192982a244b720e4d04b887b941b9a0d750b86838d2a22b7e15151e82bd45f9d7e15adcc99854fb924e1584a29f66419ae5814b30ac20042e1a08f513c79a054182228591d4c83904882a2631045585aac2ea61ed30f4585a2c70a5441584168a0144c4158158fea8b60ad02b4de526728ff243e96))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x40439bb485f42ff07082331c196e0c1c8a5d830600828b414d2166929c156e0e13461f9b062d99f6414b553838f8c82cdac7071fd50722821dcbb0716a9263e5b60e52c24c7ca6c1c33e4166d75838fff931f42d4e0d970b7b8217c18be45b92f415c60e128a08393f415860e128a17d912d35fa0e5ae20c98af41c7ffced060c36a741de9f414597683a18194a0c3daa5a830f6c949f2b5071fff15be970c4d2060d8ea941d70c4f9063e292e415f20e3db26202ae41c25143ffe309106c7833e441723ed1278187ffc12f60b7b0fd5859ac1c0e0887376482ebc61ce2456a781c39143ffe6a7d071787eac1af2170726608d1341bb20b0731ae85d3a860709450fff87a84e2061edf151e949c41b1e0e3f067c82f54d2070bdd1f688c3f2e207094506928a8f43ffe52710f6f9df141c7e0bd525425580e3ffe0abf061b87bd49ffa1ed9260196094547a620384a287ffc1b1e083937e2970c298071ed5293e9500e547a0cd10b6882d4c3ea60cd30ba98234c15a617b30fa5829cc1b660aab3eea53ff6128a1fff11be87ffcbdfa0d8f1f14970c4b3fa1ed5333c87eac12f675fd0fff8375499920e3ebafec5cec3e76096b05b582c1ce4f959fd8fff8e6bcb04a2a3d0717987f61c8a0db106bc87fc2bdfb1ea11f1487ffc1b1e0e45061687ffc3dbe3bd10bd5829ac1ad61fab0b3582dac1c0e08870bbd82a8c2d4660c906a182c0c175e0e2f17978915c2ee20db135a48ccbc7cf23a6f0f99822ccd3a24fc10ba98234c3d660c730bf9830ac3f660df305858312cd4ea697d06a283814120a1fb92d9289c2c7cea0a9d063e5a5f6100208090722830b47bf60ab90b4287a1415122b712e6487ad41a820bed05325e9f616ba0add0fb65a9f63f360e0739ae5c9f61cb6735ca93ec25143ffe0d8f041c9cf143dbd6c7da4a48318a98fb0c0104a2828b41aa6653d055282e942f4a1fa504e382f1c2fce081705db829bc3cde1e9f04cf85e7c3f3e1e5f04af825b4ad7a53bd39dec28e42e1d53bda1de87f54163d43bd84a285c3c13ba0cf90b6b996f4bfb20b1eb2dec7dd4786e0b1f06fa8327c735e0e45151e8c24450260ac522e6972043e3d4ebd85a99304419a556bd8f6a82514163e1edd0b87833e414725fd90fba837d42dae0e4506ea87c7c6a5e490113bd87a84b17a0bd939e2562f618120e4504a28268cc93a0bbd0f7d827ec616a1fab0635832441c360c07065d829ec1a923cb50bca8e9d419460b0d053187f0c139e1f8506bc9ad24deda7bb4b29ec2514145a09a3386e835b42fba0e3d049e834f4167a16e3045382a9c2d2e0997047b87bbc173e0bbf067f821b43cda1e6305b19f0f419f2098ebe1edb0f413ba098eb61ed97743eea0837060082334c7ba1ed506ea82bf42dbe0a3f0f7d827ec1bea1fab063585eac2d76167b065d829ec74ea081506b2833543eaa084104a887d32c7bb16df0722837d4197e59ed2c128a8f462de2812b2eec2514106e2da90b7e87bec13f60dfb0fd5831ac2cd617ab066d8301c100e0b3b068382a8c2d464add0b6f8ef44131d4add8b6f973743daa0dd5058a8b064147d5cddba6e828fc77120942ba6ec2bd4a4e2278f151e9aa943f860b4f1d7b8263ae1bb7a650f6e961742fea0d270b9387c5c192e0d77067785a7c2f7e1e7f04bf9f5742fad4b5d967382a22e6bb0a993c1283262c6bb096b052d8969afabb3add26ae87f54aab94d5d84a2828e42d1d555da84c87bd4d2ba2a3d2e1a96092d2bb258f3b2e85a3c77a24e5d1f3c8e9bc1baa31df041f53976f4ba0e44bb2ec39142d1e303d2d2e9e9761af2082ead2ecf9e4542628131d3787ccc11660dd50ba98234c107e1eb30639822ac3f66389f353a93762b0bb0a2d04d19a4742ffa0e0304818369c2f4e1f97062b837dc103e165f0b3f823fc18da591d0fea838dcb13a094506ea834fcdb3a0cf90bc75b6761c8a094506518381c120e0d07058387eac18d6166b04b585eac13360dfb052d85cecc93a0bd90bc79376414723bd1064c9e274547a0dfd1cf4827a41bea0b530fde87d3c3d7e17531b7a85ecc94a1649d84a2830e466c9789da98e82512b13b0945228e834fcba3a08a307038241c1a0e0b070fd5831ac2cd6096b0bd58266c1bf60a5b0b9d85e3c19f2531d851c8ef44153233652a6c574761bea1ebf2cf696094547a396f1409514764f1e2fcf2d845647615ea0e36b48ec2004101271ed0b40838c412620d310b9882c242e120d870f7382a5c2f2e0e0105809c87415ea0c66b90ec7a8c3faa69ed39f68319c1baa65ed0f99822cc13aa1753046987c2c1c9608ab05858312cf7da0a4d06668318cafda0d1706fa957b4d1a957ed8b5a82ad43d060a64bdf6c30b416ea39fb06ba52fb61baa0e16b9f6c319c1c8a7ded2cf6917b2fbdb0945068b837d4598e0a3906b3557b641720d66b2f6c39148bdb0bf106bc87d9ab3db6e250f515a7b6128a0cf906b35c7b61002080904a299db416c217610fb087c2411120987066387c9c134e0b87057a8291c19f20a390fea903a41bea44ed0f508ef44bf92320d0b9e8bd0a89db303d1bb4923b41baa5f6ca476c5f44106617530455898c49fe25f6d9d2f8209adedb1ea304268293445a6268ab3b6d01b4164e089704bb82bbc153e0bd704a282bd4fcda1ea10547833e41472596d0f6a8854c3e96796d9cd48a8f2b2db303d38b68e97c3fbd716d951e8375416a63f8110a95f9b6128a4a6d0f6a8abe4ccda0cf90547599b6128a5a6d3d36c28e4151d5a6d96299f1d4151d4a6d84a28854c19960ad306598915c135e08f90547825141472606d142985cfc1bea20b910a788b3446d26ec8b036cf9bc1c89406d840487a8c855a0af90b7c837e4158e09e70b5b831bc7b2608d704a28243c19f20a392ed69bf3416dd5dad87228375417b21fd52074837d43ede170d3f568a4341c8a0e3316c987b4c3d8a2968bf56c7a84547a303d05a985d4c2ee61f4b06e6821345362097b0608821643f56173d15b250ab610020c2d3be687a042f52086906238259c3d6e) (ReplayFast.packedGroup 6 0x1fd51d1e9d6028767094536599aa8c8fc64c7d232183774dd660c351e2c97d4c77a26d930fbc824dc10de3c6f18739d22448ad6eb3859f8bf3cd2623a050fa585d4c3d6643133cd1824da95671707044387eac2cd61f9b053582decc3056cb38400830b4104673330bd487ea418d21f77048085c042e5a0aad0fdb8e344c5260c352fa98ef441c8a09570bbc8f1bc15a6080b36b19b884196d7333861687a8c87a61fdd061e824b43e5a0adf3b8983774187e0c351e2c9fd4c1c8a1fd70bbc8300418120945051687f5cefa608bf1dc487994122a24fb3d19cdbecdb26412104f283794164a17250fe2821045c461efb04fd87eac18d60c1b0f8d825ec2ed60cbb0fbd8a4c43eda21bf0b5e87c44123a0d4904da886d2efa763130fff92f4c16a6175305e5834ace2414bd38fff8a8f45b9e3de3389050f4ebcc609452da99034caea616790b9287de4d92648d32fe4830d478b274d30fab9db4c1a6a7ed384668b88cdda70dfb150a8988aeda7080106008375c3cca09151e3782b0c15ca0ad3066985e2c1a960e350bba833c41bca3382ba69d434cbca554d3951e8f6e489a757110fe6820b41c9a2f08a469c275cf21250d394378e6bce4a540d38f509bd4afea73bd12fa9c83e4bf916f53bba98dda4e06177539d488ef42aea70e452e2996d4cb4c65352ada9c377447365c931fbc82deaa6a70e45252987b5cb9263c010b838221c3f56166b0fcd829ac16f60a99064c9860c41460dcf1bb48393ca7260aaeaf29cbb5c78de30e705698334c547a57111c9687f345e12082ca529c30d4bb257253951e889e47cf226af1304820b2b8a70e450baf8275c1bba177928298f004f212286f1cd78a8f4c3fa0bcea829c39142e0e08870fd5859ac3f360a6b05bd82a6419326183105182f3c6ed2094f0b5794e4e140a2c9737a450e4e1c8a0b7905e75764e78b26d93927d8e97c78021707044387eac2cd61e9b0fcd9e60293270e45061687a8c175a1ffd0401834b4115a5aa304118214c7ee2175305a983914146e1779151e8b73c5d496293863b8d914d26255e2ae49c277cd9271fb70f6b96894a9274893151e5924e128a0be91fa25e24ec0860b22ac49c348c86860b22a449c2d4c19a61753056987d2c1b663ed2af89d7584b46260c2a789dc4c4668d7713872285aa419ea1fd707228375417b25312a589cef4441f25d88a989d7c548e8163138b41830ba86270e45228985de41af23acf0fff838bc116e4c7ca289d644cd2257913a63e8247ab2270cf526095a44e100208090fff9684c15021681058485c243cce0d970bcb9184ccc274c7d052b5184e10467a1386ea9798ab4270e450fff9f04c16ee087f3d5182de43f9d7c1386ea9104c98256c138fff9268a98271fff061b8355c98fa0936a209c20041c8a0c2d041182de49fc60c690fc385adc13ee3645349892f8a9fc70acf0f67824bcbcc567e3a63e8357a8fc71fff05d485bdc98fa1ff6a5f1c2004185a1e810bd487ea43f0e09010b8085cb4155a55e39d029c08ce74a1f4b046582b4c2ea608d3059985ccc17e6080b0b8585e2c1a9617cb05458262cd9c65ce30f9b839143d461683049187ce42e867342be71c91343d455ce3b27183912d9c70e45071a9f58c89c664e385bc87cda89c70e450f5187cdcd6c67f6304828381418c6174338515fd8e10121ea30b9c87ce43f62088305048318c15e20a4d15825ad8e1c8a1ea305618248c1b7208832d325f58e1c8a17793ab15b58e2ee20ac30bdc5d58e3d461fff0b2e8599416460d230ba18318c191a17e3064a966c43e297e6385bc85d1abcc74fa33b315b98e1c8a0b790b675d98e1c8a4a43198293fc4d4c65a6385bc8ffe2d4c740631d029c08ce74a1f4b046582b4c2ea608d30bc58352c2f961eb305458262ce0c6170d2e519588ae0c70e35072a87c54e64540638400820242ec21f61202153e8e100208090722824c41a62173105809ba8c3d460c6705f887ccc19662d4f0ba982b4c3e160e4b04558332cc4867becbcd1db154806159a38f818248ad3470a0519af5268e136e0bef263e8387ac3470c010fff87e0496861ea6b751c2de43ecd4ea393a783912ed4728fb38c187e6c48325d24bd51d31f41afd5aa3a63e82ffad5474c7d057f52a8e2eee0c7f2951d31f416fd62a384a2931f414721f8eae51c3754f1c96ca3860085eac11f60841050c83172894728450f515e28e12320898ac51c5dec490168a386919acc4164570a38400830b43d461fff06918248c9646165d0f8e8ef9c12ea1f151bb089c2c2fc63784a591d802418597323861687a8cf2460923059185d0c11860c630fd6832343e7a16ed064a5e48e10120c2d0f5187ffcd6620d23057685974e1e21f1d0bf1825d464a62380ab11c30b43d467023241189fe46c8a3c6f1d029430c15a61f4b06a585d4c3d667823359882bb43e0676c30fd65e08e12461743046193f0a904747c307225c08e11561eab0ba98374c3e960bb313908e8129f870e450f518318cdb8647c38654823144e421eb306d985d4c15a61f4b0695826ac13967ac2b6e1c2004185a27f91b228f1bc740a50c30fd682b4c11960ced0b7682ccc149608d30f5a8262c1b565210bb61c318c163a1f1d05269730af587170d25619808413994ac3861687a8c12460b230b8e85d0cff895cc3840482f3412ea1f4b046587cd42ea608d31f3a87ecc7b1a4b5cb861c2fa43f5d50c38b869e042c1876dc11f868920412f6177b0fd582dac1bd60d6b3e6451d0e1c8a0a0f05bc87e3ad6874c7d0b7f52d0e98fa0866b9a1c241418c55343bac19580ac6874c7d0bff50d0e1506088338a15750e1c8a0c2d0f5187b2c115640f10fd68318c193a0d8505268f9d2e2870c2d0f518230c60994143840482f8c3e1a214505e685cf41c9a253305445190e3ffe42430f6f5690e3ffe50430b535290e3d460d2b148285caac487260504165090e98fa0bdebe21c2bcc2fe65eb4b621c200410120e450bb087d84a0860853052385f1ca012427504135410e98fa1fa6b021d98c41a45)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe16a06dc2f9c153e748aafadc200410121f01064082d842ec21f6104448261c108e0cc704e38349c121241eb044a8291c168e0e4504a29d16c3ef21f4720ad9bfc2b2b71f3304f9834ac17e208b90f5c8248a82b71ea30419830cc14660e330ba98234c15a61ed3045585d2c2e560acb0fe6820b4f8b61fe329685f16e3d460c630f4687c4c6afd745b840082024fb36592b0bb087d842f8e0ddd061a82d1cd8863c01072285c1c110e4ab30fd5859ac128e1f9b053582dec1bb20a99064c85f44414669a30fa35f66e12de0ddd25295b66e3d427a1aa6cdc221c9566166b05bd88e6a8b370801040487ffc1c620931069882cc42e620b090b8487b9c3e2e0a970b4b8365c3f2e0e09204d87a841c8a094506338305c2ef20bf106ee830d4bea61f331e2c85d4c1c966d93371085c9419ce7ed30f328245415ca2f60a04dc3914128a0c670bbc837c43e6608b3065985acc2ea608d305698374c11560df30ba58332c3e56082d3c4982974182e0c353fa98f164db2617253f6987d9c1a6a0a05045c8220c3d197e1b8fcd890649a016e1b8fd5859ac2e0e0dfb1e0085f5461757a1b84a287a8c3ffe541b0bfe85e8c3f4609a705d38215c19fe1eff051c964aaa8371fff3375829742e3261eb3b7587ffcefd609ff0f5382e5c3efe5c311de88c0049c6177eb86ee87f1c1002080907229a7ac2ec21f61044487c9c17a208330519838cc2ea60ad30f69822ac2e560acb05c385de4f12569eb850b8377c11be792b2c95587ae13ea3598a0f5c20041012088104449b9aa9dd71fff3b75c2fbc1bba096eb375c25143ffe57ab20359fdacf9d609e705f78207c1472576abe75d93ac12ce1fe7044b87a5cc4560916b275c33d461a248eb33b5823fca1d548eb84a2828e488d550eb86fb859fcbcc60d3ebfb5c2be43d6e166f0577827bca455576b867a99dae3ffe496b046385adc18de0cef0b7787bbc17de0b6f046b825bc86263bd10535859ac110e3c013fc485c3450a6082ca4b5c2004101230d127358220411121f273735d798c104d4e6bb8358ef442f560a6b06b587eac2cd60b6b0f7d8221c2ef6446b3a3585f7411ee0bbf2f31828fae8d7592b0bfa8a8045bc1446b8fff85bdc10fe177f2f31838fae0d708df0b6f9d22cb861406b862382b1c1b8e0b270653988ac184d57aba3d5833d4935547ab86048251413461fff057c85fe43ff20cc70b638379c3d6e166f0577827bc1bde17ef050f85e243ec60a392d15526ae128a1fff335582d84130e0d27045385a9c1b4e0a393fa985f1acd571fff265585bdc17de085f043f85dfc3ffe4131061b8f6e4584a50d32269532ae128a0a393e95942acde5617f505938225c2cfe7f53046f542ae158e09e706778207cfea6096eb795cc3448e560c4707229e82c2f0d472bb5958259c1bee592ab595c3914c656592b3d058299ac6570e453d05838dafa570aa704cb914ac2f561fab0f7d85f545709452b9de885b7af2570ddd0b6f564ae18120e4504d19d22c2ff21ff90f5b859bc13de0c1f0bc487d8cf22608230429948acb4570e45211587a84f4160cd6a915c5dbcc4570cf52f31508ae19ea08230bea95b2c2f56086b06b587eac18d60b6b0f4d87e6c12761fbb0f7d8286c17b60a070bbd88e6c1ade4dcb04a2828b4db96096506b287db4fa161725054c832643dd20b9d05de87bf2db9708cd115a5372e128a0a2d069a87994122a0cd7057283794e74a16f1056985e2c1c6a6e730f9787de414f2179d05e155b2e128a0a2d06b783774da9616790b9287de419ae16cf0f979c32c3f56097b2869823bc3cca58cb059d859acc50158cbbfc587ac461ce71d4b865c30043d361f9b049d87bec17fa33650b5e96d2c10821ee9044c82a84f9155b4b862083594db16091505729ce94dce60ad30bc5838d2da970c010722828b419ae17793cc58360418820d652625825ec1af61fab063587e6c12760a1b05ed8281c19320915042e82b942d9e6d8b0b7882f0ce74a0a79056987cbc2f160e3537395312e2d9e0e4536c59fe2c3e760b6b072d9a12e15320c9930c18828c189e4a8b0f975fe2e10020c2d05168245415ca73a505698334c2f160d4b04e5826041c6a0b710bba8230c3f5a08ed12c45b62e1002286f1cd7836c4c3fa282f04c05e62e180208410b679fa2c1cb60b6b0f9d83794f9157e8b86008391419320aa10bf482064189e1f2f214587eac12f64a8b850282764f24a2a3d119d50a2e12767c8b848a87994a1a608eea645c33b41425748b86048391413466b730506838341a1a0d770b4f85efc3cfe0d890fc494a8c10460853067a8fe641c8a09450beb85de419be5b73061a9d82c2e4a549339525f42e18020a2d0bd5835ac641a1fab05b582ef42d7a1e9b0fcd824ec3df6177b0fb6837f4173a0d9d044c8b16c1229760b87228337cd4161ea13d05c2f64f8615a0b85de85e52d4170c0104a29b7cc87e647f304209002c3f2a09c1058882a643f36085b339287eac18d60c250f7585aec12f616eb2d795002e11760cbb0fd5831ac2d76097b042d834ec796147f38600836041bca0915069d903cc18d616bd1cdd50fce3cca50d30f9f577ce1c860874b6f9c28b4119a17ab06b587eac16d61f9b049d822ec3f76177b054c83264ade61f6d042e82454162a1e6505fa55bce145a16bd070e85e52f5e7167d0faa56bce18020a2d0bca87e54177a16bd0bbe82a443eda0ad506c082704495e1750b279c30043d3608bb0bca87e54177a16bd04e087ba2c1e727ff0722503ce18020a2d049d87cec3f560b6b0bd5825ec1cb66525042056dcebcc6083eb5b9c20041c8a0c2d343985a943d4a09a506d28367c14be0b2d065699f8c10460853068f83774613209451868999cc3ef20ad704579b9cee74a177105698352c5ec16673872287ffc15ae1779252985c7c6c8a3a050fa58232c19961753046982b4c131617cb0b2e82c8cd8c245b10f515a1cea0e60cf5263e8fd22a0e70e4524c990ecc17261f93042982d14198a1ec504e29aa8c8fc64c7d23218c9a41bba) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7fe79e2c97d4cab320945072a9c0ec6df636db2e7383094124a172505298254c780217070f838221c190e1fab0635859ac12d60bbb0f7d82b6c1b76175b377382ef4566a1efd2013823b450296ee7851687a646ed24da721838303c16fa3f591fdd88bdc537233730707828543f3a70a6ae73cb88c3df609fb0fd5831ac12b60cdb065d8dda4181209450516836649b4e43070f4c8303c16fa22f707078b63c2f0a2151046c8e7141c320b510fb6835242d7a0d8d11395f59e128a6a4706ee8f164bea6586734b397c9cf2cf6d930b929fb4ad2cf0a2d058b87994e0760915053382b9413ca1f6d04769e19c547a16d105a987d4c19a616d32f2385d4c11a60ad30f699601c2f66094b06d982aac3f1608c3071a9ac9af0cf402704735619e3d427f532acc9c0ecfa6236db3bd38be143e0e0c6b067d91e9aef4f1efb0fd5823ec8f4f08e705169009c776608ed25919fb443eda0d430573827942cfa2edaa6d3c202416a60cd304e985d4c15a60dd30f9985ecc3ce617730fa5826ac1b660aab06e587fc4725a2525274359a9e18020c09057085b8413c20e47071387f1c3cca0ddd245385af4137a4ca785169c0ec502a1f6d04f283354b14f16bb217287aea914f345b042a5c29e1c320c5d108690b9419f57f27a63e826fabe4f1e653c9383774ee4f3c592fa999c9e122a75271dc45ec9e3f36241928ea5ac9e10120e450f5185dd47866097504f882a24199a0a4d363e5d49e18020c0904a29e8cc14597927b493931f43f1d692785ab9049c14ba5e47151e9f4c2824f0c2d051687a8c78b20915381d82b9413ca1f6d04768283c804e2a3d05a987d4c19a616d32f2385d4c11a60ad30f699601c1a56094b055587e2c2e3a0e350491825d411063040a013c2024185a1ea33e988db6cd69258070b8e8248c110670f1063185d4c149a1f3305a587d2ce9f60bccaee3d4b1c65f23af906ee893ecf38e0dd50bef5e71ed38e6b0916245a71e128a172504a98f0042e0e08870fd5859ac3f36093b0f7d82dec15323d7114988d91c122a29eb05b28a052a58f6b733b5d58b1e10120e4504a287a8c3df209f904638279c2d6e09b7053787bbc103e6c13041198d1c16de431306ea825bc121e4eeb046b9b9242e4a3c01255996d1e109e0dd910a4880e4f2da0c0ab1a3d3a8c121e096f06ee97d4cdc4208d70b9782b0c47c663890ff98bf4c54794947a63e8395ae28f0a2d05b698d0ac28f0c712ef95051e5f420a2cbf23ceeccfda15e4785a98334c13a6175305698374c1a560aab06e59a28ad48f6d9b335d5291e8a4a0a2cb923c2514166e1f79055b5091e128a178f0fbc87ebad88f0dd504ea8303c8e860c2d398382d4c3ea60cd30b698274c2ea608d3056987b4c1ba617b30f3985dcc1816084b05a587d2c17960d2b04d58252c1b660aab0fc58372cd10e0e3505ab93a1c199a5ddb040483914185a257b067687bb496463cd31c9982a24160a0985193453a1e10120c2d0f5182f34149a0e4d06318f52415121fe10b64832c415624c8712bd82bb499154c87861687a8c3f5a17690461831642fc60922b443c30b43d467ce33b8382f34f4f60a4d0fd68318c118659a2bb83c2024199a088d0f8694eec15120b912a7d52c1e89461facb983c2d5c547a7de92183c30b43d4636db3e98902a4eff67bb505268393418c63d4928039601c11861f1d049185f8c11065a070ba9820cc2ee60c0b155d94f8417c23b72ad03c200410121eb305c58392c15124031071a85dd43fc208b305b88234c13021fb3065885b22b00f0c2d0fff87eb44972165ca803c30b415da0ced25918284c3cea263306d55dfee185a1ea32b7d838b43dda4b230ba18318c10020809072285a3483f617530f59823cc3e160b8b061582a241c6a6e2920108261417221759071087b9283f708010f9985dcc2fe22b8905b88b3baadf70e45061687a8cc5f61fe3058285a34124635731b2658bee101271432ea185d4c3e660b4b3a7dc88cc3fe154fb8722830b43d460e2d259182b0c2e860c6315b8832ac130a08d30539825cc19e60a2b33e49b8a45e9d477bbadd82b4c14960d4b0be585cacdaf60b2306918320c3e067142b6bdc30b43ffe487b3d3d8597411861f1d058e8248c3e066e7b0526839344e163d490ff0998a2dcf70e4505e687d2c2ea629bb06c28f9d2f4f70e45061687a8c96460c830b76833b42e860cb5053a82f343e9608cb0ba98234c11560dab063182c141425487b8400839143d460ccd0f8694eec9646174306318adc411560cab04c282e442ea608d30419829ccac5153bb861687ffc2cba71430f8e8248c166a0974baddc200410120a3306d9821cc2ce60ccb055591f24199a088d0544883cc17225628b75dc343cc54676bb841185e3cf97566bbb95d82a9c1c8a0e470fe39f98cb17572bb87229f2ec106e17793a695f2ee1c8a78bb05bc8239c128a44bb325dc28e48e8544bbba4591d0af17770bb2f9d562ee128a0a3906ee944eae177094505b3828e4a2760ddd050b57cee128a473b0f6c828e4ae770b572a499f0c28e77513b3a458297416ae73a53a449f4c2a6770c01051697d6ca2760ba90534859a41b6e17b705bb85ddce2760b370bea9f86c1131713baf31829daa2770c010516988ec154a0ba50bd282edc3cde1e9f04cf968ecbcc61f1ead1dc5f54163e0915049d9b86c1675623ba21d8361c188e0dc705939224cc87650d30bc3590eea9a61786a21dddf6c1c6209670ff38225c9fb5703b84bd82dec3f56166b0f7d8221c78022e22a7eddd34c14cd77dbbded87b9c15de47dbac958343af7b773db0bfa87c5ce916168eb9edd076cc7b553dba06d82c3ac7b70a0f206d87f3cb1b55ddb8fd68230c1a461f1d04ba5576e10020c2d2f319a4c46c8a0c6925f15276e3d4609230f5a85d0c408141dbbd6d82a3c161e0d3706b382d5ca1a673a53a4490bc2f5b740db2c6d85c5c12ee21530fa58332c15961753056987b4c16a60cb3071982f5c89b70e45151e8b9bab1b7080135b982a04c1b6089522cd5836ebcc6) (ReplayFast.packedGroup 6 0x36db205782f64f65d40af85de8fd64b64209cf059c8346477660c793f68832baf65f1e9926d390c1c149e0b7d1d7b88bdc195d432fb69789dec68324d2eb697c37742e1d4d2fa48089deaea5f0e453317859e416f2474330798300418125e2f057085b8413c259cf0fe3578be11ce0dcf2717de53c1bba3bd12ec9598be886e0d35212787a84929e0e4504a29773c3f8e0a170f879b66c879e1ed72d128309414a63c010b8387c1c190e1fab0635825ac3df60adb0bad9af3c2cfa2ce505de87a6417b27de9072787fa411b16bcf87228cdcc7eb20e4f31e7c3764fbd143cf852e9823c3dad5dcf860083024f29e6ecf057085b8413c20e472ce7c28b41bba703b2c5397b3c3eda16bd04b29229abd9f167d32c05bb3e185a42cf2acc9823c5fea52cf0b8e8308cb00e1eed38678239aa59f09230b418239a859f3bd122a782d5c5fea3e7922678248c2d060a0ea267c30b42e3a0c233467d601c2dda674eb867d87f41b622d7f0f99822cc2ea608d30579837cc1a720cb8b3a7c5d0c3d462a1320548a04c18c608b30f868234c179a0c4b053a832d2da9f08090f51883cc1926702905445153ec11e5598bca7c35acbea60b6b2c515253e181209a30506838341a1a1727064b8362419be168f05168ef44deae086b06b58259418d60b6b0f5d85deca86d424fbdc78337ccd7609450fe391e3c14ba7b27050b87c3ce07624fb0f6b95e3c1b9e1683049182b0c155e1f79054c8828c1931578f86959e5b46db5478fbe4787b5af71f1ea32b87829741bba2481046e8257412f60b7b0fd5859ac3df608870b479ca3c1a560b2b0b9585d4c11a60ad30f59822ac1b560ccb25478318c2e260a4d0ba1881cc179a1fbd05be82234d2914a8f8f819050ae51f0d2305918230c19066e0ebe47c30b4c11e2a3d04e882d4c19a609d312bd85d4c15a60dd3069582aac1b964b06b047cbfd4401a0d23059188fd43e061683149d55c3e18020c0905169043c15c216e104f08252478b2703b26648391cca1e09e5040a87db42d7a48a6b287c28b4122a09650fb69329c2cfa09bd066a8fc2459c9410fba0785a3c78b24a0eb707c30b4b00e1fad0f658272c2ea60ad3069582aacf9c54a0f84669c0ec99924c0f1e0085c1c3f561fbb05fa5303ea5ee2e22ba07c3024128a7bf705248f164e076400f0b928233499923a1517115003e119a77f70fd587eec17ea4cc8bbfbc5c1c78023713297b93322f7ef0c0904d198fdc1a1a3c593cb382512c7ef0c0905168268cfdee17ab0435835acbea664370fd5831ac16d60a0d070687e6c11761ebb0bbd930dafdef0c0904d1903dc141a3c593d939c0ec128a62f73b5185c9466ca4ae5297bdc3dc1bf562f784a2828b490ee17251e008326415321707125187eac3eda1e9b042e99edc122970f78b35821ec119a0bf4a07bc3914128a45b7059285c943f8a0a250fbc99c94b0ee097b06bd82dec3f560c6b0b3587fac16361e9b049d87eec3df6089b0bcd8246c110e336505fe837f42d7a66770beb820bc1b5e39e905ec828141a9e2c9710ed599de18020c0904d18eebcaa820a7d0f49991dc1aca0b95042087ba414e25b41044c8272477756477b279824546b6a78a2ac3bd8edc78b24877a83b87eac9f6d50778f4d87bec66ca310d33db970dc79994fb7846685c1cdda632b0b3dbc3004145a096506b287db410821ee9050c82262c76f0c0905168268c1c1a4a470f7d87eac2d766c372f6b516de181209a32a5b8e27cdd6e3d713b5187e6c1c1a1fab20059bcdadd6f0c0106048268c12f60d7b05bd87eac18d6166b0fcd87aec110e0c99054c8f0043ed20e0d042083794d44954b7a09b9e2dcb16e097abc5bdbcdcb16f1fab0f4d87e6c12760c99054c8928c3dd20d6532795bcde18020c0905168268c2d76533704b2835943eda08412a9b96042a66f0c0905168268c2f2a1f950b5e87db48a6e5537bd9383834c5ad45378600828b419320a9920a3821743f3a09c13651504de145a08bb065d82aec3f560c6b0b35825ec10b60d3b04fd8366c19320a99125187ba43eda0d652e1bd0f5c12296c3784b2950da986f0a992b79950dec5ae1f6cb21bdcf5c1289443786048251413467357050683834121a0d0d0b938325c1b1209630f9f8337c3cca168f06ee9bd5ce3ae53d736f99cf5e2e4a7d0aa9ebd575c3f565ed6a1ebc2514145a085d06ce8ae842e4a0dfcaaebc7fac11760bbb0ffd85e54854a16bd30a35c75eb1ae5ed70fd5822ecb41642d6af6bc2514145a16bb04bd98b5c3eda16bd0bca832ec80160c6b0b92827ec948d62d784f29ebca85af0c010575822ec17761ffb0bca87e542d7a0a910f60977cab1af09450bd5835acdbe61fab05b585c943df6177b25235bd5e77a21e610b3085eac3f560aeb045d85e543f2a0bbd05485cd5ecd4e64170f879a91c142e09d5072282514c62e0bd9334b9ec9ce07624fb1b7d95a5cb8ae41570b929689282af0e45064c82a64c30620a306e78393c155e0a0505428ad6c178a0c0b0ba982b0c12464b2304419750ab8af0e45061687a8c2da20cd12ecb832641532618304f48828c12d20dcf072782abc140a0a851d5d82f1418160a0b0ba98234c11e60c2b0fb985d6418b20ac33714833b41b465d42aecbc3914128a17250fbc8b88c3dae0dcf055787bec547a0a050fd58334c64d2095b056982a143d320db331148393aad2f1ea1394b59a5e14ba239b05bd859ac110e3c01260b5ca5e180209453d93893ecb44a1ed7061285c9414a609531e0085c1c3f561e9b0f7d9ac5c2d7a3373378b82b04ce2e24af07275bc5e18020841059087ba43e316717860082b043e320c1937485ac5e3dfa281504769009c1b9d6317860082514177a36ef06488224440365e17127d9985c10821ea10490968945b3609532d908b39411d23272af0bc297419ba0d5d16ba87df4982d6617860083024128a7b27381d893ec6df63d710420835242e4a095116cd8b88a982f1ed72d129791c54796417beb38323c16ce1e652f8997c9c3d427fe7052e9f4c416ad)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16a93d51642061c8a0c2d05bc85a0c12460cb5059185bb480bd9f018fef90c4c11be2af92c5d82a3bee030e45217f859e4158a16c54d80839143ffe6c05061b6ec06a8065054ed80c2de41c5d9b018516a2c0416da275b31a162c06128a09a372808278c1a4e17270f8b8325c2eee099f0bdf87efc3cfe52a321898208c107e168f051c964ac3daa7ceef280c3914128a0c2d0f5198ffc97fef6010b5687ab4135a17dd0fee830f43e4e0ca7054b87a5c13de179f0f9682bfcee260b79061f87a3c1472592b0f6a978bbec0343134b008295d6401960184a2ac8041c620d870f7385f9c2d2e1797070b8359ce6fe0a390f6a938bc182db201c9009b98cf2259201f6009868cac7e16ff05af8395d78031f8f271f87b54c47dec01872282514185a177905bcb20041b5a09a705d38215c3cbe0cff05c7828e4d0e61ed506ea978bc127dc80185c3828bc128a67ff0f6a9fffc14720b0f2aed90a7c111d7fffbbff82a941b8e1fe729ed5dffeabb617d504eb59ffe128a64bb35ff90c4c87256bff844a9f3ba97ff0e45040785de41aad63ff860082514145a082306a991f8cac7e4c7d0534859a43cd21e6706db85edc19ee0af705fb821dc3dba4eff061a9dbfa9dff4313053b5dbfe128a6aff06ea829dc7ade513f059b5abfeb04a62ff06ab8a8f4e60162ff9eb78251285ff0e450b54820043ffe437f054085a041c620d870f3387b9c2fce1f17054b85a5c1b2e17970fcb9984c10466b7f0f6a92fb4128a0d67051c93d7c182d6b7fb06d82254e6ff094506b3828e48b35437f84a2830b43d461fff338f951fc1b5a0bad0ffe8200c134e0ba7042b82fdc183e1e5f0f3f833fc3dfe5aa31752834ac2ea60b53253f9a9fcb4ff0a3905c75a9fee9160b8ea53fc7b54171e0945051c971fc547a0a36ae3fcf0fc1baa093f27178277aa8ff09450fff96efc17521f8706238259c3d6e0bb706bb823dc2dee5fbfa3f18208c1a6e0a393a4587b541baa54ef063b56efe3ffe65df30d1958fc8a7e0b970f7b85fbc10be0c5f063f85dfc3efe0dff20df87b54b04a0c37151e87ffc62f243c92e18506feea7e6abf0f6c825143ffe0d8f041c970c4df8a0c372a01974fad57f1fff0f6f825143ffe3e2906c7833e4186e5d3f279f8912ca8063e791509902a450261f33045985d4c11a61eb3063987eccd4ea0d99394253cfe2e0e08870fd5859ac3d361f9b049d829ac16f63bd138c182a64cf6e2931048a574feb04a24df1cd79136aea7f1fff071f9728c186d453fb09f836dc2f6e1777067b9f8fcdfbd513fa68087c62c27f79132951978fafc7f17d5331f578fe8c861fd5331f538fec546592b0fc7558fe108e5a42b31fddf7c987e6b432d21931f4928e0b5f0fc7988fe128a0a393a458d1249c5e4642a61fc3004128a0a2d0534859a4108e17b7067b82bdc101e6fdf059b828e413ba7e1b0f8c5bf7e14ee5ca306ab5df7e128a0d250b9296f7c9b06080eadefdad0cb4864c7d24a382d7cbbbe34493a4587e3abbbf4ddf3be29190a9bbf46430fc79fd4cfda565df84a2830b43d461fff04119f37c3d5a17dd0fee830f43e4e0ca70f4b833dc13de179f0bdf85dfc3e5a7713061f87a3c147268730f6a93d7c15bd7cdf8fff9c97cfabe1ed53daf82d84130e084706638271c1a4e08a70b538291c128a0a3906ea8209c2f8e4f5fa7179e53c1bba17251de89fb4af6bf6b5f06ea9147ad6bf09450fff85edc2cde0b9f342f8217afabf1fff34af87b1c2f6e0b9f042f8c3441a3e58bb05875657e3ffe495eb4afd797ca1a5495f8b638379c1b6e1e6f06f791f6c2fdd5e5f84a287ffc108e09c7045385a9c148e0a3936cd94cec1bba17c6b92fc2e1c10020c2d0fff9417c2d4a0da50bdb859bc173e085f36f087b54128a685f86ea85c7c53427ceea82fc7ffccf3e0c36a02fc30b43e960ccb0ba982b4c3d96172b247859e7ecd3e751f06ab98e7c131e088f0bea8343cd2dd639f841b83024933e559f28cf83924cc5e0c26aacfc7b542faa083f0bb78309c122e6b72a4cfc79bcbd3e1f1ea8cfdba7c18120c49048b97a7e2faa7ceeb74fd64ac3daa0cd733178275acd3f09450f6c828e43fb20b370b878391c131e5c9f3e4f50a7e186a1f0ebe4fdb11cdd755c9f8f508303cbd3209d523bd82d4c3ea60cd304e985d4c11a60ad306e98212c3e960bcb06958252c1b660aab06e59a21ace3f0a2d0fff82db42ffa0da706fb8597c11fe09ff31a18208c1c6e551f069f9d47e1baa55daaa8fc2254a1a6451fbe4795e3ca8060c2d1f3c8a84c815228130f9985d4c3d660c7305d59187c1246171d34675187e185a1ea3064187c0c18465807063182c74da9e0a4d05495707e3d42178f2a0d8377c1bba3bd10bd5821ac14d61fab0635859ac13aa1f5b0f7d82b6c17b60b5b3af78bfd4c11e2a1320548a04c116608d30625834bc185a0db10b418248c93b6171d0b7688fd2ebdf7d312bc7967bc848e7e470697567be128a46ef05de8cd947eb20c2504928266414b2375b068c834bc18f27ed10fd751bbe1c8a1e9905ec9369c860e1f4f05be9924c45ee1faebe77dddbc188e096705db835dca9df1fb73ca793dbc71a209451e2c9c0ec99920d3736c985c94fda61e6537b7dd49c12294f6f9de8834daeedf696f05528371c3fce169f18688347cf29e094505878377478b26d93381d85c9499927ed30f329d49c1a3e60611e2c82452d2df0c0105169d4bc174a17a50fd282f1c102e099f04b6839141caa0b1f0b6b85de4865e1ea136d785c3c1c8a0ddd348092ebc193e36db283782f649b4e430705278e7a43df61fab04ad8336cf65d506f860482ef466ca30b50f7d832443f560e1b0b5d85c1c1a92232f04be85d343ea94baf8722834d4a1a67daf31e78293afb5f08cd1d0a8e7a2db5f0e4504a2830942e4a0a5304a98f0042e0e1f0704438321c3f560c6b0b35825ac11760c7b0f7d82b6c17b60a070f6d85d6c2e1e0ddd2c57834d4a1a62ff51d3a82ef42efa1e9905ec9f7a4149e3af706578b5fc139d58af872282f0cfa62) (ReplayFast.packedGroup 6 0x8fe1ebf08355d79c21ed6ebf0c28b43ffe0aa50bb68271c2fce0bb7053787a7c2f3e1f9f062f8797c12be296104a29cef41c8a8ac104118214c2dae09f552e09267bbbc30e4553708231c2dce16b7063785bbd2bc216a952f0657861c8a274f45606978715820cf507228251515820853046b8243c14720ddd48f082dbd7dc20dd52da3647861c8ade4145608214c186a7f5331636fb861c8a09456f20a2b04104608533fc482dbc2e4a3c0106ea9b66c9b35a6e184a2830b5d5c209ad0f9382a5c46deb160f570c2515a5c209270b8b825dcf4dab260e970c2514185abce105d68269c2f2e5a7f59306f38610020e454db0a338591c2168159b06338610020e4504a2a2b0410460c8105c38c76415520a47051c8377551c20c3564b06a3874b820826e470c25151582b2610f6c828e43fb2294514b082c3d15820cf50722a2b04104608533a609f27c112a1ea12b9d8275416ae0c0f53b0c3915bc828ac104298db6c9b4e4306cdb0c39143f0e166704ab82aa4bf7e0944d9b0c5aa5a6c308090fffb79041c620d0906c38799c3dce17e70f8b85a5c1b2e1f97068b8359c128a8ac1051c908c41c8a8ac104118214cb1b61ed578b08305c1bbac961bfa987994ee4df161d2e08385b62c30e45061687a8d15820853593085ab43d5a1fdd061e8218c13de1f2d3b89830fc3cca0c353ca78b24d34c1e6618bb987dcc2ea608d305a987acc11664030cd30fc98478b23347048a9d49c3d1df26186ee87a3b64c3c4610b3782a7c14be29610722a2b0410460853663082254186a0cf53bb7731861c8a8ac104118214c2e3e431306ea833d4e7b5c4618722a2b04104608535bd082bbc14fe296105eb827d5bf42c0610f5082a3c55f20ddd33b5701861c8a8ac104118214d3e01dfa18f32830d4f29e0a8f06ee8ef4478b26726dbd0fae841c8a16a90722a2b04104608531fa4828dc2ef2578f17527ae8618120e4506168268d1582085341e0822543cca0c35461087dd51782dbc10bfc87fe4100a17890fb18343c19ae0aa90bbc9657d15421ea11de882184fa6236db0bd5821ac3f560c6b0f7d8286c17b60a07451085bc54d428ea10f9782b0c2ee22457259187cccb00e1753044e9f10b1d430a2d45608208c14f208790fce82f0b4d430e456f20a2b0410a63bb320139fb4496461f2f06a1829e315430e4504a2828b5158208532bc7be485d14264370fbca28842d9e1f2f04fd837ecb1260ac30635859ac12464b230fbd82cec16065807048a8347452623fa90fb67a2879142c7210b6772286145a8ac1041185eac10d61fab063587e6c12761efb050d85e6c17b60a0715d0824541bca09e50b7887db417860a790b5e8fd641231c721cd90b9f0415320dfb14988d6c336430e450516a2b04104608530fcd8216c1cb61fab063582dac18360ddb060387dec3e76091514988379413ca16f10fb682f0c14f216bd0f978247415860b0304917e4861c8ade4145608208c10a6097b06bd87eac18d61f9b049d87bec1436179b056d82f6c140e091506f2827942de20bc345108dda457420a99053c8246412d216cf0f9782df47eb20a05117b85cf4547a16d11ba782d4b14430e4504a2b7905158208530b9287de473d216cf0f978313c6ed20a8505028c9a4547a3bb6c610c3914145ade4145608208c10a68bc11fa4b6f041a1e0cd7055485de5bf821ea11de885eac1ad61fab05b5824ec2ef60e1504f287db411da40270b6777f062e2a2623049d87cec3f560b6b0bd5825ec1cb616cf73e0c3914128a8ac104299291c2e4a684aede0c39151582082304298a584d2dd8bc18722a2b046b320ddd0554827d42ef20d0f7d6060f063faa29615ce083915bc828ac104118214d4b8209d70bb78223cbb8e0ddd2589697061c8a8ac104118214cf425b9c1867aa2b03b3830e4504d185fd413c60d270f8b835dc2eee0cef0b4f8267c2f7e1fbf0f3f825fc2d5217d70722a2b0413ea177926ae8337c1c8a8ac104118214df582083f06ea96dcbf5830e456f20a2b0410460853044a830d4886d8ac1872287ffd82820aa936099868c8fc6563f255187ffdd982e8c124a382e5bd98309450fffb79041b6e0af70f7b85fdc101e1e77281482cdc13ba0a39067c9fe0c1bea0876f460c25143ffede4151c0b35043dfe09ff06cb85fbc10be0c5f043f85dfc157e0dff06c7833e41c8a09450fffbb504a6861f25122585c1c110e1fab0b3587e6c14d60b7b27419190c77a2223d054c832644b4e0e2f0f6a8828c6ed2174f06bc82ebcf78a0a8505028ff9bda831fff06fa87b7b9a8309456f20931f4e28e66133d519e44ccfc67f27315182d7c3f1e68730f6a8d125780217251fcd82f7c1bba7f530f3293c4c78b26f6ee0a0c7ffc186e093706ab9b60bbc830d35047a839156b0217930fc98214c168a0cc50f62827141b8a61a323f1958fcd826f4410f3385edc16ee0cf705fb8c9a44c6208ab065585d4c11a61f33042587d2c14e68c410b6687b341aaebb013dda631075f020d56fa20c7ffd4702e441355185dfbc883d78174209c51ccc264c7d3d519251c16be4e3ef420c7ffc3dfe0d97042f821fcb04a26311cd7822ac1956175304698212c3e960a730fff830dd5f03258f2d2a82b34ee6a4f35138575e063ffe1ed50b6687b3517021eff04ff8365c172e17ef042f8317c18fe8380c5c0dc51c98fa52a324a39e44c16bead80d1c0c7ffcd6861f7ec1c0c7ffd5b02087f0fff830dca8067bb4d6c0d31f43f1e34496b4082f7b6b030809072287a8c3ffebc81064482be42df21ef904fc8231c158e16e704f385adc136e0c6f0537833bc2dde1eef05f787fbc103e8281041185aa5cd021ed506ea82dbc12de090f6b40c251414724f5ef340c25149d46090f36cd828e54502170d05b79d16c11ae1f790b9782b3c2d060db12cad9e5b46465a281872282f6440a58281872285aa4d825bc81840487a8c3ffef7010ffa82034181a097705bb82a7c1b7e087f053fac2041c8a16a905e68232c199608d305698312c2e5690810fe76c2061c8a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x9b7067787bbc17de081f0fb7b5f85bbc2096ef968c39143ffe8ac17e6887bfc10fe177f6d80a5d43f9a3de416ce0a53442fba0ca70f4b833dc13de08ff045fb4d4415bd94d1ef20aa3442ffa0ba7042b82fdc183e0cff0b5fb4d4413bda8d1ef20a0344164e089705bb82bbc177e167f0b9fb4d4411bd80d1ef20a3d442f0e0cd7071b8375c14ce083747f063d461c8a8ac1055485de5cea1975194b0b9d463ffede4169b0a4d4416c2098704238331c1a4e08a70b538369c144e17c769a8f5f854dc19351f828ae1457aa21fff52e0a4544186dbd5184d1b67059aa21ee30553be1439aa30c0904a2b5f8592a20a397ca8839243f8efac152e08309bf2a3de416bf0be1441bce08ef75d0835bb92a3de416bf087c3c1c8e0d0f6c2864547e8a28651151e8268416a61f53066985d4c11a60ad306958222c1c8a8ac104299791c78de09d169489f9c4185986518722a2b0410a6578f73309f4c41c8a0c2d0fffb79051582085305eca9d841c5e3bb3201382814fda20aed05b4833b42f323b07226485a63e8a30e456f20a2b0410a609d51d2993af4547a44d2fc28c7d45d0a1b8518fffaa143b0a30b6753708323bd0a3c21140486a1461b6e1777460887bdbe0a30a2d04d187ffdbc820b6d04818340c11c60ce3057185e9c18ae09ff0f5fb08441c6e0e4545608208c10a6d7e152e0834fc1bbe1e65061a9707c2f1e0ddd05ec83914185a8ac1042983665eb222a3d04d082d4c3ea648930ba98234c13aa0d2b0445b4a44fce25e46fac8c39151582085323a0827554322f9917b488ae83f3230e4504a2a2b0410a617250fe29091c1a5e0a0510ed87d3c16fa3faf1cf4686461a5e3bb31da283915bc828ac104299f4c54ec27ed1386187d3bed230e456f20a2b0410a61f9b072d87eac16d6095b066d8376c3e760915057295e3da522474104ea91bbba52308090722b790515820853151e8268416a61f53066985b4c13a648930ba98234c15a61ed306e9827542f661e730bb98302c16961f4b04d58222c12960db3055587e2c1b964e87071a83334a1423c253df660247158208237988b3c4413ea534147f08e9239e23a5c15388b7905afc2175f048bb77842fbda7118722b7905158208230429b5f84e6aefac10f6a87c3c142e5072f988c30041812094505168268dbc828ac16bf0838f41a7a0b3d04cb879b4197e083704fa85b7c131e0ddd52e0828fd2c220c350f328ae143df609fb06fd87eac18d6166b0bd58386c173616eb065d8316c77a21795042a8a3641b1a0d8104e083524153208990b9287f143ef27141048c658461802d7e1051f830d43cca2b850f7d827ec1bf61fab0635859ac2f560cbb059d8ef4410aa091504488f6d384230945051c85e3c131e0b676bf0b3045a5c21f0ee608f7904191d8c11860083914128a0a2d4560829a42cd20af70bfb8355c13ea17791eb783915bc828ac1042982cdd9fc20877061a83774fc3608990f8c87a84e48e08b73fe88eeccfda25892e7f0e970414ed) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x16b70f5b835dc11ee16f706fb859dda6a21fb6f0e8c7ffdbc82d6d106e387f9c2f6e0c6f0b3785a7c173e085f0b2f8227da6a20d1eeb68c7ffdbc82f2d1057c82b1c13ce) (ReplayFast.packedGroup 0 0x8ac1067a87ffdbc82e1d105d48311c12ce))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| pos 20 ||| neg 22 ||| pos 36 ||| neg 43 ||| neg 48 ||| pos 76 ||| pos 90 ||| neg 103 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 20 ||| neg 22 ||| pos 36 ||| neg 43 ||| neg 48 ||| pos 76 ||| pos 90 ||| neg 103 ||| pos 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 20 ||| neg 22 ||| pos 36 ||| neg 43 ||| neg 48 ||| pos 76 ||| pos 90 ||| neg 103 ||| pos 107)) (b8 : f 8 = true) (b20 : f 20 = false) (b22 : f 22 = true) (b36 : f 36 = false) (b43 : f 43 = true) (b48 : f 48 = true) (b76 : f 76 = false) (b90 : f 90 = false) (b103 : f 103 = true) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 40, 45, 72, 87, 97, 152, 180, 207, 214] := by
    by_contra hno
    have : (neg 8 ||| pos 20 ||| neg 22 ||| pos 36 ||| neg 43 ||| neg 48 ||| pos 76 ||| pos 90 ||| neg 103 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 40 ||| 2 ^ 45 ||| 2 ^ 72 ||| 2 ^ 87 ||| 2 ^ 97 ||| 2 ^ 152 ||| 2 ^ 180 ||| 2 ^ 207 ||| 2 ^ 214).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h40 : (2 ^ 40 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h180 : (2 ^ 180 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h40, h45, h72, h87, h97, h152, h180, h207, h214]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 40/2=20 by decide, show 40%2=0 by decide] at ek; simp [b20] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 180/2=90 by decide, show 180%2=0 by decide] at ek; simp [b90] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek

end Packed32Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed32Bank.L1Proof : Packed32Bank.R0.H2 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  let p : Path := fun i => (s i, q i)
  have g : Good p := by
    refine ⟨?_, adj⟩
    intro i j h
    exact inj i j (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨w, d, h⟩ := projection p g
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
  have ne : (p 0).1 ≠ (p 51).1 := by
    have i := congrArg List.head? sh
    have j := congrArg List.getLast? sh
    rw [List.ofFn_succ] at i
    rw [List.ofFn_succ_last, List.replicate_succ' (n:=f)] at j
    simp [List.replicate_succ] at i
    simp [List.getLast?_append] at j
    simp [p, i, j]
  have dbl : ∀ x ∈ CertH5.ports, Double p x := fun x hx => by
    have lt : x < 64 := by simp [CertH5.ports] at hx; omega
    have hx' : x ∈ ([0,12,48,60,31] : List Nat) := by
      simpa [CertH5.ports, or_assoc, or_left_comm, or_comm] using hx
    exact (h.ports x).mp (Carries.port (has x hx') lt h)
  have sub : CertH5.ports ⊆ d := fun x hx => (h.ports x).mpr (dbl x hx)
  have nd : CertH5.ports.Nodup := by decide
  have r : d ⊆ CertH5.ports := by
    intro x hx
    apply Classical.byContradiction
    intro out
    have a := (List.nodup_cons.mpr ⟨out, nd⟩).length_le_of_subset (List.cons_subset.mpr ⟨hx, sub⟩)
    rw [h.size] at a
    exact (show ¬ (x :: CertH5.ports).length ≤ 5 by simp [CertH5.ports]) a
  have sh5 : Sheet p 5 w CertH5.ports :=
    ⟨g, h.nd, nd, h.seen, fun x => ⟨dbl x, fun z => r ((h.ports x).mpr z)⟩, rfl, h.area, h.balance⟩
  have ph : Physical w p := ⟨g, sh5, ne, dbl⟩
  have m := ph.model (geometry sh5 (by simp [CertH5.ports, List.subset_def]))
  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed32Bank.L1Data.last (CertH5.Sinz.extAssign p w) (Packed32Bank.L1Data.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, true, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b90 : CertH5.Sinz.extAssign p w 90 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, false, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed32Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b20 b22 b36 b43 b48 b76 b90 b103 b107


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 :=
  (Packed32Bank.R0.main Packed32Bank.L0Proof Packed32Bank.L1Proof)

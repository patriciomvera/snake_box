import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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


namespace Packed33Bank.R0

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
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(59,false,true),(59,true,false),(7,true,true),(7,false,false),(41,true,false),(25,false,false),(38,true,true),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(59,false,false),(59,true,false),(7,true,true),(7,false,false),(41,true,false),(25,false,false),(38,true,true),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R0

namespace Packed33Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (leaf 4496449539)) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 9866109059)))))) (.fork (.fork (.fork (.fork (leaf 10939850883) (leaf 13087334531)) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299)))) (.fork (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 13087563907))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 7147429601283) (leaf 11545476112387))))) (.fork (.fork (.fork (leaf 20341569134595) (leaf 11545744547843)) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))) (.fork (leaf 90718904295555) (.fork (leaf 81923079708803) (leaf 90719172731011))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)))) (.fork (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547))) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731))))) (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 79187223900077411688054791) (.fork (leaf 83022322917507) (leaf 83022725570691))) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))))) (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 22541129293831)))) (.fork (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159))) (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829))))) (.fork (.fork (.fork (leaf 40133315338245) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281)))) (.fork (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 40134926082057))) (.fork (leaf 79791760605869319544422404) (.fork (leaf 92919001325703) (leaf 110511187370119)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110512261111943) (leaf 92919001325701)) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 110512261243017)))) (.fork (.fork (leaf 118482109704489460334379140) (.fork (leaf 1138699) (leaf 14844279480323))) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))))) (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085)))) (.fork (.fork (leaf 15944059559941) (.fork (leaf 42332338626565) (leaf 42333143965709))) (.fork (leaf 81000834017453136196747268) (.fork (leaf 112710479093893) (leaf 112711552966797)))))) (.fork (.fork (.fork (.fork (leaf 119691183116071077963448452) (leaf 1171471)) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727)))) (.fork (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039))) (.fork (leaf 43432789794823) (.fork (leaf 96217938911367) (leaf 120295719821861886777966726))))) (.fork (.fork (.fork (leaf 9346855575561) (leaf 82209907429028706310520840)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))) (.fork (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389)))) (.fork (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 83418980732527781374738436))) (.fork (leaf 86321931657349) (.fork (leaf 117108525703317) (leaf 117108257235077))))) (.fork (.fork (.fork (leaf 117108525670533) (leaf 122108149311589196837830788)) (.fork (leaf 122109330011296305306026116) (.fork (leaf 122109330011298504329281668) (leaf 1237015)))) (.fork (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863))) (.fork (leaf 30238247673863) (.fork (leaf 47832447000599) (leaf 30238650327047)))))) (.fork (.fork (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823)))) (.fork (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118208171532423))) (.fork (leaf 122712686017380005652349062) (.fork (leaf 122713866609000723063652486) (leaf 122713866717087114120544390))))) (.fork (.fork (.fork (leaf 122713866717090412655427718) (leaf 1253401)) (.fork (leaf 13745439023113) (.fork (leaf 31337759301641) (leaf 84626873552489231146975240)))) (.fork (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568))) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 123318403422882320981606548))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154)))) (.fork (.fork (leaf 2080612379) (leaf 1946378259)) (.fork (leaf 3959660571) (.fork (leaf 2080595987) (leaf 3959676955))))) (.fork (.fork (.fork (leaf 1812094987) (leaf 3959644179)) (.fork (leaf 3959644171) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))) (.fork (.fork (leaf 10537361555) (.fork (leaf 10537361547) (leaf 12550643867))) (.fork (leaf 10671579283) (.fork (leaf 10671579275) (leaf 12550660251)))))) (.fork (.fork (.fork (.fork (leaf 14698143899) (leaf 10403078283)) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467)))) (.fork (.fork (leaf 14698111115) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410))) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025421))))) (.fork (.fork (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805)))) (.fork (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935))))))) (.fork (.fork (.fork (.fork (.fork (leaf 52228882915343) (leaf 52231030431771)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895)))) (.fork (.fork (leaf 122606218076311) (.fork (leaf 122606218076303) (leaf 122608365592731))) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749209))))) (.fork (.fork (.fork (leaf 35736342749201) (leaf 35736342732825)) (.fork (leaf 35736342732817) (.fork (leaf 35736342700049) (leaf 106113677910169)))) (.fork (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 123708011454621))) (.fork (leaf 123708011454617) (.fork (leaf 1335331) (leaf 54428308889603)))))) (.fork (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291)))) (.fork (.fork (leaf 124806046703747) (.fork (leaf 1351717) (leaf 29139809902597))) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 88255274378863047984037892))))) (.fork (.fork (.fork (leaf 88255274414894044026257412) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 125905424130181) (leaf 126945623585576176900653188)))) (.fork (.fork (leaf 1368103) (.fork (leaf 25841275035655) (leaf 56628003282983))) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 88858040197222780681601030)) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)))) (.fork (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343))))) (.fork (.fork (.fork (leaf 127550160291368085226799238) (leaf 1384489)) (.fork (leaf 57727112241189) (.fork (leaf 57727112241161) (leaf 89462576903014139050622984)))) (.fork (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 92919941079177))) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)))))) (.fork (.fork (.fork (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 103915460059301))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))))) (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 61027123585063) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))) (.fork (leaf 91277957943850287122137102) (.fork (leaf 105015105904807) (leaf 129966536164050399005032590))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 129968307114531869905174670)))) (.fork (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446953))) (.fork (leaf 62126769446929) (.fork (leaf 106114751783085) (leaf 106114751783081))))) (.fork (.fork (.fork (leaf 106114751766697) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 33538661834773)))) (.fork (.fork (leaf 29140480991253) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420)))))) (.fork (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 1499191)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))) (.fork (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126))) (.fork (leaf 135802505322647) (.fork (leaf 135801968320663) (leaf 132384387839312852956790934))))) (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581)))) (.fork (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 35737953542185))) (.fork (leaf 35737953542169) (.fork (leaf 35737953443865) (leaf 106115288719529)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537)))) (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483))))) (.fork (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977629)))) (.fork (.fork (leaf 68723839311925) (.fork (leaf 68723839311901) (leaf 106115557073053))) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)))))) (.fork (.fork (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494))) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 64)))) (.fork (.fork (leaf 192) (.fork (leaf 4362592317) (leaf 4362592313))) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362575905) (leaf 8657575997)) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993)))) (.fork (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))) (.fork (leaf 12953575613) (.fork (leaf 12953575601) (leaf 12953575585))))) (.fork (.fork (.fork (leaf 17248559295) (leaf 12953559217)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))))) (.fork (.fork (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))) (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808731320451))) (.fork (leaf 1613893) (.fork (leaf 55530505183301) (leaf 42336097181701))))) (.fork (.fork (.fork (leaf 55530236715013) (leaf 97926681115943859833552900)) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661)))) (.fork (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 125908377247941))) (.fork (leaf 117111747289221) (.fork (leaf 136617030250594996665729156) (leaf 136617030286625992707948676)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1630279) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719)))) (.fork (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 56630687948871))) (.fork (leaf 47834057990151) (.fork (leaf 98531217821732469624815622) (leaf 118210990497927))))) (.fork (.fork (.fork (leaf 127007083520135) (leaf 127008023044231)) (.fork (leaf 137221566956385805480247430) (.fork (leaf 137221566992417901034094726) (leaf 1646665)))) (.fork (.fork (leaf 57729259987013) (.fork (leaf 57730333745161) (leaf 99135754527527676485877828))) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768)))))) (.fork (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 114912455598217)) (.fork (leaf 128107132035209) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)))) (.fork (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))) (.fork (leaf 99740291233316286277107722) (.fork (leaf 138430640403999518663131274) (leaf 1679437))))) (.fork (.fork (.fork (leaf 59928551710789) (leaf 59929625469003)) (.fork (leaf 59928551710733) (.fork (leaf 59929625468997) (leaf 59928551661581)))) (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827939109294114897932))) (.fork (leaf 130306155323589) (.fork (leaf 130306960662733) (leaf 139035177109791426989342916))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139034586759936223286427788) (leaf 61028197523471)) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)))) (.fork (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 1712209))) (.fork (leaf 62127843434573) (.fork (leaf 62127843434569) (leaf 62127843434513))))) (.fork (.fork (.fork (leaf 62127843418185) (leaf 62127843418129)) (.fork (leaf 62127843385361) (.fork (leaf 123709085556937) (leaf 140244250453817950360633488)))) (.fork (.fork (leaf 140244250521373594172883088) (.fork (leaf 102158438020455122562727954) (leaf 140848787191137255437123730))) (.fork (leaf 140848787191138354948751506) (.fork (leaf 134705007206611) (leaf 134705007206597)))))) (.fork (.fork (.fork (.fork (leaf 121510330671253) (leaf 134705007206549)) (.fork (leaf 134704470204565) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)))) (.fork (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940))) (.fork (leaf 1761367) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070))))) (.fork (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038389123694614)) (.fork (leaf 122609976631495) (.fork (leaf 135804653068499) (leaf 122609976631447)))) (.fork (.fork (leaf 135804653068487) (.fork (leaf 135804653068439) (leaf 135804116066455))) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 1777753) (.fork (leaf 48934106505241) (leaf 103972048137830297584173128)))) (.fork (.fork (leaf 103972048137830297584173080) (.fork (leaf 103972048137830297584074776) (leaf 103972048137830297449857048))) (.fork (leaf 136904298930391) (.fork (leaf 123709622493385) (leaf 136904298930389))))) (.fork (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136904298930377)))) (.fork (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345))) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771)))))) (.fork (.fork (.fork (.fork (leaf 138003407790235) (leaf 1810525)) (.fork (leaf 68725718491165) (.fork (leaf 123709890928845) (leaf 139103322218709)))) (.fork (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 123709890863261))) (.fork (leaf 139103322218653) (.fork (leaf 121510330736797) (leaf 139103053652125))))) (.fork (.fork (.fork (leaf 143871470688569400049107100) (leaf 1826911)) (.fork (leaf 69825364418639) (.fork (leaf 52232641437727) (leaf 69825364353055)))) (.fork (.fork (leaf 105785658228184424664186910) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (leaf 140202833862815) (.fork (leaf 144476007394360208863641758) (leaf 123710025212113))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709890896033) (leaf 123709622460577)) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960)))) (.fork (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98))) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939))))) (.fork (.fork (.fork (leaf 7718346851) (leaf 6778806339)) (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 7718363235)))) (.fork (.fork (leaf 6913024067) (.fork (leaf 7718396003) (leaf 7181459523))) (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403)))))) (.fork (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)) (.fork (leaf 15772459235) (.fork (leaf 15369789635) (leaf 15369789603)))) (.fork (.fork (leaf 15772475619) (.fork (leaf 15504007363) (leaf 15504007331))) (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787))))) (.fork (.fork (.fork (leaf 16309313731) (leaf 16309313699)) (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))) (.fork (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264549))) (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 134706081079523)))) (.fork (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165))) (.fork (leaf 125909316706469) (.fork (leaf 1892455) (leaf 61029942616163))))) (.fork (.fork (.fork (leaf 65427989127267) (leaf 57731273482311)) (.fork (leaf 57731273482279) (.fork (leaf 61029808365639) (leaf 61029808365607)))) (.fork (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))) (.fork (leaf 108203214782563847118569510) (.fork (leaf 135805324288227) (leaf 128108608643271)))))) (.fork (.fork (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671)))) (.fork (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841))) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 62129454227529))))) (.fork (.fork (.fork (leaf 62129454227497) (leaf 62129453998121)) (.fork (leaf 108807751456828358694338600) (.fork (leaf 136904835915977) (leaf 136904835915945)))) (.fork (.fork (leaf 128108608430249) (.fork (leaf 136904835899593) (leaf 136904835899561))) (.fork (leaf 128108474212521) (.fork (leaf 136904835670185) (leaf 1925227))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627280851043) (leaf 67627415068771)) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003)))) (.fork (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683))) (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989))))) (.fork (.fork (.fork (leaf 68727060930637) (leaf 110016824868412175078228012)) (.fork (leaf 139104127590605) (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)))) (.fork (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897103))) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767)))))) (.fork (.fork (.fork (.fork (leaf 62129856700463) (leaf 140203773452463)) (.fork (leaf 149311710749391465442230478) (.fork (leaf 149311194236051052899713198) (leaf 149311710749391465442033838)))) (.fork (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 70926084153425))) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136))))) (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491)))) (.fork (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643))) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 112434676557187077582389332) (.fork (leaf 139104933028069) (leaf 139104933028053)))) (.fork (.fork (leaf 136905641205973) (leaf 151125025714356761367576756)) (.fork (leaf 2023543) (.fork (leaf 69826975162455) (leaf 69826975162423))))) (.fork (.fork (.fork (leaf 65427854778423) (leaf 113039213253971786519593046)) (.fork (leaf 113039213253971786519461942) (.fork (leaf 140204444672231) (leaf 140204444672215)))) (.fork (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055))) (.fork (leaf 136905775308983) (.fork (leaf 151729562420147570182111414) (leaf 152334099125940578825207992)))))) (.fork (.fork (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))) (.fork (.fork (leaf 8389615731) (.fork (leaf 8389615723) (leaf 8523833459))) (.fork (leaf 8523833451) (.fork (leaf 8523833403) (leaf 8255332459))))) (.fork (.fork (.fork (leaf 8255332411) (leaf 8255266875)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599019)))) (.fork (.fork (leaf 16980599003) (.fork (leaf 17114816755) (leaf 17114816747))) (.fork (leaf 17114816731) (.fork (leaf 17114816699) (leaf 16846315755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16846315739) (leaf 16846315707)) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))) (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460))))) (.fork (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067049149)))) (.fork (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243728991))) (.fork (leaf 69827243728959) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)))))) (.fork (.fork (.fork (.fork (leaf 140204578889967) (leaf 140204578889951)) (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578824383)))) (.fork (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473))) (.fork (leaf 70927023743041) (.fork (leaf 70926889525313) (leaf 141304358969537))))) (.fork (.fork (.fork (leaf 141304358772929) (leaf 141304224751809)) (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4227333) (leaf 4243717)))) (.fork (.fork (leaf 4210951) (.fork (leaf 4227337) (leaf 4276489))) (.fork (leaf 4227341) (.fork (leaf 4227345) (leaf 4260113))))) (.fork (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4210967)))) (.fork (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))) (.fork (leaf 4325657) (.fork (leaf 4210971) (leaf 4243739)))))) (.fork (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741)))) (.fork (.fork (leaf 4325661) (.fork (leaf 4210975) (leaf 4325663))) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983))))) (.fork (.fork (.fork (leaf 4260135) (leaf 4276519)) (.fork (leaf 4227369) (.fork (leaf 4276521) (leaf 4210987)))) (.fork (.fork (leaf 4243755) (.fork (leaf 4292907) (leaf 4309291))) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4358447))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4276531)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4260151))) (.fork (leaf 4276535) (.fork (leaf 4211007) (leaf 4260159))))) (.fork (.fork (.fork (leaf 4227393) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4227397) (leaf 4243781)))) (.fork (.fork (leaf 4211015) (.fork (leaf 4227401) (leaf 4276553))) (.fork (leaf 4309321) (.fork (leaf 4211019) (leaf 4243787)))))) (.fork (.fork (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4309325)))) (.fork (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4292943))) (.fork (leaf 4309327) (.fork (leaf 4342095) (leaf 4276563))))) (.fork (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4276567) (.fork (leaf 4227417) (leaf 4276569)))) (.fork (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4358499))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211047) (leaf 4227433)) (.fork (leaf 4260201) (.fork (leaf 4276585) (leaf 4227437)))) (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513))))) (.fork (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4211067)))) (.fork (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755))) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))))) (.fork (.fork (.fork (.fork (leaf 4325757) (leaf 4211071)) (.fork (leaf 4260223) (.fork (leaf 4292991) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))))) (.fork (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4473225)))) (.fork (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4489613))) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424085) (leaf 4440469)) (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4456855)))) (.fork (.fork (leaf 4473239) (.fork (leaf 4424089) (leaf 4456857))) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))))) (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4456863))) (.fork (leaf 4489631) (.fork (leaf 4440485) (leaf 4473253)))))) (.fork (.fork (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4473255) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027))))) (.fork (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4489645) (.fork (leaf 4407727) (leaf 4456879)))) (.fork (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4473267))) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424125) (leaf 4440509)) (.fork (leaf 4489661) (.fork (leaf 4555197) (leaf 4407743)))) (.fork (.fork (leaf 4456895) (.fork (leaf 4489663) (leaf 4424129))) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))))) (.fork (.fork (.fork (leaf 4555201) (leaf 4424133)) (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4407751)))) (.fork (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4424137))) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057)))))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4407755)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677)))) (.fork (.fork (leaf 4424145) (.fork (leaf 4489681) (leaf 4407763))) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301))))) (.fork (.fork (.fork (leaf 4407767) (leaf 4456919)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693)))) (.fork (.fork (leaf 4538845) (.fork (leaf 4407775) (leaf 4456927))) (.fork (leaf 4489695) (.fork (leaf 4522463) (leaf 4424161))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4407783))) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4489709))))) (.fork (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4489711) (.fork (leaf 4424181) (leaf 4440565)))) (.fork (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4456951))) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))))) (.fork (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189))) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4489727))))) (.fork (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731)))) (.fork (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990)))) (.fork (.fork (leaf 483339) (leaf 1531915)) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))))) (.fork (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560)))) (.fork (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 14227767307))) (.fork (leaf 14228217940) (.fork (leaf 14362001419) (leaf 1794059)))))) (.fork (.fork (.fork (.fork (leaf 1794187) (leaf 15033171979)) (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131)))) (.fork (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 942091))) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))))) (.fork (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))) (.fork (.fork (leaf 1335443) (.fork (leaf 11543085075) (leaf 11543928876))) (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080799796) (leaf 12214255635)) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923)))) (.fork (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))))) (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14227767315)))) (.fork (.fork (leaf 14228283476) (.fork (leaf 14362001427) (leaf 14362501206))) (.fork (leaf 1794067) (.fork (leaf 1794195) (leaf 15033171987)))))) (.fork (.fork (.fork (.fork (leaf 15033589856) (leaf 876563)) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267)))) (.fork (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))) (.fork (leaf 1990803) (.fork (leaf 10200834072) (leaf 10939990040))))) (.fork (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680)))) (.fork (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688))) (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 116558433779736)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698086424) (leaf 123155503644696)) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 10201489432)))) (.fork (.fork (leaf 16308699160) (.fork (leaf 11543085091) (leaf 11544059948))) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539))))) (.fork (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939)))) (.fork (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168)))))) (.fork (.fork (.fork (.fork (leaf 13690830883) (leaf 13691543628)) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 14362001443)))) (.fork (.fork (leaf 1794083) (.fork (leaf 1794211) (leaf 15033172003))) (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155))))) (.fork (.fork (.fork (leaf 1335403) (leaf 1925283)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411)))) (.fork (.fork (leaf 1990819) (.fork (leaf 95669054717996) (leaf 98967589650476))) (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 12550766636))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543273516) (leaf 13087637548)) (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 116559775957036)))) (.fork (.fork (leaf 117659287601196) (.fork (leaf 14698250284) (leaf 123156845821996))) (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 11543666732))))) (.fork (.fork (.fork (leaf 16308863020) (leaf 98967723868206)) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246)))) (.fork (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126))) (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 14698266670)))))) (.fork (.fork (.fork (.fork (leaf 123156980039726) (leaf 11677818926)) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406)))) (.fork (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180))) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996))))) (.fork (.fork (.fork (leaf 112162266251316) (leaf 117659824472116)) (.fork (leaf 14698315828) (.fork (leaf 123157382692916) (leaf 12080472116)))) (.fork (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 12214296630))) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698332214) (leaf 123157516910646)) (.fork (leaf 12214689846) (.fork (leaf 15772074038) (leaf 12214755382)))) (.fork (.fork (leaf 16308944950) (.fork (leaf 548923) (leaf 1597499))) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683))))) (.fork (.fork (.fork (leaf 13423304776) (leaf 13690830907)) (.fork (leaf 13691740236) (.fork (leaf 14227767355) (leaf 14228611156)))) (.fork (.fork (leaf 14362001467) (.fork (leaf 1794107) (leaf 15033172027))) (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179)))))) (.fork (.fork (.fork (.fork (leaf 1532011) (leaf 1925307)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))) (.fork (.fork (leaf 1990843) (.fork (leaf 13422362691) (leaf 13423370312))) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 14227767363))))) (.fork (.fork (.fork (leaf 14228676692) (leaf 14362001475)) (.fork (leaf 1794115) (.fork (leaf 1794243) (leaf 15033172035)))) (.fork (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187))) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 942147))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 112163608428616) (leaf 116561655005256)))) (.fork (.fork (leaf 117661166649416) (.fork (leaf 14698479688) (leaf 123158724870216))) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952))))) (.fork (.fork (.fork (leaf 16309092424) (leaf 14698512460)) (.fork (leaf 123158993305676) (.fork (leaf 13691084876) (leaf 15772254284)))) (.fork (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 117661971955796))) (.fork (leaf 14698578004) (.fork (leaf 123159530176596) (leaf 14227955796)))))) (.fork (.fork (.fork (.fork (leaf 15772319828) (leaf 14228021332)) (.fork (leaf 16309190740) (.fork (leaf 123159664394326) (leaf 14362173526)))) (.fork (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 15034179680))) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 1794163))))) (.fork (.fork (.fork (leaf 1990875) (leaf 15033262176)) (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056)))) (.fork (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 112))) (.fork (leaf 97) (.fork (leaf 1089541) (leaf 117877573070759544562450567)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95118293049477) (leaf 119691183188135269272494218)) (.fork (leaf 120295719893919480815894662) (.fork (leaf 82208726765350394861289480) (leaf 47830433718279)))) (.fork (.fork (leaf 47830836371463) (.fork (leaf 103914386186381) (leaf 124806583574659))) (.fork (leaf 125905692565637) (.fork (leaf 130304812884109) (leaf 105015105904783))))) (.fork (.fork (.fork (leaf 65425170161715) (leaf 135802505322663)) (.fork (leaf 55530505150469) (.fork (leaf 125908377215173) (leaf 127008023060679)))) (.fork (.fork (leaf 128107132035271) (.fork (leaf 128107132035269) (leaf 114912724033677))) (.fork (leaf 139035177109789777520525452) (.fork (leaf 121510330785989) (leaf 122609976533143)))))) (.fork (.fork (.fork (.fork (leaf 103971162662587912732344344) (leaf 123709622509721)) (.fork (leaf 105181121531399715726983196) (.fork (leaf 139103053717661) (leaf 128108474425541)))) (.fork (.fork (leaf 128108474425509) (.fork (leaf 130307497681093) (leaf 146289027247455171178430628))) (.fork (leaf 65428391780451) (.fork (leaf 131407277777123) (leaf 131407143526599))))) (.fork (.fork (.fork (leaf 147498100659037338362216648) (leaf 148706731317236538923385004)) (.fork (leaf 139104664461525) (.fork (leaf 151125025727869210456785076) (leaf 151124878140404171691163828)))) (.fork (.fork (leaf 69826975031351) (.fork (leaf 113039213253971786519593014) (leaf 140204310323415))) (.fork (leaf 151729562424653919393988790) (.fork (leaf 151729341059218685667492022) (leaf 69827243729007))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243725) (leaf 4260127)) (.fork (leaf 4260137) (.fork (leaf 4309289) (leaf 4243805)))) (.fork (.fork (leaf 4407687) (.fork (leaf 4505997) (leaf 4407711))) (.fork (leaf 4506029) (.fork (leaf 4473299) (leaf 4522451))))) (.fork (.fork (.fork (leaf 4522461) (leaf 4440549)) (.fork (leaf 4506089) (.fork (leaf 4506093) (leaf 4407807)))) (.fork (.fork (leaf 4456959) (.fork (leaf 16643981323) (leaf 16644137080))) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 136349643374616)))))) (.fork (.fork (.fork (.fork (leaf 14362632278) (leaf 16643981347)) (.fork (leaf 16644333688) (.fork (leaf 136350985551916) (leaf 136351119769646)))) (.fork (.fork (leaf 136351522422836) (.fork (leaf 136351656640566) (leaf 16643981371))) (.fork (leaf 16644530296) (.fork (leaf 16643981379) (leaf 16644595832))))) (.fork (.fork (.fork (leaf 136352864600136) (leaf 136353133035596)) (.fork (leaf 136353669906516) (.fork (leaf 15772336214) (leaf 136353804124246)))) (.fork (.fork (leaf 16644792440) (.fork (leaf 136354475212896) (leaf 16643981419))) (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [45, 39, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 4 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU0⟩⟩, ⟨extraU1, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 3 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 3 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 3 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x1f706f7417ba03dc1ddd06eec0bb813ba01dd0f6e076ee06dc1add056e80b7073760cdc04dd046e803707d7783d701d7436ba0b5c035d8757035740aba095c015dc3cb81cba065d0d2e052ec04b838ba0c5d022e042ef801707e741f3a079c1b9d05cec07383b3a0d9d02ce04cee019c1e9d074e81a706a760a9c029d0e4e8327012778227002743e3a0f1c071d86c702c74063a1d1c0d1dc0a38123a011d0f0e070ec0c38343a0a1d010e0e0efc1838083a081d000e0ff683fb607ec1bed05f680fb077b706f602f6827b403d83ddb0776037686bb415d805dbc39d819da04ed04760076c3ed81eda076d0db605b6e036c1d6d06b6815b025b6016c1e6d0736819b069b7c14d804da1c6d06360236821b6006c1fad07d681eb06eb705d601d6876b41b580b5b04d600d687ab41d580d5bc3558155a02ad0e560656c0958115a00ad0f960796e072c1b2d059680cb074b60d2c052d0496804b078b7f07160316868b41458045a1c2d830b010b4105a002c1fcdc1f980f9a1bcd05e601e6c3b981b9a05cd04e600e6f0f66076681b343598159b01660e66833340998119b803307d341e9a074c1b4d82d300d343a9a0d4c054df04a600a6879341c980c9a1a4d829300934389a0c4c044dc1098009a1f8d07c603c6c3718171a038d0ec606c6f02c604c6806343d181d1b03460d4682a340518391b832301234111a008c1f0d83c301c34361a0b0c030df8743034340a1a090c010d0f06c1c180c1a0a0d01060e06e0c0c040d0406800307fd60ff407f50dfa82fd00fd7877d037d40bea09f401f587bd03bd40dea1af40af5c05e839ea0cf5027a047ac01e83eea0f7503ba0dbaf82dd00dd43aea0d74057504bac02e83cea0e75033a0d3ae0a7402750e3a831d011d6087400750fda83ed01ed786ed02ed4076a1db40db5816d026d4036a1eb40eb5c0d68356a0ab5015a0e5ac1968096a08b5005a0f9aff079a039a86cd41668066a1d35834d014d4126a01341e35c1c680c6a1a35051a011ac3868186a0435041a001af0fea07ea81f5437a817ab01ea0eea837540ba813ab807507b541daa06d41ad582b500b5439aa0cd404d5f046a006a87d541ea80eaa1b5582d500d543aaa0d540555c12a802aa1e55072a032ac34a814aa02550e2a062af022a042a801543f281f2b03ca0dca82e5407283b2b836501654132a01941e9583a501a54352a0a940295f872503254092a089400950f8ac1e280e2a1b15058a018ae1d140d15028a8245004561e140e15030a828500857870503054082a0814001587f903f940fca1be40be5c07c83bca0de502f204f2c03c83dca0ee503720d72f82b900b9439ca0ce404e50472c01c83eca0f6503b20db2e0b6403650eb2835901596096401650f3283990199786990299404ca1c640c6581190219400ca1fa40fa5c0f48374a0ba501d20ed2c1b480b4a09a500d20f52fe0ea406a50d5282a900a94394b065202528229401483e4b83c901c94364a0b2403258749034940a4a09240125e1e240e25031286890289602241c25061281090209700120fe283f140f88378b05e201e2877141b880b8be09c401c50f6283b101b14358b05620162873141988098b8231003143e8a0f44074586d102d14068a1d440d45e0544094500a287910391606441a450522809107117062202228211400883f0b07c203c286e141708070bf0ec206c2816141308030a1e8583a101a14350a0a840285c3908190a048504420042c3e081e0a07050d820582f01820e82834140a08120b00820f02838140c08140b808107014180a04040805800107fe41ff207f81bf9f05fc01fc877e41bf00bf209f9807e07be41df206f81af9c15f005f21cf9067c027cc11f001f21f7907bc03bcf0dbc05bc80de43af01af302bc04bc805e43cf01cf3819e069e414f202781c79831e011e410f200781fb9ff07dc03dc86ee4177007721db9836e016e4137201b81eb9c1d700d721ab9055c015cc3970197204b9045c005cf0f9c079c81ce436701673019c0e9c834e40a701273804e078e41c7206381a39828e008e438720c380439f041c001c87f641fb00fb21bd982f600f643bb20dd805d9c13b003b21ed9076c036cc35b015b202d90e6c066cf026c046c803643eb01eb303ac0dac82d6406b03ab383560156412b201581e5983960196434b20a580259f87160316408b2085800590fccc1f300f321b9905cc01cce1d980d9902cc8266006661e980e99034c86a602a6780a607264193204980899802607c641e3207181b19c163006321d19068c028cc123002321e19070c030cf86860286404321c180c19020cc103000321fe907f403f4e1be80be901f4877a037a605e809e900f487ba03ba781ba06ba415d202e81ce9833a013a411d200e81f69c1ed00ed21b6905b401b4c3ad01ad2056904b400b4fe1e680e690334869a029a404d30e340634811a410d000d387ea03ea40f521ba80ba980ea076a41b5205a809a9e01a81ea9075481aa06aa60aa802a90e54832a012a70454005487ca41e500e530d94059480ca43a501a53e052809290094878a038a40c530d140514808a438501853810a020a400521fc80fc981f206f24179203c81dc9e0dc805c904e4807207b260ec806c90d6482b200b270e64066481324119001930fa407a481d2436901693f01a40ea4835240a90129201498792039240c921a480a49c049038920c4902240424c00903f120f8903c40dc4f05c401c4876241b100b1304c400c487a241d100d1386a202a2405121c880c8981220222401121f080f09f03840d8482c2406103a120d0981420242402121e080e09c0c10141202090e040604c0810101200090ff807f8f03f80df882fc407e03be306f802f8827c403e03de383bc01bc435e20af002f1873c033c409e208f000f1fe1f700f7103b886dc02dc406e30eb806b8815c412e002e3879c039c40ce21a700a71809c071c418e204700871e00701fb107d881ec06ec60bb003b10ed8836c016c704d800d887ac41d600d630d58055880ac439601963e04b008b1005887cc03cc40e630d98059880cc43a601a63814c024c402621e300e31818c068c4146202301c31e0c3004310418800c07f460fd007d10de882f400f470ee806e88174413a003a30f68076881b4435a015a3f01680e688334409a011a200d187d403d440ea21b500b51c06a03aa20d5102a804a8c02a03ca20e5103280d28f052801288714418a008a30428002887e441f200f2386e402e4407221d900d9181640264403221e900e91f03480d4882a44052039220c9181240224401221f100f11c0e2036220b1101880e88c1a200a22091100880f08f070803088284404203823060802088204400203fc383f801f8437c20be003e18778037840bc209e001e1fc3dc01dc206e10d70057080b861ce00ce102708238003870fb007b081d8436c016c301b00eb0835840ac012c3c02c03cc20e6103300d30c14c004c21c6106300230e086000610fd083e801e861ba00ba101d0876803687c0b40134201a10f50075081a861aa00aa1015087280328702500450802843e401e4303900d9082c8406403a43c1a400a42092100900f10c1c400c421a2105100110e1c200c2102108208000861fc00fc103e086f002f07e03c01dc106e081700270403830f60076081b043580158380b007304198204c008c1803007d041e8207401b41e0b4003410ea0835001506094001410f208390019070d200520809043880188302200420801043f001f03e07801b8105c080e0076041b0302c004c0806043d001d0381a006a04150202801c81832001204110200801f01e0f0007010d8082c000c061d000d0102808240004070f00070081804140004030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcfd05ce4b32613fa095904b18309c1036085b05dd8f9227e9308010f44828cc3d661f730b40879243ce208e104ea827442f4125498b6887922729328f106ba4a5263fea17fe98a4cb9242b8521498f0d85c9a7c9317f10b424b926174a0b630bff8574c53412a498b19877aa6493175506b88f126166a39310b844d12618b217b89224c23542d013849866987bb250931e1b0ffd4c12619da08929024c5ffc2fea17551ec48270a4f13176306b18258c2f2623898fa98224a7b13086b0b1982b2c2f960db50f7a4a62614da089298c4c2bc42f9121898b96858b42c7d2e898f4482e941ad21e690f244aa262ffe171f051f828346d412c898b2d8d22610360bba9244cb3041511388984008287416c61f0b065582e7463421e0315d8826e256130a1d05b185ffc18060a0305614d4262c3216d89284c2fd42e3d39098fd685f2252131747066e4c4262ffe2f510ae14f8263fb222310bfe833724c1315fd066e4e826103a2a09857685f2264130aa10b40488263d120ba50fb987c2c19561e4918d0834945d61200985298224a7fe31e8905d287dac2dd6163306598592c2de63df18f248349419c935f18f44829ac3cd60b33065982dcc14e61f090414830c24de308011e0885a0255e30a1b0f8d4cbc63fd6161b040d8786c148e172710604e3c67d620be29478c30c43b9609330fd94fdc62ffe16430f6887fd4106209f519b8c89042f6523719918879aa7ae317ff0b9a8dd442b85257185b185ffc148631a11c8882f8a7ce31f0b06558c684137126718b19821aa74e308010ee0827043e122cd106184b1c61a960b949a38c20a43c9124718b608794270e31e1b06434a1c610020a1d0b6a83684173a170906558eec62c66097295d8c5a842d7133b18b198242c10713db185da87dd25b6316250fcc4d6c619720ad892d8ccac43e1539b18b19828ca536324b10b844c6c62d021e710f244fac62c661f6a9758c32a4137136b1862185ffa4d630be3065985baa5563093304754cac62c66086b1e58c5ffc2c8617f504e1492c63d120ba504b4859a43c9120b18400833843bc216809b98c200416c216e10b404acc6174a17ff05b4828343fc217090b9a8e4c62ee61f3306654c4c66da20a6a9098c27642f721e39051c4d8c6174a0b790bff4e8c63cd608311918c32cc14e522318b0e87f6410fa09d89a18c20041a661e0b1c3085a02606317ff050687f844da234d10b9a49f46141a2bd09de8c32ac17392bd194908e2846d423dd18bd9829cc2c660cb3065587dac3cd62ae090e8c2e747da3163306554bb46164a0be29b68c2ccc16e526d185d285ffc16d21fe10506820c279a308311668c934416e534d1846589346166608729c68c58cc2f1528d184c18294a61a31e1b046d85f227ea31e1b04ad4bd46166a3751853582ccc11953b5185ce8320c2b8533519ac085f2246a309890bd285d8c11b61f7b0f2385c9c472217c9040e821a42dda1e1506298224a54a31f7b0f0a4c94678a21e149128c7c2c48c13c518f528224a58a30c1d1f88823d248a316d304494e146131217a50bb185bb410d208930f0a8349c10360b7a95c8c786c3c8d33918b768224a47231e470b938f004183935918b0e85d1c2c4e0cdd18c8c798c2f7a0d629f48c786c2c752e918f4482e9419ca0aa90f044aa4610021e8905d285a043c921ea10f34820c2712308010f4482a442d2217d09f88ca1843c0d2f118f4482d8c17c61f6b0b75858cc19661fab0b7985a0c4a2316510f244e4462d560b3306754c44665c217a49088c349c7c23081b05234b8463c3215f89b08c3004148e3c41040d858441a2220609e08c287416c617ff05198df8471412811850e82d8c2ffe1f7314908df862c660c03050189c0257c3161d041e828f41ac53de1859285ae25bc30ba50bff8e504138633a10532823ac15d609330f998222c2e162d809570ce5047f4132e18b788269418d13ce184008d0043d1134e185d28287416c617ff0bd9829cc2c660cb3048587c2c19561f6b0f358e50478c2326106ce8278c7cc20a651e604c58610021f611ec04f98610721ed10bff8590c13713a618fda836d254c308391f004c9862ffe164319d04f18610021f010b4b8fe8248c3083904dc4e18619320ad89430c286c2c8d3061840d881863fd61f409fd0c287416c633a105018c6847a820be299d0c2e94143a0b630bff85b0c13860c0314d0c774c17c531a1850e82d8c2ffe0a0310104da8610021e8905d28b4842d0208d10fb0820c46d820d690f244e286174a0a1d05b185ffc14660d330459858cc16660cb30435833ac3d5634209690c7a2413c22ac11b608792252430ba5050e82d8c2ffe1f73067985bcc2c660b330659821ac2d5616eb1a10ce50417c61dd31ea08270c4043084305ce4ff063d121fff0f4f879224f831ed104184ef065e8215d895e0c26242f4a1f69067485f225b83175b046d8206c3c360c270ba38bd041ac53ec18f448ed0416c536c185d2879a415a208309560c2e941ad20c5106184f3062c8609c29660c596c12b6081b0f0d8349c3c8e20c19e00820727e831f23066e4bd062c3a0bfd04fe83372768315e30f244ad063d120b63052482f8a7a830ba50bff8774c110615c29ca0c2e942ffe15d305218270a7c8317ff0b2187b4413e92641854485a2413e232418bd887d02448316330be54f1062c3a0a470f238206c3c361feb06a38256c2c760cdd0b44827f4430217d895c0c5cd418621e950f284f60613c2168096c0c20e42d713581840d85d6a4b030b9d0b4087aac63030cb30459486061802161d06ac821f43e823a818b1087f6255030d29060e4ca062bfa17d89140c300412b6163b144085a242c4209d89440c30042c36095b0fa087bc415113701840d87faa4e03086b0b614ec06174a1dc504c28339246030989061d878ec10360d1b0bad8356c2f920af105444f806174a17ff04bc82ae24c030ba5059285ffc14860db89100c79643e813c018bd2890042ec53401940085a02480317d304198224a50030d330599833cc3c91) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x36e51b624bb96150615c29b72cd4a43c6926e586ac87d0275cb161b0b1d8cb962fb21fd9052c8b71259cb0b3305854d39614720abb0f638e49251cb08a30f314c3963c36163b19944fd962f4a1763045287e8c46493b658b1982ccc19560a6b1eb2c570c13860c83167c49596145a163e9cb2c5ddc52cb0c2d047b4c59617f215c10f0c4f9962ebe0c2d0f2f4d996754a0b969332c30b4142d3a658bca82eb43ee9326585238307244cb17a504128dc9258cb0c4305f14d196174a0b630bff87c2c3ed60be3052182c94137137a58f4482e9449620ce50b128349415f21e490b5882fe24b4b0b19066e4e69610021e890b18824c417f13ea58f4482d8c118a0af89352c20e45c493aa5840087a242c621e3106844f2963c1616d89652c2074183a0aed172c4e29610021e890b18824c42bf13f259f0885d6a5e4b37310b844dc9614da0a529392c5e942ec61f7b0b9388c965f8a1e149e92c36ec3f7621249a92c224c134a1e149c92c31e42f720a7d04a1484962df20c849f12c252c19c92e2585b187c2c3ed627449d12c7dac4ce209c29912cdd143ed522258b19824cc2c960a4b0f9283392704b16330bd9820c2604b161d0b1d85d1c7c112fc58fe28224a6f8b0c010688858443e812bc5938c85e92678b086b0ae148f162e4e3dc594c488e425b8b0d190fa04d7162e521e1492e2c26242f4a17630b94820947d8b30490ff64bb161b621f409b62c2d8c2ffe17550f1a87d2c11961633059987dac14d60be306218270a618b093306c54831616661e930f25833926e8b163304c549d1617c63b4585d285ffc14863de091a2c224c2f5a1fec96a2c232c2e693545844f8d2a24a8b08010435829ac3cd616330599832cc14661f730465829cc670932458b50820c2448b1f830bff4f1163c3208049622c2f8c7a822cf89222c7b443fa138458bfa85ffa508b0cf10ae8831a2408b0c590fdc4fe162cb20cdc97c2c26242ce20da906828226414f133858b408c5845d120b350f50820c24b0b08a31ac84e616128e171b067d4c6162c3a09b51342820f419b9368586068357a4d0b161d055a87ef4136932858b1685d7a450b09890ff58586c10361e1b0b2d8291c11b6168917ac830725e0b163d06c14dc167fd217a49382c9f442ffd3b058bff8283448d13305850d828ea460b080105f08d3625a0b0cf90b024d41612161f0b15304e416100217610f7085a02420b165b04ad82d6c10361e1b0b8d8351c1a4e1e4704938b162580b2ca90b404d016100217b30439858cc16660a330f058c9625ff335a915e84dfe6143a17ff10cc85b64415209c3056c877742d7a0b9c92fcc2fec3ff60807040d8786c1a360d4706938791c3c4e2c58957cc2e9412e21e2505024f3e6141a1e5e967cc7e0c173934f98f6e8364a49f30a1d1edc832f4537130f9840087a24558208290b4082dc43c113b7986758b92256f30c8f0ffe8b5e246f3171b0fa38bd025af30c010b0e82fa42fd20c8f05ec82cb47cf30c3b0b1d878ec4cf3081b0f0d8346c1a4e1e4711c88789c6eb13479850e85ffc2dba28798b2187b0a60f316dd0f61481e6143a0cbd0bcc4bee62f660c730b1987ccc3ed6094b1724833927b7308010b4085e643c66093306054a6e610020a1d0bff85a0414661e330699858cc12660b3304358302c19d61799172485af4138528b986d785de4185d20b98fe485f227e730a1d0bff828cc1a6608b30b1982ccc1966160b0435833ac3d5616d9172482e743bba15c29f1cc200419561eab0b19832cc2f6608b30618829442d012c398400828742ffe35d90618829442d023fd98519834cc116616330599832cc10d60ceb0f558b92476a135d9850e85ffc2f6620a90b198320c77a13ed98b4085b643d820c30936cc5874163627590b8d877f43dfa2cd98fa38337269b30ae10b40493661466163304d94a366143a0b630be18208c2c092f59869485f226eb32789040e49d663fd6161b19788206c3c360c270b9389e24472125598519834cc2c660b3304b9833cc53612e598be4833b4531126598b0582b6274b316330b254a9667f320800992cc5a042d320ad89e2cc5734177d2c598b0e82cb4183a081d13c48c1663dfa1dfd066e4fe66146638890b404de663ee60cf30b1982ccc2c160d331eccc2b645b330801050e82a6470c20b9d1a8485a0243330a1d0bff87df4799136998400828742ffe08e10af085a044de208b30fbe833f419661eab05ce4c266143a0b630bff8300c14061ec2938cc23e43bed3b19840087a24174a0a1d068a82c543e2a09e704eb8287c1aee1e5f046f82da43fc209350fa58232c2c660b330fb9878ac10e61e490418835c42d520c4c900cc7de4115d3fe9847c8573a5fd3093304794dfa612e627e99f688d6a277d30cd10b404afa610020ba505b489ba42c6617b30fa589b4418621735059a87a84138216d11e7049ba63d120a1d0bff828cc3ee60cab0fb5879245c922d690439829cc41520b3306598232c3cd61735059a8270c46d315dd055e82e725ad308010f4489b4418621f51065485a04138216c10b9a8e4c412113a6985d2881a42ffd32698bff8a044782216c311b88da8248d30ba705cb8a1a657a2306998948d6a240d317b30439829cc2c660b3306598882416e61e6b0b8485d943d8535a9850e85ffc11fa177d05ce4c6a610020a1d0bff827a42bd217f70b2187b443d7222a984188f2a650521f0a9654c7d443c9134a9851b8285c57a20aae9454c5ffc2c860d2e9054c5ffc2f660a730b19832cc3ed61e6b18a44cca61802161d05f485fa413b1352997248fac43e9539298b1987dca525316d104184c4a6195616ab0f55858cc16660cb30bd9833cc116636a09114c29b467913c29847c85e92585308f904e74d0a63c1a1e1b05834e0a64ce21f729414c58cc2f6530298b0e85d8c3f460c631be4c224c19ba17270f0d85d1a67931eed0ff648f262ec61feb0b0d8206c3c360ca70b9388022639317ff0ba187ca412a21e0c9b64c296c3f76088506428298c2fe122c9942488e427993) (ReplayFast.packedGroup 6 0x1fff14be878dc62fa0be304768324c56fa1f571dbe822641b7a0d990afa8255c2ea21ffd1aee8fa442fb13b7d979682e9256fb176305318993446ba0b550f0d89cb42e4e304894bec7b541499317d84c482e942f4a0a1d1ede82d541b7a27bd05a982894124a1f57053189cb446ba0aed0f0d8236c3ef61e470b938cb724f7b0b6306b68354c4e5a0b050fab4f6f6174a264d0fab824945a9939bd84f887d02537b168911c8834a446a13ebd850e82d8c19461ebd1e6e8d2f47eba38dd05f18324c5fb934bd85b185834106e2b3d0b518794c154615f50f68830e450da1656959ec26242f4a0b630bb185ffc17c60c9305418bf743d460c4d0fab835b446ba1e1b0fbd8361c3c8e17270ff68224c135a0aa50f0a827142e520d931376825b25fbb1fff0f1b823b42bea17510f688255c6bba1e1b11ae4d776131217a50bb18236c2bb61f7b0f2385c9c11261ea506768c44465bb1e1512e285f2279bb0ba505cb82da45f9a36649c6ec31341ada235d15c8820727ebb17630b2988d743c36172711c88a62446a1235d8b0e85d1c2c4e355d866e8258c187a1e6294aec206c1a8d315d85d685e54183a0a470b238206c14360a070f038f6c244bb17ff10ce8570c7f3a0a1d0bff8b3e416c62af50bff4fe762c3a17ff0541820dc2c1a0a3705d685e544bf2239104da89a143c361dfd14844c67616d21fd090cec28742ffe086b0b19832ac59f13a9d8f3087d02553b17a5050e85ffc1866381d05ce832ac2d561633059982ecc2f66098b06a587d2c10d60ceb0ae18270c174a0b630bff8c47416ca36b119464c47616c636b105f187a4c4839361d8621882324c3b161d0b1d85d1c2c4e3c2d17a08337418c60962920ec2a4c7119381d8bd2825142ffe27cd0ae1821ac18d60a6b0b19824cc1666178b0be5878ac13560b6b0fb587fcc1b160d6b04f582dcc3f062aec9376c85b412461e629576c2e9416c6222d0f9687d5462120a371c36878dc189a254d05268b4b41ada0be3065187d5c16ae1dc510b68798c12461f2306c9826b46c221fec90b6c2624184e162704938206c3c36171b0bad8791c16b61fed054487eb46311386d8fc68feb250db1f5706d18594c40993fad85d2820445d5a33ad13268aeb66a9a1f5699d6c2e9416c60b5704c287d5c1b461e530afa85d443da2352d04ab4bab6143a0b631c56882b4137a0a0505ab8368c3ec60d230f0c85fe2715b0ba50fd28b84416ad20ad93268fcb63c0a1f569796c2c1410ca09049396c298c2be21ecd054482a1c7a5b081b0b2d4b4b63d460a4c9a96c5e94114a0c5911408786c16761ebb0fbd85ee43c2a0a390be288c044261222d941682e5a785b161d194a8bd04127a0d629c16c28b4146d282d85d287f8416d209089fe6c2e945f9b1f8505ab4df3657221fec93e6c2d8c2ffe398d11228f3d41386086b0635858cc1266178b056585f2c3c5609ab0fb587fcc1b160d6b05f1895343c6e082d1da682e5c3eaa0ba5059a830441a461e1905ab87e142ff13b4d85d28a5343eae09250b518b5363c0a354d84c282d5a4a9b0cd5055182932529b0b630faa878d44c9a1e531d3082bd24c9b0bbd0526822643c6e0a630af882a242cb6081b04dd82eec2df20a849026c5e94143a0b6304de82a8c12a616b90f1b8255c2be208a505448fd444e49398d8bff82a0c2ffe22451e7a8270c18d6093305a582e545119328d85f182a0c3ca20b950fe8833d43c69388d85fc82d5a511b1f550f1a4c23611da0af49046c2a0c17c53f0d867582f8a5e1b16c30435829ac3cd616330599832cc14661f730465829cc62c217351886c20045d12254504e0830c26c1b17ff0fb5833ac2c660b330fa5821ac2d56340d91ba8270a481b17ff0519834cc2c660b3304358ede42b8537f5867587aac61a93bf58fa58232c79ea16330599832ac3ed60a6b186a4e7d62ffe0a33177a834ca43eb1f5505ce4fbd61b2a2448977ac58cc1666086b0675883d255eb16ab197ac2ccc19d62c649e7ac5ffc3e9608cb0b1982ccc3ed60a6b107acb92413853f75846085a025eeb0c4305a94ddd67ea20a8893bac7e0c1886337495bac5db43c91337593ea82f8a46eb0a1d0b9a88da41669357585ce85e0c17c53975840087a24174a0a1d05b185ffc16d21fe1151a895142b8609c318da89cd42c660a330625832ac3ed626e90b40836244b6a15dd143882e74166a1783046582f8c3e4a20c492dac200460620aa115984c6d6143a3cb50b9a82cd42bba0abd14388a4d4587222b58b198b1c2796b1f4b04658332c2c660b330f99828cc4dd208730bb98dcd661f20c30939ac7a24176617b304b987d2c18621f090b9a820a42cea1e50949ac2004143a0a33065585a04173a0b710aee8acc2546b3a710b9a87d2c11961633059989ba410e62ac0941ac58cc16660cab0fb5829ac51a937d58bcc834124fab0a1d0bff87dac19d616330599821ac2d563b5092eac26242c3a17ff0ba185bb43f522725051c8e4924dab0c790fdc831843ba132d585ce85e0c13853cd5860082e6c18763a8105384e3565c9228d584e18c356143a0b630bff8310c588937558f2285e924eab1e9905ce4ed562cc21f4095aac262458aa17c90bad82b6c1036171b05238229c183a081d12f285d8a5cab0bad0f2a826324cab161d1fca85d8a54ab098906138de5466a13c558fa98598a58ab0c010b0d8256c1512168906788c90240ab165106184fe5618460a230f314de561312162704938786c2e361e4705ad820742f520a8892cac300446a21e1b0fcd8256c2c7617470b44829c42c423294954acbb9417c5329597a087f62452b0c0104c48326c1736165b0f9d8291c184e0a890b4483074103a17a9114285f243eb608db050d8786c104e3a15059c8588414e21f41144082a3413e216630f314e85618020821053882eb416a13c1584c485e942f8a37e50b9c822ec14361e5b0b238bf96550216889bf2c26243c520b290b44830745722095a9ef2c25142f492de596f0899c46a0925e58bd682a3411261f530f31487962eaa))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8d315284f3ae14fe089f043f8285c4e0a0aae9475c5f04156616b30b19824cc3ee61fb315e54edae143a3fd90bff4cdae18021f411c2189fca5ad71e890fb9878ac3c92176d0b264c5ae3fd62ee3060d4f9ae100239050b40830642db13a6b96f985e945e560db10b448596c3cb6095b05ad8206c14361e1b0b8d85e1c1a8e0d270b6d82a9c3ef60b070f238249c3c2a2353195585d8c2fc6350b05d18c18c5f860c6d1d55c5ffc2e861e0c9955c58742ec6089305368e2ac61560cdc9c55c2c8c57c20a529855ce38c10c62fc318e44bcae2ec6268b119585f8c6a160ba3172948cae609633cb1c15829b47255252b98c88587272573a2b04f88d84413fa214b0ff68346c188e1eec9d15c30043e82322b8ff582c6c1036171b061d8309c7be5382b8bb1885cc11260bb106938f4b42d1137cb85d2836142f0a086e95e5cba24186133cb860085d8c1512165b04ad82d6c10361e1b0b8d87fac2e0e0a870bc38349c3c8e09270fa08224c14da1fed0f768218c41961e630b9182c32419708630bea85b325e9717a504fe8852c1a360d5b047d8789c2d120a890f0a8258c196217051d258283a42970c01048d878ec3e820d590bec4e92e174a1e2704b18358c1946092304078edf4130a368b0bc54c12e2c3a0cdd1a398351c168e17470fa3829b410360a1b0f0d85c6c2cb60a470fc38236c1636168919f182a225d1738d104c54da2e6e8a17f89345c58742f3a350b1a3982c8c14da248b11098798a491734f315f08294c47920ca7055385a9c10360a1b0f0d85d6c3f8e1e5b19718f3cc2d11350b84c485e942ec617e312898234c3ea61e150fbd833ec3c36171b04ad8251c2d120d290ff64d02e3c36240b8b1d85d1c55e5280b8f0a8c02e16f61f7b040d8786c1a8e3af293f9c7fac1636081b0b8d830ec7be71f471d594b7ce3ffe35b305d887efa73e73de30bec4a7ce1416084b1bea487ce3d120873067989e4a6de70b63197985ffa75e7163b1579c589c756532f386998cbd473e93cf385448c48c2cc534f386008309c124e081b0b8d87fac3f8e0b5b0fa082a2413e21ef10b314cdce12c61e27068d878ec2fb135738f7e8258c1afa0c27040d8231a42e7161d0bb18224c68e60d270b9385e7410361e1b0ee38961258e7171b04934d1ce1802176304498349c164e1727040d8286c3c36165b04138586c5102235d05448e6f42cc535b38b44896ce2cb60d5b05ad8206c1a36171b06a3878ec124e3ab38b0e8bd04785a09630bec879f419b934b385108355249670b230efe8358a5167167d0b5a4c2ce2c3a17630bff85d0c2e72093904298bc125667340d0ae14ccce1312161d0bff85d0c14da0b2918998bc141271313384c485e942ec60a6d05948224c2e721ea50b1c4c8ce10aa1f409119c59b42f193c338f4482d8c2ffe26d304e1821ac2c661f730fb5877ac3c922e1305f14ef4e2f4a0b630bff87dec3c8e30630f0a87fb419260a2506b689b4c138635e31c78821aa4da70b6313ba85ffa55a717fd13044cb4e2ec61e470b938ce443fd934d38bb18596c3d0e0a47061385a243fda21530f314dd4e2f26096c93a9c30043de21661043c8369246a717630b2d8256c5982081b0f0d85b4c1a4e3dc490a9c5e4c151a096c9729c262460a61e1b1831834a43f5a16890f2d82d6c1436171b05e38249c51c9305384ad85f1c2c4e168915718798a4f271e49174485b443fa1339384c485e947d261e1b04ad82a24175217a90f0a8e6143fd93e9384c485e943ef61e470f0a821a43fd9329384c485e9470a223130f0d8256c58aa0a8905d4878542ef60cfb050d85c6c130e094704b687fb2462717a50bb187dec2e4e35249289c262446ba20a30f0d85a241a5230629709c2e942e4a23e29309c5d8c11260d27177182c9a4427098906138589c124e081b0f0d85c6c3fd6175b0bc38791c16b616890544834a467c7312319e448f8e3eda0b529ef1c30042cc208089af1c5ffc13860b531524821aa63c70aed056687c343fd92ee3840d8286c148e1f8719e44ab8e176208a29971c5a241512098914918a20269c70c330bd24938e1a5a1fbe9c71c5d8c2fc622289871c5c643e8120e38bb18236c3ef6172716b18224a76c70c0104c4858841b6230d118124b58e131217a5057882a942f9209290f0a4858e474636631e5182a226cc70c0104c48598419e217c90694824a460c61e1b0b1d85d1c50c72f410bec4c18e2f4a17630fbd8791c2e4e1e15122887fb25747081b06a38bd0247470c010b0e8e10c12c61e63061e827f45e82332306a387d0410361dc711514ea8e2d12312305444ca8e13fa09629151c5ec411453ca38b2d82d6c1036171b06a38249c5e8209629051c58742cb60b5b040d85c6c1a8e09271aae4cc8e2c3a1feb058d8206c2e360c270fa38d57252470af112214c48e1802098904f88b10a5c470c0104c485e942ec628c30b068cf0c3e820cf104f885f241a5209290ff6878547f8716d30f764bf0e16b626c30b8d87bf4124e096299e1c26242f4a17630b4482a242f620db10be482ea42f521e150ff68db0e18a6096c9361c58742cb60b5b040d85c6c1a8e0927066e877f412c538c38668857d25187098910828a6f24187161d0ff582c6c1036171b061387d1c60b2096291a1c589c46ba1efd04b14d50e174a162506dc4e50e18020989069385c9c114e081b0f0d85c6c2cb6161b056d85a2415122c438fa085bc448870db10be44e10e18020c270f138249c10360d1b0b8d87fac1a8e1e3b05ad87d04652a16210b444d60e720a0ad892c1c33443de93983934182622530717b1062a834642d120d2115788796a4d071feb0b0d8206c3c36165b046d85a2415120bb10b7885f22510708010f4487ffc2c621e310498834c418920857069b85cdc196e09b70f0082e243f122a9d0beb8b80c7bca36029701c30b4146d36038bd2830cc143a17ff112e8270c10d60c6b0535858cc12660b33048587c2c2f1617cb0f1587cac195609ab05b587dac3bd609eb05b982e74167a3ebd1e6e8287416c6) (ReplayFast.packedGroup 6 0x331b1bba4fbde12b60a88977bc20dc146e161d05d689ddc3c36161b04ad85d1c2c4e3591162a88f1c19ba2f410b918258c1746261293bbc26242f4a08db0f2387fb41ada31771ea08f2c443ca387704ab4c5de131217a50435829ac2c660b33056585f2c11960db51f20878d412ae17551c3bc7de43c6e327b1504481de143a17ff0fee8577417ba15c30635824cc1b1617f905ab4b6de13120d6119f3829ac16660b7304658f85c172e1f111be285f5c3fd6161b0b9a82cd410361e1b0b4a87a542cb61f0705238236c146e083705d687fb42eaa1e37057685f241762098d06a682222726f0ba50bff8574c3ba60a6504b285d9411ca2e491dd387dac11d60aeb0604858cc12661f3304d982ecc2f661f4b060587e2c3f9608ab04e58d75c1ac21f1115c085f5a6baf17a5196b82844106217510f688595c12ae1799047c8d4b4140a1f56996bc30d450ae1e351c6b8786c66ce35909c6bc5ffc2e8608db05838791c2e4e16a715ab8ed5e2f6a1e0c95abc26242f4a17630fff820dc1b6a0a370baa82eb451ce1e37047687fb4478e23eb1f20833b415da0957044985f243ef2172311098aeea50af0a1d05ee8dcea40af0ca31f964fe5e412e35170f0d858ec2e8e162718cb4ce5e3fba15dd05ee8570c18d6093306c587fe416ad31978bd28eacc7d2f08f90b2b4ba5e1802161d0b0d858ec3ff61747066e89a142bfa1eb505ea825f43e82092105ec4825e18020d61198b85f5c2e2209111e8b87d02662f25171be28f45e2c361e1b1a8bca59c146d251785d282e5c7c2e2617108bc5d94774d3e1785d28242416ca0b08930bc5ffc12e60b730bb9858cc16661f330655829ac19962b32940bc2624714e1762900bc7c4444cd3fe78b0e8b69c163620c30b8d8318c59b133e78bff8270c2b863d410641820dc2c1a17d71b068310c56813ee78600826245f86234310618786c15121689046d82ec42f6224e78be4833c43e8128e78b0e87fac1636081b0b8d8309c3e8e0cdd12958cd9e1246373a91b3c2f543e813d6796d385a2415120bb11a634e59e524e0d6294b3c26242ec608db0f2385c9c4722081d0bd687eb4614d326796d38899e1312210512fc8c69c2d120a890f0d8236c3c8e2391040e834a42f5217c89dd3c2e9411ca2e490fb58eec46cc92da79cd3830026b4f081d06368a822734f1e11058887d02634f17470b138ac9a7d4f0cdd1753c26242ec60d470ba38206c3c360a47046d85c9c4722081d1c53c31b410da30a799c885f22414f16990b404fc9e3d460b9c9793c30641432168104cc82e72564f161d149388d0c7a4f0d630f5a826d42cfa1e3d066e4a49e60b2161c9893c200411c215e10b404b89e2c3a1763063187e8c544f0cdd05918224a444f0ba505b48bc92584f0c010b0e825643cb22827987183372604f2a5511a88786c12b6168915aa89652778f15c304e182a0c4da523c79320830027b8f3b7b0f0a4b71e4baa1fec9ae3c2bbc4b8f21c704004e71e115217c894e3c7c8411420d0490e3cc5943bf13ec78b0e858ec2e8e30251e0d89692558f08011ac18e4142d323ed89663c2d54149934c78600826242f622c550fa085f243cc2175b055a8206c191a326495a3c5d8c12da3ec491a3c2a0c1b253d4784c485e942ec6384711fd8d5ec2f92175b0fad82b6c10360a1b0b8d82dec148e1f870453878543d4a3b7b11a24e11e1312161d0bb185ffc2e862f070bd482ea41b523287187d87fb4148e1647040d8286c1a760abb0f63831ec147217b90612831e414fa17e304a14ca1e2f4a161d0bb185ffc2e861e15194982dec2fc6081b069d8d3925e0f0c0104c485e942ffe17430be485d6c3eb60cdb040d8286c1a360c3b05bd87a1c148e099b062d85aec12f61f8704e385cec14722ffb0f0a822943d4a0809043089d4c7836094297fdc5e942ec60ae51cbd8ec6c70921fec91fdc5d8c63f62c55117d8786c18a60a7b06124c7ee131217c90bad87d6c10360a1b043d8291c3f0e34fa917dc26242f5237cd162a4d3ee2ec60c250bf185eb4679130fb8bb18314c72f60c2505c385c6c2cf53b7b9fe185d8a56f70b3906124cdee2d4a25d50f0a8e5ec3fd9357b994985eb46725397b9b6185d8a52f7161d0bce830f4106a16b4973dc852c19b9367b86008c2cc1a720c2105a84c9ee13120949184d4f1ee10623f750fe84d1ee3ed616330bd987f4250f70801050e82d8c3dd21de90f078203c5e761df895ddc58742ec6252b0f31833746db62be11b7588994112531bb8b448796c12b60a1b0f0d85b6c3c8e25c50f944caee62c22928915dc5db42eaa0af4965dc2004143a09e90ef48203c141e0a051745857e25e77322505f14dcee116e0b571cd28c8945681333b8b068b0ec1a8e0b470ba387d1c10360a1b0f0d85c6c2cb60b7b0f438291c3f0e08db058d85a245c460a88961dc5e947eb6165b0f2d8256c1ab60b5b17e18206c14361e1b068d85c6c2f0e0d270b6d85bec3ef61e4704038249c6db61e1511cd836c479b536db84c485e942ec61729041288e243fd93cdb84c485d8c1a5209290ff68c18c3ea627eb1c714fd6e1312161d0b4482a241b620d2905d8824a44d160cdd0f7e8d96c10360afb05fd8309c1aaa28b304b14d96e180217630ff585d6c2f0e31230fa0859843cc23f9b0ff687bb419a61f531ab94fe6e2c8e1e47050d8786c2df61ffb06aa85ad247370c010bd2858742ec60ae504698224c49660cdd1295859f43dfa17230bc985ad469661f28914dc28747cd635831c82826642db20a1905ce4c26e13123a6b04948d6ca5e3717ff05958a0d42e553b1b936a830025637326906d74cc6e1a0e0b07040d8786c3fd6175b04ad8a46e62461688988dc2d8c2ffe0be312b88e8926c372e890fe84986e1a4e3943040d827c44437165b05444f06e2cb23280960dc2004143a0b630bff82c542e2a0a1f04ef85f7c58ca0af493f5c587410c634f31f758337247d70d470ba387d1c10361e1b0b8d8596c11b60b1b1d514fbae1646248b0f314dbae2f4a176304ad8828c3c36)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1680a7a0c2e9411ca2e490fb585bac2c660cb30bd987d2c2de60c31059a8594414a22a90aea0cc02c3c360d870f2393902aa8317a505b185d8c2ffe1f03054182f8c2ca6272519b78224c15ca09ed0b918294a9c830c0104c48df148702327b05448cf0c49cd6a418ff582c6c1036171b061387d1cfd017c418bff9c1045d121f730679858cc16661f4b043585aac56656841861387d1cc2017041959f820c2a08309890bb182eb47cbd7f81840085cd4166a09c112245de06419e162d051b59e06b70217fea3c0c5ffc97025b819b798220c48194b8190589ce06100217351f7a82cd287031f2d12d95f60610020a1d0b9a82cd43d2a09953e40596062ffe240d054182d8c2ffe0d331db58e7d4166617831f865fa06145a5e8197a08bd7add030a1d05b185ffc3e9608cb1e7a858cc16660cab0fb5829ac2b860c8305418d5d2f90308d526405720613ea6c818fb682f8a99031f5512c05d20616c617ff0be587dac17c61f6d0621827d29103161d0bad8236c10361e1b061d85d1c5e8232950bec82c647f096701996985f228e0308010f4482e942ffe1fff0f808220419220a910b48826442c9209a7043382b9c2bce0917058b8225c3d2e1601068082de49c01610197a08837a820317a5067687a942f461ed2a700c2e942eb2323f115f9a80411ca347b17245a806c8027c01310082cb42fcd6201943f8e8fc174d7c018bd2881fc128a287f05d38bf7cf00164018bd29100611f21666bc00c300413120ba50bd285d8c645627af18058f57c4b66327b0f0d85a24151217c9171782cec19761ebb053d8361c3c8e172711a88c48c17520cf10bd487d9c16ce1e170f0a87d043fda09850629830946786162104108224c42c61775059c85d4c194616390baa8a9fc5f0a0c650fe885ecc14e61633065985f2c19561f6b0f358c3543de92a7f8bff85e2c3f1616330499821ac155608eb146a4a1fe2ffe38bf1368481fe2f4a17e71a5f830cc128a36bf11df8cefe633a0ba491dfc2e9c142232af06d98205c737f0b3305358ff7a637f161d174b85ff41a7a09b49b5fce2fc2ffd26bf8f0d88d441292339f1e7748afe2ffe0d611f1f892fa697f17ff125fce244717f17b30539858cc19660cab0fb5879ac51a9273f85418ccbc17c52b3f8bff85ecc10e60a731054858cc16660cb306558232c3cd6340c9f1fcb9243ed616330bd98e242747f162d050b4a8fe4cca17e6991fc5ffc14d21fd10bd9829cc2c660cb3065587dac3cd638d49fefcef1c2ffd2fdf9e008349c2e4e08a7040d8786c2e36165b056d85a244e5e0a169cefcc77c2f4929df939785a2263bf0d4511334877e2c661f6b17244bb7e2f6608730539858cc16660cb306558782c3cd637f89a6fc307449bf2817040e4e37e3c1635091a184c37e79de17c8906fc258c7ebf3b5f06b14bd7e12c6375f9aaf8358a4ebf0bb112734ed7e2c3a17630bd18218c544d3d5f8b0d8df144815355f8b0e85d8c3e461723066e82e8c11253e5f8ff682bb419da17c904498971464bf172314684897e2c3a17470b138258c1ac608631fa04a17e3d120ba5065585aac2c660b330b25833cc49623df099cfc26242f4a25f918d38786c3ef608470f2388e44103a172906768f71a6d3f17c50f0a49a7e763617c5051c4aa7e11422078994fc82343d85229f86138789c10360d1b06a38b07a713f0a1d0bff829ac2fd61ec317098320c3e7a0b9c9d8fc206c18760afb05fd87f642d6a0d1906aa4947e3d121f730ef98792412e209a89f0fc5e942ec6300b0f0a8209411260d2715d785c9a783f2111060e4b07e3c76341f97a08807c652a281f961385f62603f17230f474807e184e2ba313f74bfbe2c76372e9bf7c26142cdd27ef860085e942c3a176306138789c10360d1b0f3d8351c1a4e1e3b044985f643fb208250f0a8369455df0a590b2c8a09a45df3cf90bff4f3be478a17629677c7be419f134ef84c485e942ffe1743046d87aec2b8e17c904a185a943f713b6f8b9185eb43d19336f9f3785e9246df0c2704938206c2e361feb0bad82d6c7545316f930d8f00242df0b710bcc4f9be4f9e16a513924d9be2c3a0cdd17a08596466e5326f868d878ea44df0ad91a3789d5258df17a90f764d1be10020ad91a848829a50df17ff0fb9898bc2c660c8319e24debe58e60d6293d7c5d6c11b62baf840d8786c7e5d23af840087a24143a17ff058a85c5413ae0c4304e1821ac2c661f730be5879243eda0af49957c583444cd22af8f0d859c47ded2caf840087a243ee20ca91e3d4a2be2f4a1dcf0bbc832ba7e5f0c3b06138dcbe2e8e3ab29397c262458aa0bb10be44ccbe2ffe0a731aec832cc2f061e6b04e14e4be3ef217a49497c20046b0639051922821625c5f25b31c6782a224c5f0a1d0bff87dcc19e616330599821ac2d5632d49217c5b442be9382f8fbc87852505f0b690f044c0be174a09250f024ff3e114a088497e7c256c3ff63d6693e7c26242ec608db0f2385c9c2f9229890ff64d73e2cb61e5b040d8286c2e0e08870b8682e325d9f1feb06b189b3e10360c269d67c5cac3f992acf85d28f5043b8a0c6b18628d33e143a374f0afc4e33e13120af1186889872419f0ba50bff82de4569d374f8bee82fe24e9f244f16a74ed3e422e0ba495a7c5e942eb20c3312278d53a5a9f3c8f14414d53e174a17a510a785d947d2e288290a7c5e947d2e0ba51441825945c921f6b0b1982d5c2fe6098b1a27c78647149244f850e85ffc3c3a0add0bac8a5247f2e393716db8983c2fae160d041b8d764190615c30435829ac2c660b33040585e2c1b660b731e6e830241422230f16478f23e7d2e17a49647c2e944b6616890544828dc7dce17b106518cdac3de21f571dbe878142c4a17989187c2e942f4a0b65041885d443da209570fbc8d4b457593e0f8bff8590c3da20db89307c2e94143a17ff061a8e03c2cca33971fe68ffdc172d380f900782e5c601f1fe1128b4803e40ee3ff78bff8bbdc2f6a0c830ae1829ac166608cb0f1a85ffc2e8617550f06878dc160e) (ReplayFast.packedGroup 6 0x25d5064982a0c178a0dad22e08a1146bba162906c9908843e820cb10491831546b9d44f18b2887f443da2172f1f638786c11b60b3b0f5d8791c2b8e5970b7b8d0e442e5e77718f44826242f4a3ec70f0d8236c16761ebb0fbd8791c2b8e59710f24822a42da217c90b7a85f141ada1e150f528cdbab2e309890bd287f242ca217c904ba85a94135a2dc6af38da9c43cbe1fe11942835daace31ecf0bac96ec4139a4a713538c30d47cc94a718f2f824d411960b33041687cb410e620551d8c531c6131217a505b185d8c2ffe08db0fbd85c9cef620be3064982a0c11261e750f52826b4faa21e14bbd8c2d8c2ca61f6319b7835b458355bb18bff90d445c926eb122d8821cc14e679310599832cc188617ab0f3585bf4138545b18f44820c4186216d10b28879243ee6163306d5821ac2dfa7e50b758c2d8c186a56312b2887dcc11e61633049985ecc2ce617f304c587d2c2b961fcb061887864126a0d3521c88594416fa172f27988b06c17c60d6d05b68594c11be336f0f0d9bcc644be175ea798c2d8c2ffe17430541904443cea09ad04c985d7c9a6215cd046f8897c3c360b070f0688e429a6309b10402859baaa6309110b8887d028a63163306d55e4c616c617ff0bd9821cc14e616330599832cc3ed617ab0f3582f8c2dfa2ee4ab18c2e942eca7230a318c291c3c8e081b0f0d9d88294635cc11be25c8c62f4a0b630bff85d0c86a24dd105f18324c15066dd106bb9dd443c1a77d1041885d443da2172f0f6787de47abe1e1b14b38d774af8177d18bd285ecc3f661633049985f2c3b9643910f3a85cbc135a1f7911c8977463c363d5eb6e8de74417494dd185d282d8c3ec674d12ce89e7463f0a166eace8c7a242f4a17ff0ba1835dc89a2775111d7879243c1a0b7d047989d64126637c50fe58b06c87220d6d05b685cbc3d9e2cc112448237c2ef24881148d5d3462da2083114149d20289a31fff0b28830c42f6608730b1982ccc2f9608cb0b958b06c126a0b6d05e65dd46174a0d0705838206c3c361feb0bad8256c6f8a32e31bf787bba86a373e10f445f54665a617c50be45b5462f460892a6a8c2d8c17c62c1b0b2982db41ada08df19b78986c47d61e1b0b138fd7c46857e5185b185ffc2b8623af10465d94679de2350ab28c7a24dbc21e8905d282d8c2f661fb30639858cc12661f330be587dac3b96094b1724981443c92165104ba828a41b5a0ce505f18354c583560518f4482e9416c617ff0b689d2042dea0a830f54879d413260ce4adc8c2ba4d72326d9193352e4610361e1b0bad98e4612b64e20a1c8c5ffc3da216430f7a5b64610021e890418830c414a2165116025e64610021e89050e85ffc3ffe08a105cc85e6414220dbd0fc183304118216c30fe885b443c92162904d6821d415ea0d0d06b6823b43fda2d2d11578791a99231e891b608944418616491bf8885b6289231feb0b0d82c6c10361e1b0b8d8309c2e4e1f473d885fc4610020a1d06188ab1c4536292f0f608787412317b1194938830c1ac6355f1daf95f02a6231fff0f078287c9ac21e9eae88c2004174a0a1d0bff998441a2a0b15050f85cd43e9616330fb58b92416f24e10a088c2d8c2ffe0a830b49879d29c230b630bff92d84621166118400828743ffe73610b74827a43bd20c67062b8243c2e1e0b8f0fc78293c1a9e2bc505d285e947bca0c332af091f84e0231f850407540462f4a0c5904528785416f61f7b040d8786c1a8e163b1de051f862f4a17ff0ba185edc15d24060b9f0c7dac2dd61633065985ecc2de66de18618820c4ebc3165112a4557862f4a5ee10bdb82ba43e5a3d5f0f0d8236c3ef60d870f239ad849c815ee185d282da42ffe17430f47828b4d1c22bc126609ab862e8e162717a08358c44be09630f9185c8c1b1e0ca318148283c2ee217091dbe9638671a20972b470c5d6c11b60adb040d8786c2e360c270ba38229cfd014f6184b285d945c921f6b0b19825ac1a46287ab5b0d73043d1d4b619b0e8f3d2e6c31fff26b085cdc3d3e64c0beb0ce6c410d55d618b2d82b6c9c414d6185d285e942ffe5aa105a285b9c19ae16d706878587c2d3e0b9f062f82de4ccc26e61847c82b3a9cc30c3104188294477d1666185d2921843fc20b69393085d94dd41726184009f6043e9608cb0665858cc16661f330519821cc2ee626d1061885c2414a23208a430c5e943cee0ae90f2294e8280c31f2d1eaf8786c11b61f7b05838361c3c8e4e41058d85c6c3e8e2f410f0689d62a74365a10f968f57c3c3608db0fbd8361c3c8e46a127205968678020d270b938229c10361e1b0b8d8596c2c360adb1be293884113d6ea1850e85ffcfb021f4b1db28232a8d435cc1044f5ea8642923c00ad50c20043d1264c10518858c43c62093106d38215c15ae15d7069b832dc136e1e01058082e243f127f21060494286174a17ff05bc8c03afe4317a505cb82ba43c8a77811be287fac2c36081b0f0d8341c2e4e3c010bff85d0c146e162d2a60574862f4a17630bd68c2cc11260ae50669831e2f24316330565564862bf234cf0f0c5248618022aef0b0e5448614b21f40b090c5ffc2e8617b9063c8596412854e218b168a77aec430d4706938589cfd01462184c485e942ec60ac50b6287852e4430a2d063f548862e1278210f845088618020989054485a246786275eba10c28b42cfd5421bc1085d9ac8430a2d0b0b5108618b23fcebc10c20043d1216b10f588c6c2e04317ad0b9185e32c0430a2d04c750086145a1636bfe0c5d1c5e82225eb7e0cf57c645627af2ea055f06131217a5046d82cec3d761f7b06c38211c3c8e15c722e0937042f926dc18b52897529b8309890bd2825242f8a3dc6a2e0c5e942ec6336f0ff685f8c3d4a369f04b6587063d12098905b185d8c2ffe0ccd0b6682bb419da0ca30be48224c3f920c930f2494b0617c60c4311f150b062f460ced0466573062c3621493520533063c3674c18583953063c1a2966b260c2004174a17ff05bc9960462c24f4137409f1042e6a0b3504ca9bd063d42)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x174736d45b766180209890bd28350416820b310b9887b242d6e0bb7061b85e5c2c1a0d45108282222bdb30d45108287c443ffa53e90b4498fa43c361e470b9388e44103a278905138286c2f360a70ae6cc7ff419696cd986a289954184e1627040d8786c3fd61e4716d38307418da2a54a86cc2004143a17ff242c9c66418620831212c85b4419a2509910cc9b5643f0630d505ce8fce414d6168105998782c6a116d59840085ffc138639f5053585a0416661ec11e525a566157616bb040d8286c148e1f5b05938d37abcb30d450f8887ff4c7d20a2f0bd2823e4782a2a5506b19746411461e1b0be3589661a8a6b90a12cc7dac11d60ceb0b19824cc166617f30b058302c1a6616ab10cc9924290b317b310ef8bb7aa0b30d453e4c581662f4a6f990fbb83514402d6f9997538a49cbc317799bdcc85e92af3317a529cc82c3cf733168f0fdb858341a8a1f1115bc54e669b3209770fbb858345d4e29272d8c536662f4a0d450bd298a643e3e160d0b679466411f24620b8ccd3a641061519985bd87dec8333081b0f0d87fac5b4e53e8a74cc7a246d8208d1284c886646f3226f1156087922953317a50f8887de450156299b5c885834f9331f11208c9b2667abe300b13d790e0464561e1b054485a241b0e08470f238b88aa13308010f4485aac3d560b330659833cc11661e49338ccab042d0147198ee78a2bc89215b1984bb87bdc3f6e1f770b0697862c63317a50fff9f46611f2082eae8cc262411b61e47060e8207418da17c9152a85ea41ac60a8904518796c14360bc6a08cc5e9411f21dceaf0cd81a4bdd16e19840099da41439761984c485d8c2fc6086d163787fb2b4330c010bd28587412b6083b0b1d85d1c2c4e2fef11ae82a2419ba0d630fbc824f417b21661340cc7c1416b14819847c82fdae0330815280cc285478020d270b9397fa610361e1b05fd96122efd3161d0bb187c8c2e4637c8bdf4c262411b61e471ad383072e7d308f90b6754fa63ff631a6b1f4c2eb42f2a0c1d04da8a1243c8d4de9912f8786c2e4e16a720749f122f3d3098912fc8c69c3c3608db0f238207419da0aed186f57ba62c1a4ae8b774c5e943ffe090f0fc78293c1a9e0a8f0b06830cc95d32ea736a4901a43c361ffb2ad45f3a62c3a17630b8382a1c1a8e0d2705868337476be0acd05918c12291d3176306b18258c2e462388a074c26242ec60ced05768224c2f921723113259da61a2a0b150b8a87c5412020c9d30d45cda62c3a176338b48358c12c61f230b918337460520d4705a38206c14360a4704138f1543fd971698b0e8309c144e081b050d85c1c1a8e08870b86833743e4616550f465e9a63fd6161b058d8cc8c10361e1b0b8d8309c2e4e1f471faf5b1a6175a3c1f3f405d1a6175a17950f46591a62f4a17630fe982f4c11256869b5708897c2b9a0d8ea834cc8243c116069a354901a62c3632f10f0d8236c2e4e281711c855ea6bb5217a4b3d4c2d8c2ffe0be30fb5858cc2f66086b06188bc442b8543a98bca8c61462b95da985228cb8adb53161d23548ab4cab530c010b0e826d43d6a1f95042a926a646ce0cdcb8d4ce38c2f9151a98bb887732c3534aa93d548ba2411e609330fe585e943ef27a48b354d29241abd46a9aa9883002f55317a53f2487de42e5d4aa985d29df24fa520b692a14992a42c1a2ea736a48786c524e6548b254c797c1a6a1f4b04658f3d42c660b330fb987dac10e608310f4482d8c2ffe0c430b6882f8c3c920c930fe49af245e82175f0ba382eb43c366fc8be94d54a41aed5d2996d3858342c361e1b36a4554a6174a66290472835a45d121f730b79858cc19661f4b043585bac1a6a1e5f35c885834fca20d5eb314d50a4d452160d136c8b69ad4531e5f069a87d2c11963cf50b1982ccc3ee61f6b0439990a410615429b4248357ac8531e8905b185ffc188616d105f18792419261fc90baf82eb4bba26fc984c48236cce0177c985be939241abe53490f2f91924d7931e8905d282da4c39209350fa58232c19961633059987ccc3ee608730bb9830c4106216d10f24820a4f3a21f08b0e4c7a24131217630ae685d7c11be0bad34708897c3c361e470b9387fb41ada0aed067685f2411261fc906499d3443c9208f30b79824cc19661fcb0b758b06ad1936d490f0d9b744be9215cd0baf8897c11bd5f498f44824d411960ccb059987ccc10e61773061887c2410526f311d8c54d261802160d36a48786c2c365530b6a4c236c3c8e1727126f88e42ca93162711a18358c82920d27040d8291c183a0bad0baf505266abe175ebf24d0e443da238250be553926174a17b5252482da48c935a4906bb5e9268722172ead24cdf14b982175ea524da1242f4a08f90f6758926135a1feca124c28b42ebd7c498bb18791c2e4e2344a624c786ce8931ffb2c2455126174a0b6306728ffc45da1584998df8c092d093567106b0979c4bf121e5f0ff09bf041aed5f89861a87b3c9a1273891724823ac2dd60933065987f2c2de66f70b9c4c5ffcfd12172f0f688590c872217cb0fe5828ac2c6609330659836ac10d60d0b06458270c10721eb9046c85bf2fd1344913d44823ac2dd60933065987f2c2de67770bd44db4242f961fcb0415858cc12660b330bd982cac1b56086b0479834acb11217e10b7e913c4fca158898f44826241aee39df3d848786c11b60b3b0f5d8791c2b8e59710f24822a4667617c8bd84c256c46860a890651859c43ffe175f0fe688f1c149a08deb684cd02c98e14d0985b185ffc2b961dcb05e5858cc12661f330fb985f2c3ed61fb305d5831ac2be615eb21c88b9242e5e44912904835dc2fc216fd04e18d8742b8552098f448262473be57f10f249f944115216d105be8ccec2dea74810be485db41926175b046d8237c10361e1b130d8897c3d0e0a4715a355fc6174a17ff0fe4859443fa2175132f88786c2e8e162714938358c9aa20923054182f141b5a0d92b2f8c300413120ba50bd282d8c2ffe08db0aed82cec3d761f7b06c38791c2b8e77b10be482f8c2d4a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e490ffa8ab02dccb0ba505b495992eccb1e930672559961802161d0bff91a9490ca0895064a87fd4ab4a1633051987dcc3ed62e4931d282d7cbaf21e1b0ffd9736412be27051cba52196854a17ff3f129b6943fea55a50b19828cc3ee61f6b172498e9472ea0a3f1753975e43c3616273634858fac74b0b630bff9b644bb4b273f10545b696131246a9135f9d122ab4b08010f4485ecc12e60c31041887c242e1208290b6082a8419523ce0af52c25cc16e64ea58b1982ccc3ee6087336c851a96b14a6aa53e9256a96864a17a4b552c5e944e0a2c293a52901a4994942a58bff87fd43da23dd10418532968d523704ba52c5e9411f27e2523549c214e24958a58bd285ffcfa4a27053392823e4e24a0c0d384282d7c4bf231a72b92c786cf2496725aebc8786c3ff645253592c30042c3a0895064a82ad412bd43258fbc87cbafa4b17a52e92c23e43ef21f4ea692c7ff417f61ffb133c8201a8a4b31a71b825e496baf217a5047c8a524e24b3c1114088f744db221dcebf12c2c6c46f22758b712c3004174a17a50b0e85ffc17d217e9042b8343c2c9e0b4f05c0831043f6e0b7928129909456f21f79138287fdac84b78250ff08ade2f04b332915bc858ec186a6b792d22540961ac25fc50ffe99f14af895fc5864782244b48a6b79044d55f167cf215d8b3e2d20642f4947c58fbc91512f78b0af105448b22411094bc5913782872e78b09b50f5a9771412420d3d24d457716180255c50eec825843e8155c58b0e9c714136a1eb50eec82954938b097d066e5c71655a6161ca8e2c21ac14d616330599832ac3c163d98a762c218cf4d176c5840085c84194215f4a362c58cc16660a3306558782c624e3d98a962ca59c3c36161b17e75f3163f4a1604ae62c2e94d98b1f850577533163fd6161b058d8206c3c36171b061385c9c3e8e2f412862c358c5c4e0962a062c5c24b1c21e04afa2c5dcc3e116f4585fc82bba9e8b28d90f02826842f3167458fc2823ba8e8b098905448c9ec93096b458b258792c2c660b33051987dccfa8b0b732910575162c366d458b1d85d1caa897545b23487852aa8b17d9249087f628a8b17a504528d122b28b44210bd25a5163f0a1756a4a2c7e1419dd71458f4188992a28b1fa10fa0585162cc20b58a0a2c2cd4e70221f4af22c2004143a17ff0bfa8efd4a70a4781264082cd2b48b0867342285a3a948b1f2d05d35c9163e5a0b96a922c5ffc908a1f76a122c58b4113d7c4585168227ab88b0a2d0f475b1162c861eb910249511611162ab1172451116145a087ebc22df5842d8558458516829fad08b17b5254252116101a4d60b822c82c414660d330459858cc16660cb30435833ac3d5617ff0bfa9e8e2f70b17a5045283212d70b17a504a28a18ae70b081b04fd54e162ffe17f51dfa93212fb0b45850bff576162f4a1ffd04a28258aeb0b09610f5a556161a8e0cdcb2c2da6142f49458585fa8ff7af30b29272ad456616bd0a3a64b4c2c25145015498585d485f22e30b0c0104c482cc411620bb7274257a163c0e6e859430830729d0b163705d6830b42f2a098d1c3888e42b50b1ffb3c825aa162c4e6c68a542c5ffc101a5d10a942c586c2c761747194a8bd04924217d8a642c5ffc2fea08d5059a592161312176304168b292b10b095906a15a21659de1e04a442c2fd4102d70858bff82834181a0a3ea042cb6646b057f058f8885e9abe0b17a50f228fb1a9e0b09890bb18236c3c8e2bc1065682ab417d96b0584c485d8c195a1ead0bdf830742f2a0a470b238206c14360d470f038c61474c9790585d683074148e081b06a390ea2a20b17a51b1899814bdf20b9f05ff9d8129c0b08a510225d8162f4a72053302c3054142a17e5047c991e4145e7478b902c58742ec65ef904018240c1a060b030b8185c4c112e0cb705278577ce00a680595e0947e42eb570058bd282514e772098905d285e9418661ffd2afc8786c11b61ebb0f2383074103a0c6d06b682da42f921fa90434831e4175e3c111b98928e2abf30c010b0d858ec3ff617d90f5a826d412c23232a8fcc206c2c0e3a65063f5fbe66e620830af7cc26242f4a1763217c832b4155a4af9323c85fb4102a7378a57cc5e942c2a1fe539bc82fb285f317a5267c87f94d8f22bc0a67cc5e942c3a7479373c820542bfa17fd1f535a3e62f4a0ae90f2282a22a1f31f73067985bcc2c660b330659821ac2d5616eb146a59de619561f6b186a5ede63d8216a10b405ade63c365d78a5bcc5834a6f17379a6248791aa6f340692ebc8786c3ff65dd8aebcc5c9cb8f16d7986008587417f6080706038206c1a36171b0ff58351c1ab6093b0fa082a242cc22ad30bec5b9e6bdd240691e008349c2e4e081b0f0d82fec2e8e55a8a53cc2ad417f61ffb040d8786c1a4e5c799e009b522d8f3175b2ff48236ae8f3406933dc551e612c217d8b23cc26242ec60cad055685e3c11fe0aff065f87fb42c1a0a470f238206c3c361feb06a39aee2cf734bb936a48ba9c3c366bb98ffd9b6a2977350190bd25cee62f4a0c332c1c916e43dce1ed7048f87e7c2cbe0977057495e628b7317a50b0e9bae42eba1f5d06cb82edc1b7e15f70b0682ba4d9b16eb98bd29d2e42c1a1f77061b85a3c182e0b5f0f5f82ba4a0b172b984458322c12660cb30b65828ac1b6a2582a65cca0445d1174b98bd2858742ec67739048185c0c152e16b70fce87f8c3d7e1ef7057497962be7308010b408936414217739860085e942c3a4d39044a8325417ce0bd705af82ddc15d26d490f0d87fec3e220ab4a69cc5e9492720ae90bcb87edc3eee17a725ec8af0292736dd93bcc9f8e2a27317a5043c85b942cf17e398600826242f4a6059060b8260416925ed90bd35e8e661aa39f4ad1cc5b4419a23ce0a51cc7b447ee20831311cc36d4f24217b2be1cc58744f120c27040d827ec1a8e0835066e87e541969583984c485e942ec60cad05568345c166e178f056f823fc15fe0cbf067b858341a8a0bed0523906643c8d4bd98bad8236c10361e1b05fd8586cbbb3) (ReplayFast.packedGroup 6 0x3d650bff57336174a0a1d05b185ffc18060a030b7b82de4f08a3730b466c2e942f4a17ff05bc9ec343f6e0b77253a8e41462c217770b0687ddcf29a0c770fbc9193410ee3ec70ffe8c02c64561e1b33ea82cec2e4e5d853586859dc130a0a76bca6c20043d120ba50bff8590c50223dd10f6887f442ca20a510f2497ce41a4a08a116f25193610020ba50bd2822e43ef25b8d0532825945c921f6b047587ff44816300b1915858cc12661e1b33ea8262c3f160b3b0b93976141ac60ca335868248c2cee5b0d0b408330415820805053b56e3613120ba50bd28ff7c10d60c6b0b35858cc12661f330fb98312c3ed609eb04a594a342cee08a523468339410ee3ec70f0d8236c3ef627250f0a8594c2f8a39c70f9251a362f4a09c50f0a87dec3c363ec7043b54a362f4a1ffd12058c8ac3c3667d52ec28358c19460923304682714cb0a3bd30b5287a9413da27ceb046c7a24174a0b630bff833943c4a09250f2482f8c1b5a2346bd86d29d46e615b0d94e382002d61b17a5062c822947eca1fa30631828e47c3e34eeb686cd8c4ea194d0da0a282872ea1b08010f449d8342c621e310524822dc3d6e0b971da78945c2fae3e170b0682dcc737e0836bb06c2e9416c6400d32fa8578c13ee0b6905d29f03414661633366295692f81b0ba5240687cfc2c1a09bf2f529f8d42f6616330fb99b314ac29480d85d29b314af69500d9e5887b447461400d85d28287416c617ff06018280c3bc616f70b6182da410d61e6b0b19832cc14661f7305399b0d4db2217650fc29c3d4621a3d70b2fac2e949dea161f05bb82da483ea176517248fac4ab4941f5b07a82d7c2c1a699504af53bd6174a737505b285d9495ea1e77253a8efd492e94af585d287e1418de78f4b17ac5ffc146608b30b19832cc3e96086b0f558accac9eb229f053197612f1eb6995307a9c3d2d1eb0c8f0b0685a3ae1eb096f0b06835bac1eb0b630bff99604d6ea16330bd9821acdb2215c30b798a1bc150626b0b5bac7dcc3ed663a4b9bac2e94daea0d0f0fdb82da4f0695d75a7628830adaeb0ba50bff931d43cee4a751dfa925d411ca6975a87c8ba2292eb0b630bff9d9d42eee160d0fbb90d44fc6a2e492ed25d9d6143a7f8139c082cd418621f5510e885eca94eb0a330699822cc73ea16330599832cc10d637f4a63ac20043d120ba505b4996d42f6a160d3c1a85e241a3e57b50519858cc176617b304b9830c448e21f08abdac2004a76a087305998232c2e6a4c851d3885a02a76b08010618820c4ff020cd1066585a043e6616c12fa2596d6a36a63d53eea8a0447ba23c1126488aa22a36b1e8905b19e0d43e8a08c50662821243dc6171f395a91ad61a5e28a90f68820c4795209b8b95ac5e94117279350519878cc2c6609330bd9825cc10d60c0b0fc587f2c11560c31041885c2419a20acf0bbc91244143a17ff0fff85d643ffa79d5235499f543c36300b2ec285c9c19463f650b7785dc42c0a08ed0bcc836f42d7a0af5063a85b0af26b17a53f1a821cc16660b730fbc82b3c89225e34bf1ad398410015e358b8487ff48d5279d533ea8c02c3c365d8506b185c9c7eca16ef0bb882a7c2f4608633bf48227ad86b0a6b0f3582ccc19660b7305399cf52f06b1e892ad2858cc3ee61f6b17249df543cd635f106598792414e62928bbeac5ffccef209c2b3eac309c3c4e081b068d8351c3c765544b9eac5c24beaa1f08b1eac347ca622171ebeead56942c660a330fb987dac5c9263a51cba828faf3ab46a91f63567562c3a17631b6d87d4c60c61eed05298218c129a0b75066e87a341a8e081b0f8351b56db8217a4bd6ac366c16761ebb0f2385c9ca5ab17a50bb182eb42e4632d30ff68c18cdf920893066982b944d3d78d5b71294354eaa968d58f0d923562e8e16271cb3543562c3e0d9f042f95d543ced5f558400830c4106216c1190455d56daaa0d1f0ff09a1142e3e2ea72ebc8786c2c4e6c69044f50d563f0a0c6ebeaac58ccbaab17b313e05b5562f4a6e61322a5d55610021e8905d285ffca4aa16310f18824c42bae08b70f5b8780416020b890fc482e5c769e0b79252a85f5c4db246a914a489d3a94ab17ff050694282a4ab0ba5204a8359416ca176527ca827dc2dee0b7734f259156b0aa44558f0d8586cffc958558fbd8791c4722081d282ac26242f4a17633b2888d442da635c4a7cac2e943f0a419505779ee528f2b08f90b175ee561802161d2eca82254192a1ddf34ca8257c9a4a5cd8aecac23bcd32a7e2504b791aa4db4a53e90f0d9e494fa4969958bff82834567e2be9156097912832b0d610b048dcc42dc20b610ff0828cc3c6616330499821ac12562b093a4a9f25412be4d2535925f25612de53e9136c8786ca6c97495850e82d8c2f861fc3041f87cfc3ffa25f93cf487ad4598e0d7ea04ac2e94143a0b630bff928542f861fc3041f827dc16f20b69288a835846e621fe10f1987cfc1266092b29f487ff44bf279e90f0d87ad41afe1e4705aa82134e22b0d6d040e54456529255a50b19828cc3ee6661504df97a94ac2b52210577598565d4e5d790f0d8589cd8d20a7ea50ac2e94143a0b630bff9d79418060a030eef85bdc16f20b692df296054bfca0b3eac0ac5ffc141a16c305358951416663a7116a25ff968d527448aff2c5e94fc4a6da512fc91aa43ef231a72b92836bab7cb17ff06b08dcc43fc20a33059f858cc99f2086b0b5f830342d8575e585d285ffcf1ca0b7705bc9a792b3cb09c137a05a7968dca7e25235485ddca48a2ea72ebc8786c2c4e6c69047b5db965d4e71c52f0c59b965d126d90a372c5e94fc4a7ce50f0d94fa4481617770fbc89c1418ed7ce58bd2975e452921f77326085ddcdb4a44e5847c821daf1cb0ba50bff9c5941ac20b790ff08dcc42dc20b613db29ac943ff61e1b2ebc8a524cb020b5ebdb2df894a6ca1e1b29f48dc1448155365aebc8a5244de2658114579b694147d4d6586008586c2c761ffb0ba38c6fc3e8271c53ac282f62e2cb3631373254596990a1680b0b2c7a242ffe))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xba50bff9fbf42ba60a6504b2823945c921f6b0475833ac2dd61ffd0b19824cc16660cb30b5a826cc2f661ef304358302c3f161fcb0495822ac2c5616f304038301cf3220d1b0b8d8356c3c4e093b0544976142fb216710651831641a0a09eebf7edf61454fe086b0635859ac2c6609330f9987dcc3ed609eb04a58ba24174a1ffd0b5a8201c180e0d1b0b8d8356c3c4e093b0544976141ac617d90b3887c1419460923044c827bc1a0a1fa5304653df69972794cbbbec2e942f4a0a1d05b185ffcbcba5e7d06018280c3bc608b705bc85b0cab3a086b0f3582cfc2c660cb30b06828cc3ee60a730b5f8ba24fc6a0d610f229de74df815e7d9b18938f4bc7a4cbd3e3e559f6e4fa16330bd9821ac106242cd06688f8e2e4fb0a3306559f8d446e242ccbe3ed31f4b8fb0d1f0f889a4f298fb17ff39de8dafcd2ea447d8400828742ffe0831066885b44a1325bbd0b19821ac138630d50fc185bac173a0cb333c09eef62de671bcaddec200414661f7338de5cef610020ba50bff8774c11ca2e491b7987dac2dd61633065985ecc2de60831066885b44e37b61650b40546f6174a65813d5e823945c921f6b0b75858cc196617b30b799b642f57b0b630bff983d45d1272bd8fb985bcc50de16330659821ac2dd62a94a65ec35842eb2693d1baa92cf4917a73b91b825a2f611425f38a45ec262464f673b9051f8f57c4b6627af0f0d82a242f921e470bd487fb4175a163ead9ec5fcc13163c44a59ec2e942f4a17b5369e82394f29a5d2537e05b4f6fb0a086b0b1987dcc5d12794d3e929bf02b27b20190bd25a4f62f4a0d1f0f2282b3c11f26c98a09ec5ffc2c861eb8af1ec5f5c3e2245dca71ec30d4100249dd06b087d8413c245dd0b40828cc3c660d330459858cc12660b3306598262c10d6088b0fc5833ac3d5637550f4482624174a17a5050e82d8cf47217450fa282314198a772d0fbc8c9ec4b6627af171785f242d120a890b77831bc196216710b7882614699e1e051f9382a7a8bbb1e890bd2829243c8a739ca4eec20043d1217a5050e9a114b9ba16310f18824c414921e01058082e243f121e4512278efd42e6a0b350faa82e74456a0caaae6ec7a24174a17a505b1935743e8a0cc50b8f87914feba08e523508df148eba1f79235a5fd762f4a575d0fbc91a846f8a475cabaec34bc4b62772ca3aec26247abe327b12d989ebc3c3617c9347c8791c2f521fed05d68227a9abb595d317a8acfcf4ba2e891dfa98972b2bb0ba504728b9243ed60ceb0b1982ccc1a664e5caf2ecd8c4ccba5c5ca72ec5ecc3e96625cab2ed89642f49665d8bd287914f8b97a5d8fb9833cc2c660b330fa585aac9a19625d8b9a905b416697c5dbf128df12b8bb17a50f2290e74df3a0d9f2c2e85ed473be63d4ac2ec5c7cbaf21e1b04ad85a24113e0bad13978fc9418396f9db1ce95e729f3b17a53bcec23e4185d579da3ce8c99cb739479da34e8e77c147d5b9d8bda8dc14df814b9db2c08e412e73b080130ce87a22c73b559d24ce50e7613121feb11428cbc4103617a9110d55676143a0b630bff8300c140608b717865267610021e892f4e986762c621e3104989f6b2bd3b64c115e891a742f4a6fc10fbc832ba8d3b2ea72ebc8786c12b60bdb0b1d8589cc53b4c9d0b4450a762bae2da70beb572761aa2409d0bd253276180217a50b0e8bfbc11f22f412d0c8258c2f3a1e7d05ec858843e31409d863685f143e515f1d867582ccc71bd4f1d85d28287416c617ff05e185f0c104609e30af187adc169e083f068e8227411c60b79360e87a1416ca17650ffa95874174a511d1be293314f839511d85d285e94883a500d0bd787de464f62e2f3e0e558761ac217ff220e8c58413c20a3312a2858cc2b861fab337685a0af83b0aef04c28207ad83b64ed06b08dd54f0da701d220ed29b43e7d781d85d285ffc2c860d2504dc5c0763d1217a504088c5843ec209e10519878cc1a661e450b19824cc166617b304c58352c3e960c0b0fc5833cc5d1266ed04df96bb43fa208512cf6830a410526f44acf6c262479c208a905ca878d42eaa0a7f06bf9a384175a261b0be482ec4637566ed8bd285ed48f2a6fc0ad76c5e9417a21ed110f985ebc2f321fc90fbc896cc5c5e0a89040f859c476f964ed9baa949b4b4da6f6d174487dcc19e6163305998262c3e960d333cb65bdb62ffe756d0519834cc2c660b330bd987d2c3f56086b0679830c410620b3526b6833d42d0616c2a6b6dd7843d11756db73682ccc171608cb3cb6c5cd410025165040087704178217f90577505b610020c312cf2820c2dcdb08010439833cc10620cd10b408caecc2c95a6d8f9f87c4494db17a523ca9b262a4db17ff0efa83034141a09bf3b7287cfa98db080106189ede41061646d8b0593a943c15786d8bff877d4141a6b910f9f5c1b67bca5faca836d7ba42c1a2ea714935feb62c1a4cf8afd6c20043d1278d50efa9b4341ac275ad0b18878c412620a49042b8575c116e1eb73ed6c780416020b890fc48833aeb5b1e8905d285e9416c617ff2e669ecb42e8a1f450462833141a1e161f042f879dc16f237310ff0828cc3c6608b3068f858cc12660cb30b068262c10d6088b0fc587aac2e3e42cd0bb287ff4ee5a1f79191599f548e5a5d8506b185bbc194609230f028282417f20c6ebb96c34bc5152672d8f68826e28e5b542d0bd25ecb6174a17ff05bc82e942f4a0a1d05b19bb34178617c3041182d3c107e089d04fb85f846e621fe105b0828cc3c660d330f9f858cc12660b330b0685ecc1316086b06058222c3f160cf304df9df3414ca17650ffe940b4103e1f9926628f83c2f5e542d8fbc8902c601667d50f0d97614167617273586540b651b21e050bcc825c43da23ec10b288cefaef9b0ba50bd285ffc138616430bd785e642c5e1ffd0fbc8fb1c8922300b0f0d99f54167617272ec29ac34103e0b85146c8edf4144a1fa5050485dc44e4a0bf90bd182dbadd9b0ba53d86929d4d19a316104728ba242eee1f730b06858cc3eee086b1fef50b36143a) (ReplayFast.packedGroup 6 0x161d0bb18770c1846162304db8317c3bfe0b7f06a289954144e0a1b044387a342d2a1755253a8efd462c20d34a119c5e941a8a54332e608df148f2a72d2aa19c5e94143a0b6337e98300c14061de3045b8c9a4b98237c506d787de4e5a56fd38bd291f4cb98237c51f4b9cb4a8fa749d339e9931f2b7a71f792e608df14e5a573d38f4482e942f4a0b630fa283314b98237c5396987de41a5e575d3b9687b4411ca22a8a4e9c7a242f4a0b6306b08c5843c66093304459cb4c3ef24a750fa283314ee597ad3ad41931f2b5a71f170b4b91c0295a717b1172a5cb4e1312327b21c09a384151222fb0be45b34e1a3e4c7ca669c26242cb61e5b04ad8206c14361e1b0bad85b6c3c8e40d3150487fb281a70bb12e4e5fd4e72121fecafa9c236c3c8e172732425dd4e730623c6aba9ded4c18016753b7428221a8ea76b53040e5ed4e136a09210fec5ad4e3baa1eeca5a9c26d43d6a17d90fec8258412421f40aea9c26242c4e0927152a8786c2e361e4705ad8bf92b2a7161d0ff582c6c4186081b0b8d82fec3e8e292704da87ad43f2a167d066e5994e2cb60d5b040d8346c1a8e08073cc25c94e180209890ff585d6c49cd7c5384a1829e2b8a717a50fbc87aba98a721891cb25d14e2cb6081b04dd85be288a736bf223e5e14ea37a658118b05a14e1a663730a429df64c1439705384c48236c16761ebb0fbd8361c3c8e15c731d185f22af27081d04368c1228f270801050e85af41b7a09991cfa8f3d41a6a0bc10b405f64e146639f51f9c858cc2d7a2658aac9c28742c161e0b0b1982ccc19560a6b158482e72a32717af1a7089f028327169905b88edf2bd2717a5050e82d8c2ffe0c3527b182f0c2f861fc304118578c3d6e0d1d044e830cca0da09bf05fa8d8c498261e8905d285ffce42609c30b219b84c16d217e12b89828cc1a661633059985ecc19e66de0ab89c7ffcfc6a5ea5323685ecc3f6608731ac185b642c66093305998202c3fe6172b0ee682004c2260859050082754134209190f0485ac45ad5611384008d0142ee215c10f045b84ecc260b2b0b19828cc8c2566138fff87f328c271fff0fb99bb0c10e60b331d675c84e10d61e6b0b19832cc14661f7305399bb0a982717a504a287ff48f2a5012a209c21ac3cd61633065987dcc14e6361aa809c2004174a17ff364c8902c645609f70f0d82da43d4e76e30519878cc1a661633049982ccc2f6617f304c5821ac18161f8b06798270c170616430b1785ebc8e5a081f2071835fc8202272505128a3643c0a09a128165db8e100217ff1b989f8d42c5e17b30fd9829cc2c66093306598202c2f161ff306c5879ac13860b830b2185ebc8e5a081f2071835fc82022725051293d1281c70ba50bb8878143f4a35c6a7b1c2e942f4a0a1d05b185ffcfcc60c0305018778c116e0c33283685afc17ea0cc30435879ac2c660cb3051987dcc14e60b790bd2825149f3a2e89364c97334fc697e638bd29768c19ae0c33283685c7cd186363123e15e98eed864bc2ad31c20043d121df5263e858c43c6208370f048c4c4fb096c63a63e92e748b717463b2c08e414a37964638600858742c36095b0f7d877ec3ff61747246a88d0c2d120a8914939ee8c3e821e610b5a878f41aa97ba38600858743d021e210b5a859f4106963a399bd85e92874716d920e182b62bb4717ff0bac8d38cff5a45a33cd15968e2ffe45a386069fa8af3470ba50bd285ffc128a4119322a82de43bea7bc2bf51c5e942f6a5d230fbc82e942ffe1fff05bc996045e362a7f3ec2821ac18d616330499827ac99464bc30fe65328e10021e8905d285e942ec617ff0f18824c4128a1ffd12058c8accfaa472d0f0d8358cbb0a1f570f2385c9c12460ca32a618781419260a830fd28224c1b261f5331245748e10021e8905d285ffca446163104988780412ae09790b219f61410d60c6b0b19824cc12161f0b0ff98362c174a1ed1041c826e468ca0b570fd28ab3c689d522385d285ffc88460b793d5e9960497863de527be9bf0418ed44238f3c93f0af04708151e00885247d8d482385b19caf42ffd5023a88285c7ac04736bf253a8dcc488f95fc3a3ca85e92df876e610bd253f0eed8651bd1b9899f0e9efa7d24a3e1ddb0cb7857bc38b5f9370ab7874bc32e3e879da97870ba505b48dcc4acf963c3940f87f628787163b0ba38c094e38a281ea6e1c5e94106e171f263e929d46e621f770f229bf0293871ed1209e5c70e720a66e4a8e1c5ffc2c863542a0e1c20045e4e0a1caf61ca0bc17496ec39c828ba24fc6976c38519822cc2c660cb3043587aac85996ac38bd28205462dd72c38bd28205478020d270b938229c10361e1b0b8d97582a987178b0fb58c0bc568178c38bd2830cca18568c3928485ffa91870d19058c8b9eaa1870c0105d285e942c3a17ff3836830249e3a294934419ddf42fd21fe9042b8343c2c9e0b79354183584f50664c132c08323c720a1e4527be87fdc3ef23329061d858ec3c76081b0f0d8346c1a4e1f7b06ad8789cd1f216890b38832c4a70615d30532825942eca08e5172487dac11d60ceb0b7587ff41ac65d850b19824cc16660cb304918328c136617b30f798262c10d60c0b0fc587f2c125608ab0b45858ac2de6799106828fa9417f20c0ea9c1c2e947fbe086b0635859ac2c6609330f9987dcc3ed609eb04a58ba2417ee0c0f0ffe8358cbb0a092306518fd942c1e09853046857143b8a3c32a341cc394b0a97a83ac4196a0e94ea3160b541d46f42d1e628326ae9a3d2c50769592c4189c14b2ba2b3f3e2098bd43fee17513d2e9dc0ca2715883b9dc8323ad1070c0105d2858742ffe0895064a8575c2c3e1ddf05bc91c0aee072e8905c18f3d4c4b947039dfa929d4fa06095f3181946f41ac25902b181c2d7c3e227902be81c2e9462c2538526869cef4ecea2b3f0f3494262f207160d253c5640e2f4a64c132c08257c720a1e4527be87cbcb54a740304e782e943ffa16b505fd87fec100e081b0f0d8346c1a4e1f7b0f13976147eca09ef04c2879bae807)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9330599832cc3c3617b30bf98262c18161f8b0679822cc2e4e2e8918b0991a4106225b3191585d441512168933ea8d4b42ce20cb10fb78258c1ac60bef06518248c130a761b1fe087d443c4a37d4bb0dc2e942b8a2ac11e225186ed4361f7f2d0dd11ac10fd6a1ba10d833fc88d60a7ea90dc5e943ef25284a10dd292cf5a57c1b8fff8770c3bfe15ff060085e941866265506138789c124e081b068d85c6c3fd61e3b05ad85a24f5a60b7d0fbc87f642fb2162128905efaec7d61dc304db87f7c3bfe28690fd758fae3ffe55eb066f85b7c2f4a0c33285585d7aabd779eb32f5c5e94186651eabcf5c7ffc2dfe09ff0b9b8a1a4135d51eb8fff9bbac1a6e17372235828daddd71fff3a75973ac62525aeb0fbf911ac2dfd5aeb8fff94bac5ff2676b3e7554bae3ffe48eb15e89f3ae88d609feae75c7ffc135e1eaf22355d3ae79d64f6b043f829fcf85578eb8fff85bfc13fe7c2aa475c7dfc19fe2bd10f57583aeb8d623eb17a05fdae3ffe09ff1e08826ba9ed70b7d33b5971acb6d5676b8fbf833fc60d21eaeadb5d4dac2d5e0d7f04bf8c1a2a6d70a1d05b185d54bcd6316124b59a5ac2c060daf21c89f9243f962fe917445a5ae14fe35a8a4b5c32ac2d561633059985ecc19e6724aaf35c78cc1a6608b3049982ccc19661fcb0f6587aacc4d6439106d785ebc6b51626b850e82d8c2c060db4ae35c986c47d6236f106f5d1ae6d421f4eaa35c5ffc2e863b56a235c5e94c0d60ae7044b8f79418664a312855581ae131217632e5582d14158a16c5056b8243c2f3e1f9f052f94eaab75708393c0e5aeae2c660b3305359df52a75717a5061983514dd567ad31ad4832ac2d561eab1be2858cc16660cb30ff585ecc19e608b3040d8da8416f6382f05975baaef5a617a51ad4832ac2d561eab32c2858cc16660cb30fbc85ecc19e608b31b5082cbab957562b3c959cb0cae5574ab8f558c60462c164ab8b2d82d6c1036171b06a38349c124e2f5ea855d7304d1c263910f0d85c9c965623c73b95d3f2cb655572b8bd29f4ac9f960d452d95da38482566390a595c596c16b6081b0b8d8351c8a557d2b8bd2835144c3623eb3ba982d6c2e36452b84939fa02f25717a50f2285e9418664a30b895c262411b61e473fa9504ae3c367e2b8bff85d0ce9816e2b8449827b42e460d8cab15c5e9410060cb7052782e7c17fe0c3306a295f2c9f961ebf3e15de14c6b520cab0b5587aac2c660b33065985ecc19e608b33ae5520ae14ca2e49047582bac805709330f998222c2e162460a7e5c5ed4175a4acaabe5d172ceea67ad31ad4832ac2d561eab0b1982ccc196617b30679822ccab961ebf3ae5cc584cdc955cb85d69334c145d45cb86b09eb4cb39735a934e5c32ac2d561eab0b1982ccc196617b30679822cce4954ecb8b0e85d8c12060b030f898e9942c0e4b91048352b2e1312161d0bb1907cc16fa574b0bae87d741a260d9706098f7944caa0c270b138249c10361e1b0b8d87fac2f0e1e4705ad8df143fda2c6f054455d2e1802098936a5832441b221f9106d38319c2dce1de7064b8265c94966772b6a5d252c10060897065b8293c173e15df05ff9292cc765494b86008587484960915044a832542bce15d70b878587c123e0adf0eef820fca496095f2525d4c2c6b51724b97449efcaa497160d1164832d28497484b3c259312cc8f2093ea625c5e94cae60b1f0f229622a889753f30ff65e12e191e68f50f8898fa290970c010bd2858747bca4e8b0b7482fa42fd20867042b8343c161e1f0f0bc78593c169e35a9065585aac3d5616330599832cc2f660cf304599662c2bb21f791b5087fdab3170c3b0b1d878ec10361e1b068d8349c3c8e1e27247487fb29d1763f32c4582b9c121e1e1f0bcf8297c6b520cab055585aac3d561633049982ccc196617b3044587f2c19e61ecb04599942ab11768e1251898e443c361e470b9387fb491d20c2705138249c10360a1b0b8d85c1c110e0b5b0b8692b4c97e668f8a985c32ac2d561eab0b1982ccc196617b30679822cccfe5650b84c485e942ec6560b05a282b142d8a0ad706648784c62d636a11be282cbc3ef26584ab05c7a242f4a0b63260587d14198a772d2e6087de46f8a528533ea8786cf5aa0d62a605c5e942c3a0db533f9878dc2eaa439139b49730412ae179d1be287de46c226d4533ea87fb43c361727247459fce5d1231613df9c20c4b7e732bb06689426297e7168905d89c94aa7e746d50be458fce13121763055687fb4148e16470f238206c14361e1b0ff58351c3bb6095b0b1d8589c6f8a629ca0f9c26242ec65ad3347982ab41a2e0d3705c785e3c2d3e0cdf056f87dfc11fe0cff057f87fb4148e1e47040d8786c3fd61ffb3c799eb4c127d78f38b068b69cd60968f3860082624b6e60d910fc88369c18ce16e70ef38325c132e7ad333b9c7f9c2f2a160d162856dcefce60b45056b8243c161e1e1f048f85e7c3f3e0a5f0b2f995ccf5a60b1eb2b9c5834183a0a470f238206c3c361feb06a387fec5b4e43a8bf39c30042c3a75b331d9969ccf8e60895064a98c0c12bd5a738b0e85d8c18461623045f9d1a42c1a6752be39de1cce8e6164f05a79a1cae8e7447334399becc167d4473b7d987cfaf0e716e928398223ad0e758832fd98797ca0e7160d2e9488e443c365a84afd9d3ecccf656fb3ae949feb29f670d1f0b06974a4a04567b38bd287914a76617d7263e835846e0a72d2a9d9c5834a58963b38b0e85d8c12060b030b9f85834b30975b3a4d98200c196e0a4f05cf8577c17fe7ad2a4d9c2004143a62b3054085ba413d215e90f0785c3c189e094f06a78363c6eaa72b30bfb96f4c2f4972b38bff87b44d88962b3840085e94143a7333048a82c542e2a09d70f878287c13be17df0fef82c741a8a4b330bd285ffce5a61f790b978590c872217cb0fe5858cc1266086b0475883d296670d61370c5ccced2665d33269982d3c107e4232ae99c593c3bbe4232a699de4cc8a664233042b9eb4a8a6715d73d695e4ce1a1e161f21195a4ce2f4a) (ReplayFast.packedGroup 6 0xd670f3397c143c360cbb0f5d87dec108e1e470b6385c9c8a8a3c0104739059c15ca2725063c85d4c19a609631a698789c92cf081b068d8351c3c764c7aa0b3c7a24174a17a5050e82d8c2ffe1e15185985ce4144a30630ff687c0c19260d6d1dbd85d9c3f1a4ba705f187dac11d60ceb0b7590d442c6609330599832cc2f66164b043587e2c2ed60d330b79833943d8615c50b9e8268c3c925b0d16578a7ca974f1e8905d2828742ffe0c430f61821ac2cd61e6b0b1987ccc19660a330fb985d2c2f961deb04a5829ccdb220b5306729db143e7a15c50aea890bc3c9166a784c485e942ec64ca7065682ab411fe0aff0f57975143c361e473653c30cc3fd94ca7a19382ebc3f5e60a7364c8f004e5860d27040d8596c79aa1688b053c262412926c991e009ab0c1a4e0b270b938206c14361e1b0b2d830ec18b6161b21e18e7ccd1f14327a5639349c145e1e2f31235349ede8e1e1b06cd8236c19761ebb0fbd8361c3c8e17272f139f89cf08e3c00bf13db01cd9315e2784c485e942c3a0b630bb185ffc12060d030b818284cd38e5ec70fb9823cc2de616330499832cc2c960beb0b7591f1c144a0ae5045285a942e721fef0be48884c16520963067787fb419463b0106b68bdd417c547c78600826242f4a0c790fdc8785476361751063085f141b521fa90fe882a243fda08510b2d8e5ec53063060b4e3c5e9413ca0be5063c85ce42ea208510fe857b1e3d1209890bd29991c3fa217510b68831e43c9216a5105c52b1e2f4a161d0bb185ecc3f660c730b19824cc3e661f730fb5877ac13d6094b3c239891c1a0617030509828bc18666f470f0d93d1ade8f3ae5060053d1e131217a506cd8236c3d761f7b2aa38785476360c7904e2991ec1b521fef05449823416b609231bd75551e3d1209890bd282d8c2ffe0a25045285a943fde17c9110987f2412c60cef0f248328c760252c0b323c7a242f4a08510b2885ce43c920ae504548ec6ac48f5d450f0d85c9c78026c98b623c7fac1636081b0b8d830ec3e8e4c7abc23c5e9418666c06b423c7834b0a94847845c8c1a4830e17b30fd9829cc2c66093306598242c3e160cab06c5879ac10721f2d29c39ce1ef4f617fea9c3c2e942f4a0a1d06199cee4e20e54fb0b9f90e042d121ed1209e825bc19624907065e8571495760b9ca0c3c7cb42f4a6f0706199cee4127e08010bff9c9eca9f645b90b9f87f9c147e240b12d9971ac3c3668f90b4487b442c8608470f2387f441062761904608838cbe7215ef045083284e5723542af83d2ee4c8a96f07840082e942ffe1ed10b2187f4410621651052897ce411420ca12483858cc2c96086b0f61831d4150625832a24828ac3f4a0cb306458f83a920f5bfb0f445c41e1802161d044a832541482165d04af85ad417f6080706038206c1a36171b0bed8356c3c4e093b347c97614d03217d8ae03c36947c3d6c0786008365c4caa0c2705138589c3c4e0927040d8286c3c360d1b0b8d87fac2eb609870fbd8791c3c760b5b19e185f6476aa68f8adfdc7dcc12161f0b2dd587922a7f7080105d285e94143a0a150fbc823e4f9f61f730479833cc15e61633049982ccc3e6617b306058222c1a6616ab0b858d6a43e9e1fcf041c8573c3e5a45b90f689f8d4827a5cfb0450832f45b617cfbbc7d87d3ab9f708010fe88f80414a268bcaa7dc5d8c1a26627b045f5e3ee3c5e08010f4482e942ffe0a2f04e787f3c3cce1f2d2e3585f3ce2f6797b0ae7965ec8b721e4926488349415a2176d0b2187f4414a25f390f9083284718609a9061587ccc17e5797b861a9efaab2f715cf22dc859444889717b8bff85ecc14e6163306598242c19561e6b041c8d6a42b9e45b93d3dc7b442c863465054187b0ae4f70adf04af989ee3e5a45b8a13dc26242f4a1769047485f2298f7161d1e0d896943fb1647b862c82bc4f78a745305445a1ee174a17a5050e87ffc1a8a529b069f9566c2eb21ffd2e359b56cd9760c650f3282d945d121f730479833cc2c66093305998262c3f16168b0b5598aec19625abb04d787de44b66322b054499f542ce25d8506b187dbc19460923255d82fe4173a3ea5065e83412b57717a50fff952ea95770a1d04ee87b74100962bb8bd287ffc2d127d1912d95b2ee2f4a1fff3a1d952ee11727d19305d512ee1802161d0f408588417b21e7d05ac542ee5f720ba4b05dc30041312161d0bb18f57c601625b313d78786c15121689059d832ec14f60d7b39ad858e4ec76384319b5976141ac617b106d8820842c421e211db18f3542d6a0ba9040d859f4cb0a0d47066e87e4c147a2b7abb1dc3004131217a50bb1833c43de216610be485f6412521e3b0f0a8346c1b4a1e27046997612e8770c0104c482e942f4a161d05b185d8c2ffe1fff04d79486c3ef21e1b1805896cc645627af0b9382a242d1267d50b38832c4bb0a0d630fb78328c1246735b239682fbc130a58db2e6d87d0416420cf10f30859842f9216b50bec87f2412521e3d061d8785410360a250f528351c11260cdd064982cf453e60b330679833ac2fd652c11fe05736e2f620db13dd19ce1479a954db8600826d43d6a1e211d4e5636e10020ba50532825945c921f6b0475833ac2c660933059985ecc13160c0b0fc5834cc100a0d05154f931b2e6b70c0106039b5e42e361621049d87f62dab70c0104c485e942c3a17632c2d9486c3ef21e1b193d896cc645627af0b9385f241512168923a299f5419e24a992ec28358c66d61f930bd8858843c4208931e6a87f641746081b049d827ec1a8e171b066e8301c52f5585b840085ffc3ffe09af3fb58a0447ba22e8931cd8590c3da24f7d0fe882304be720ca104509cae45bc2413d19d8821aac73708011b60820c47f8208d1338c5366e98fa4a751c825566e2f4a0a1532348349c164e172704538206c14361e1b0b8d8596c18761fdb0b0d85d1c15b60a890b4495ea41802521b143188604c289529bbcf5822e4f5a60ba50bd285ffc3ffe0b7d057e823f42efa35a9065582aac2d561eab0fbc9486c2c66))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x494f04499dfa4f8927e2b0bd68798c129a40e905ba87a32b69f0a1d05b18d8c46a8a0c0305018ac6a869f0c010bd1833b4119a0acd0f3087f52aa9f09892e0385f228a9f0a5f217b827dcec9e0a7ea4a7c5e8c19da1e630ff69c4ac3e1a31e30466877c43fa9764f85d285e942ffe174305bc87f8416d251930fbc9713c2f461e0d296a8798ab89f09890bb18224cfc5677e93e24821b43cc60aed2cea85f22909f096306b18218c2f466f8f052f9dfa414fd6f8f85d285e942ec617ff33479b2dcc20242f7044998a3c168e1f930bc985bdc14361fed05bc891a42d0e0b4d0ba68253418ee7ad30fbc8d6a43c2a0aab0b558289412660b3305f5833cc19d62e4930e059a3e174a17a50bff85e7c8c420b790fbc8a1a4165d628fbbf49623c10fe0ba50bff8d6a43d560cb30459882c4f11f0b7924b55623e174a17ff043f94c3ae11f09890f648269c2dae1dd7055b836dc3fae163735878258c1ac608630bd19dfa2d61f0b7d2587c2e942ffe530f85bc9eb4ac61f0ba50bff8256c2e8e162705bc9bfdc16fa225f0baf829fc10fe16370b1f8d6a419561eab0b19832cc2f6608b3044f9e83c1ac20a1710589a7daf41f389124b55683e10021e8905d2828742ffe1fff0fb982b2c2f961f2b0655989ac173a1f83045e87bd415ea25830b68823b42d021e4930b2824942b8a50bab7fbd6b4ccdee0d6131fb82c7c3cbe1f3f059f8347c3fae60eb3d8685ddac7ef4df70eeb8787cc1d61fe106bb537dee5ee4af73cfb85b5ce08a6ef6bcfbc7f84fdee69f797a09486c12c608632d0c891a418ed7ef785a2983ac3ced6ef7860082624166216890bcb59bdef5ee7fc10b1b5ebdef9ee72f7297b92bdeff820a7eb97bdff0410fd52f7bfe08227c98f942f79be2983aaf9ef0801050e83454162a0a1f0f0f8277c2fbe0b1d0f2f834d43e9608cb0b1982ccc3ed60a6b17248f2c49666521b0b9755dde2fae6cd2b3bbd686c167d477784c48349c114e081b0b8d8291c15b63a08b1bbc2834f5a543778bd287de418b24545055d85aec10360a1b061d82d1ce38a17d8b4bbc2e94146622250f19545de50924bd6b0bbc2e942ffe0b7905b49cf52dcef165b24b38356aecef6a7715e0559deb72217a4b33bc7ff4baea46a8bd3bc30043f420bf0b53bc5d6c11b60adb040d8786c2e360c270ba38229c41bd4c77859585caca8ef16330599828cc10e67e34ac3bc26242f4a17630ffe8251491026c4733ea8fb1c57825d850f0d9c14c2f46172704a489f3c112620df05a6892cc763e0d46a1dbc30042f4a0d4705a385d1c10360a1b0f0d82fec148e0c2704ed857ec2e4e5d8506b1923a4e2567c490ff6826941746088d0b5a820d43cc20a6106345aade2f961fcb0b19824cc2f661e333f1a5f2debd2678c2ae5bc8524d96f1feb058d8206c2e366840b25bc2004143a0ba104cc834d43fba0b9cb85bc7c642bb150b7846a833444da233710b7a57cdef26e08030b2785e7c3bbe1f7f0b5f85e9418663de5331b821fae66f086b0f35858cc19660a330fb9829cc6d414d37840087b043c315537a0628581416e22078bc9bc5e94a46e0b4f052f820fc19fe0bff04df830cc7bca6637053f538de3da27e49311c89b42cc6f0a2d347092f5c57821e1b17539aa12e46f68e1053f548deb9ae2e49067582ccc2d5635a9263e530de10025fd70f44550de18020b8106208224466515837b4708af02d06f15d91f4893c12e06f3581061d540de12c60d63106f8d57c78b15fd78f2487944195216c12f6155f5e13121763278294b5cb0a95bd7859787abc97af4f052ebc5cf5ee3ae602305be8258c184e1e27040d8346c3fd60d470f1d90b5c2f4a49d734ebc23e4fead49d7bc6b9b35ae3af571705be8258c184e0a270f138206c14360d1b0ff587a6c2eb60abb06a3822ec3c766556b96bd0b5cfead52d7865683072c5af741705d250b5e3fc25cd6be6bcbd04cfa95cd7ace59808ad9af602305be9835ccfaa0caf0b06822baf1af2869301182df43fb27f57342b9835e2e7e160d0f5f5fd5e3b9e160d0ae75bd5e2f4a0c15040e835b411f21f790fa78dc143d6a0b5539abc5ffc3da216430afa85f2c3f961633049985ecc3c667ef8b2abdfe5cecae79578bd2823e43ef21f4f382b85ecc14e6163306598242c3cd6083939c35d95e18020ba50bec87f6411324c570517834643e825fe70f2c829643fde0baf0b128f83a98af0ba531e193a5cd0ae0ccf0b1297f9c7c1d6857a4618587290af0d6d128f5c15e186208310b2882944b4717f979b98828cc3c660d330b19824cc166617b304358222c19e60b0b0675820e4cd2e7d96a1cbdca5c3d117d9785b185ffc2fb21fd9044c9665c768a0be305418a1e2b32f161d0bb193a5c12060d030b8185c4c3e260baf2f63828ba9d2f161d33ea9230c3e9d66978f4485e94107208f90fbc87d3ce52f1ed13c0e89444677d42978bd2858742ec60c2305119fc5ce8420c33132a8309c3c4e081b068d87fac3c765a17204bc23e43c5d7f178f178f0a4e8427d172df35dc5e1166496aab8bd96046e6260f4a38bc32ac2d561eab0b1982ccc196617b30679822ccf42d7d17860085e9418661e630ffe8309c3c4e081b068d87fac3c76080725a95c45e174a0a6504b285d945c9250bb067585bac16660cb3069985bccf42f373136c85685ef7ce0dbf0f1797f9cd82e2e49067590d4416666852b60bde98c16fa6416ba0bc5f84108a50d8b20bc30042fb21fd9044c834643e821e59052c8307c3f5e1ed128e157f9e3e16088b0b19824cc2f661e331b989f8d2f7cf160d2df3c22fcd7cf7ad30ff09672ae7cf0c0914a49779ac7cf17a506199754c3cc55de785d285ffcf3ce17b505bc91b9c3ffa7846bcf3c2e942ffe0b792373830d4e77151e786008596c1ab6081b068d87fac3c7608070bec95d4ca24146e7845f9f06cf7d55ae7860085874112a0c95056f82f7c16be790304af5739e2f4a17c50fe29c14cdf920a8d06b15139e180209890bd285d8ccd4e0d9105c885e443b920a9706cb82d241192) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e27049d9761414e244bb0b1087c1417b169ff8bd29f5fc2f3e0c3305d285e943ffa09452ca994fa43c361e47347f830543ef2081d2deb835b416d278ff1b98878cc1a660933059987f2c3d960db5327fc5ffc3fea3e40bc7fc5ffc3fea4a38b47fd15fc17f6080706038206c1a36171b06a38789c12763ab2bbbfc3004f30a09b50f5a8351c168e0855040d8286c3e820a470fc391d4afaff4d7f0bd283054bdf14d7faabf991e499f1557f8bd282854bdf1457f86009b6fc136a1eb5040d82154187654790fa0505fe2c3a17630fff8200c12060b030b8987c4c112e0cb7052782e7c2bbe0bff0f7f8d8c4d00a57bf0f7b9a1fcf0fe4fbeba3fc592c8d8a1e4ab23fc5ffc3fea4d9abc3fc2e9413a64ebeb43fc2df418fe17951d32826d43c0e0a1b0bfd57efe2ffe1ff5316b53efe18fe0bad31d955efe6eaa4ecb063f51efe2f4a17ed0b0a82fb2d77f0a4725dfc206c3fd646a8a9dfd96fce37e4cf8a1dfd3afc17497dbf8f8882e5abb7f1f1104bb5b6fe3fd60d4736d45d6fe12e66bab05b9596fe2f4a60690b0a966fe9e0a69bf8f0d8586c8d5171bf860a90be2a37f0bad0bca823d2837f17630f2385c9caf262390a75fc2da4ed7f2949301155afe3b8a608cb35fde08c2f4946bf8bff83584ba523685370c52afe2f4a72bf847c8795aa57f7185061b58afe2e4e1e1b265f5f2fed97e17feae5fc5dc47d496cbf8ffa96b4a997f161b235490f0aa97f17ff0f688590c88261ec2ac5fc20043d1261df0640828c418920ad7045b93cfc2fad6f3fa23582e5a9e7f4ddf3a9f8351c168e1747040d8286c3c360afb0f838309c194e15fb0b438236c2e4e69cf051b5d4fe174a17a517a09a9dcd47e1e790fbc8255ca47e1e1b0b939b2dc85ee0b9705b487f84146e7e2b05d685ed43fda0d6d251c5a8fec47e1727391fc786ca47f7fc1051b588fe13120ba50b0e85d8c2ffe6cb730809a77c85ee0a270f1385ed4172e0a1b068d8776c110e0aa70f1d82de416d21fe1051b94104175a532f0ff6835b415da0ced2074928e42f9208930f4182dd4ca3e0956a6efc291c3c8e081b0f0d8351c1a4e59df8b1398402d3bf17ff0ba19840468521626b0efc30041312630f0f0d8366c11b60b3b0f5d87dec160e08470f238571c2e4e16a70f539b8bc184e0a270f138249c10360a1b068d85c6c3fd6085b04fd85c1c150e0d4704638776c110e1e3b05ad96bbc16fa655f059885cc4134e16d70eeb82adc1b6e1fd704448d6a42f2e1eab0659822cc41620ba53c4785ffacabf595f05a282b9ce5dd595f8f4485e9416c642f7362f87d14198a0a1f06cf8217c1a3e35a90555824cc11166e6105d285ffc16f25c5f3b969f35c8f3e504105675717efc56089eb62fc2e942ffe73ef300f9527c3cbe0b3f0bbb82de4174a17ff0ba182da4bf3e1e0cbfcfc214c6cf55f9f8bda9ba7c115e7cd723cf941042b9d479f8600826242f4a176305869c07c1126086d0ff682bb42f9225c50f0a82294f4ee499f0b2c8832c2bb21fc10fa05267e2c3a0cdd3e749c512c33f0a1d05ce85bf48a620caab74fc7b44cd3e0d6139978ca52cd3f1e890bb187ffc9472083106b685ecc3fda16332483821b43e560d8904498594c11d9549f85d28287416c617ff047e85df4823e099d04f1827dc16f2098905d2858742ec61fe105b48eaac2f6a491f0bd79a47c14fe0bad299787fb415da0ced207485f2411261e8305ba9947e44660cdd0fd885964e16d691fa820829fa923f4a3906b687fb4175a0a7ea08fc2e942ffe174305bc9187c3c1a0c2f2820821fa8c3f7c1f06bb8ec146b520c770f559f35c19660d613b8b5f07e10020ba5050e87f8416d259cb068a82c542e2a1f1504809af24a851701fa1a78790c8201601f840087a24110216910f8b85a5c2fce57ef85d38d6a4195616330bd99afbe174a53cf0bff5cfbe10021e890bd2879e43ef208f91b829c7bc110216910f8b85a5c174e26d134f7cd6a47da217b2b8f7d7f0c10020ba5050e91bbc162a17150b97835dc3fc20b693f2451bbe185e30690fa756bbeb5a642ef05a29cbbe3c3e0a5f334782c7a85df0ba50bff923bc16f2676ea677c7a2410d60a6b0b1982ccc3ee60b7325978792291df0c0104c485d8c166217310458858dceede0ced37155ddbef89217a3056659dbe96de5b6f053f5edbed0ae162eadb7df8aca082162ea5b7c2004174a0a1d20b783454162a17150f8a8287c13be0901058e832743cbe42f717a0835dc3fc20b6935e499aa282df67af06b090bdc5e825ccd35379e9bcb11e422f0bbb5e9be1a3e1fe13f7b5a9be180209890bd2858742ec617ff0ba19f8ac175a532f0ff682bb419da40e90be48d07c11261e8305ba87de419ba70210f4682d0c10c61fb10f2689b941af967af84c482e942f4a161d0bb199abcb55e42f717a0879dc113e7e2b0bda94104175a0b690ff6835b415da0ced2074928e42f9208930f4182dd41a5e0cdd3810859643ef21fb1385b59abe10fe0c2f28209f8aab55f0c0104c485e942c3a17630bff85d0cd9a62f412c479f8aca0820bad299787fb415da0ced207485f2411261e8305ba83374e0421e8d043187ec43c9a1f410f8c835642bb20d7d0fbc82d0a965f16b10f045ccbed0ae15cea997c5d8c175a17231f625f4be3ed608eb0675858cc12660b330b058302c2d5616d9056c8b664c96e0858a897c7ffcf18617cd05958877c5e356e2fb8479f0bc163e610106a382d1c10360a1b057d87c1c2bf6168734e7858fa845f7b0d2bbb5f0bee05e1e1f30808351c168e081b050d82bec3e0e15fb0b439a73c2ebd702f840087a24174a17ff31e785a4415ce1f170b4b96b4cd96e42f71ad482e9c195616330bd994f3e16f226d0b1e7dcb3c168a610106a382d1c10360a1b057d87c1c2bf61687044f9a73e1802176335678224cf89217230bd6923a481d21e6305fe825343d1a0d8d05ba8788412a96acf8bd18ca8c929d72cf8bb19213c16fa2f4105fe827f41a8e0b470fa38206c1436171b0f83857ec2d0e0b1b22a799a3cb11e) (ReplayFast.packedGroup 6 0x1fff0b7487ba413d215e90ef487e9c18ce1f97062b8243c2e1e0b8f0fc78313c149e094f06a785c042e3a0c336c1082df4128a0b7915e2a7e8380c309890bd285d8c104a0c53222567e86174a17ff0506a4e8414d20c6505b282da45d1217b7047987cb41266088b0fc5bae84938617f6f5d0c5e95f9420963065185814141ed3a18452bca832743d7210bfba7b05334282a106b087f842f6e1f2d7e5090e041ac60963191585a24151209230651832c4101e1671571085fe583820a0eccd0c2e942f4adea148d085edc170a0a0f0452ada8323430ba50bd287cb47abe1e1b4b80822950381dea185d285e9415ca8ea17950a07031d430ba5380885edb6d430c010bd287854a0220b7b0fbd8206c3c361feb04dd82eeca43616f90fe094514b289f2a18f96bf284998a09631be287e8c7c3e2e2ec150fb2852041fca186138206c3fd637c533ea7b2863bee17a52e22a12842f8a1fc572508786dde41e4a1b7e487a3c175a7e2ac250c26242f4a17630bff85d0dde421e1b046d87dec160e17270b53961543c2a1ea50b528224c2f920a6d180f8a3443c19ef21b43487a3b5e430c01062c85be4110a1fa11b6475c861172f92104e2a7b05264231a8c390c262460c623130be4831b46665eb2184c485d8c2fc60da504a48fa4c10da7f9ec990c26241ac21fe10bdb87cb47abe438113d78c8accb0a1e1b0b4482a255c420ba906bd859c42f92554f06d88bd2c6a15f92185d2877ddec420d61781087f842f6e1f2d1eaf90e0464561e1b0b4482a25d8420cb10b388203d5c420a0f04c28b2eb5c430c01171787bc45d89f621e210a7b043d120ba55210a088584421625069287924101e16b10afc8262c1b1616330499879cc1ae65ec30f848573411e1c221a85d89f03044317b70f968f57c3c36f8217610c2e942f4a0a250b12a5c04141e17c51717933146f89a421beaa87dcb88430ba50432be0867c1e7d550f8576086174a17ff1b18a80842ba61dd327b07c0862f4a0ae90ff085edb204317b70f96a8703404317a55f6082514708a5c454fe077f06170a0a0ecfe0f8704174a0b690ff08af15af82701179e075f062ffe17430ae687a3c1b1e68e13fe09377c3c360b070b9385a9cb0aaf1c10f067cf06174a0b630bff9a114151e500d42e0ae7041b1e32490baa82cd462121f4b04658f3d42c660b3306218312c3c9667a90f929d9930b83d1c106c7ae7069bbe1e8f35709a3843c3617270b53bc706a0821df6d8e0c5d1cb3bdd1c18baa85dc47891e1c18bdba870688d61e8ee0e0cba2c76f981c1850782614101dbec18bd287f953d832bc10bad8236c15b6081b0f0d85c6c184e174704539fa043d1dc6c1a122911ac113dfac1b79f828db758317a5057485cb43fd9eac1840087a242c621e31252a7cb0614fe446b04fb74b066e6216e105b0828cc79c21633056882ecc2f661e5119df7b3062f4a17630fffb630418661fd305e987cdc109e099f0bbf82fbc1a7e62bf0449763063ffe1f6f0bab8303c2ede0a6f0437825bc165a90c1a66291aa3c1831fff0fb7bfd0412dd80c1a0bf87afbfe8317570677879bc181e17a566a0830cc165a27af04c485d8c4816300b0f0d91884108e1e470b9395f5ce7ae8b41065682ab43fd98b41846785e9546820ae5139287e8c10dda34184c485e942ec6658504698224c10de0a6306529c6a39a8317a50b0a82cb44f5e0a6f0bb78af03ca831ed705878247c3e3e160d0596b9003b2830a1d0bff8290c4c021ec3065ebc5062dba0b9cd8a0cd2241875d1418bff87fd5ec82ef80d0a0c20043d121fff0b5887ac4f0421dcd0f2485a042eda09d104d47d9063d120ba50fffb71042c6617f304c58592cbaaa37310b70834cc2e660b330f99833cc19d61e8b1724833941a4a16250f248fa943ede16b12c90771063d120ba505b185ffc3ffe0a330fb982a2c19561f6b40408b9243f660c730539942ec12661f330659834942c4a0b2506c58252c3cd61e491f5282f8c3ede37a50b588d33c152631a10f617be0613120ba50bd287ffc135e521b0f0d8236c2bb61ebb041785f144e4a6c470be487dbc2ca667d50454ab60414ca2e49285d87dac19d616330599825cc1a66373130bbb0604139a472cd6c0c287416c617ff5c40830151d0216330bd98262c10d6c1811b9885b8416c20d331e7082ccc2d620ceb255d82f8cc33e5b3d0b9e82a4c3d85c1818bb195694106209cd0ba8976142f4617530fa9afc031d031e89050e82d8c2ffe0a330fb982b2c2f960cab0fb58dcc43c920be30b58bb20505021ec30b9e82e7495760d8b049987ecc1ae63734c140c79ac99de0cb305b8829ccb779ec81850e85ffc3e8616dd05419867cb41e0db5045e85dc44b061e09166896ef371030ba50fff82fbcd2ee472d1b9882734ab4a6b450b198339418961f24d040c78b43f7dc0819d2c833930103373131cd7fc06f61a4c7cdf80c31e414f20c690f1c829643fb21ff1061d8206c10b5d701b1bb85ffb2e0317a5046d87dec2e4e427b3aa27ec0613124881290d85f243c360d51065d87ce316030c270fa397a0366033d5f2e5b90bdb26032811125882e9416c617ff28e29d1fc2b8609c31ca08210d2a023d410f499564c6b620ce4ca80c2d8c17c65f1d188d71406131217a50bb1878542d4a1ea50be48224c2cda325ec480c7ffdcc020abed880ca574524dd101c08085ffb22030ba50bff8303416d25716c080c3034e8c5fe018b0e8a49cc8d23d2710617b8062f4a1f792aa2738062c3a71c504da87ad42fb21f9524e2798062f4aaa01323482514b2a617a50fff87ff4fa3268fed500c349c2e4e081b0f0d82fec2c3617473cc27880610021e890f5885ac42d021e490b4c8abe413f20cd8d600e5004fafe0ae7056b8787c6c62e400ca00c243cfafde401b4ff9f5fc131217a50bb182f24158a16c50ba4833243c2609770574830cc1a8a595329f49994c3c360a890b448791c183a0bad2bff5dffe2e9a1662abffc30043ffa4a993bbf82fec2ff6080706038206c14360d1b0b8d85f6c2f36))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x46a8d098c7c8c1719c13184c4825249b82712adf18c5d651721de318f8885edb3c63160d322a7b8c6143a0b1d370c738c63d120b630bff9270c2c861ed10f858222c191616330499832cc2f66086b0479823ac145633bf0f618594418ea0a830f249b204c9fdc2318f8185ce304630ca10f7a7f0c616c617ff04858342c1616170b0b19824cc16661f3304358222c2d560aeb0f61b65044119f83185d2831945d1298318479900ac15e5a831b82b90e5c6e6208391672834cba06317b55600640c63ee60cf30b1982ccc2f660d331b989c15bbfa31e890fb9895244a3dafd1850eb1f442d3a1e9d0b278777c3bfee1515a2882cfb8fa3161d55e885d743eba1e9704db8353dc8a1abd186008587583a217410b748219c10ae1f0f05c08310418ba1e5d70e891a0c6652160d061d828ec3c76093b040d8286c1a36171b04fd85bec1ab61e27060385a2415121ffd2ec28358d23a20d550b5a87d34106991d185469662bc3a317ff43688323b83a30c0105d2858742ffefd51048a82254192a15e70aeb85c3c2f02085d0b2e82de5f5a2095f4368c28357721fad184c485ffc186a79032d738303591a21ffd0b5a82fec2ff61ffb04038301c10360a1b0f0d8346c2e36085b0eed8356c3c4e093b0b4482a241ac617d90fec83164a25e1f190fc68f78caf8209490b9182a34df91c8d185be85ad417f617fb0ffd8201c180e081b050d8786c1a36171b0fe38776c3ef60d5b0f13824ec2d120a890bec87f6418b217a52ec287c64b9ce1e150f5285a94effe27ced5a8f440443320cab0b5587aac2c660b33065985ecc19e608b338e17f547c2a2d151193dba545eaa2b5510fc6962fc604df5518efa8c09b6aa30c015a288b8bc64564381522885a2415120cf10fa085ec42c7de95185d285ffc45de0b7959809dcac2ebdd151840082a05e8a1e15184c4959dc655ee2516f28825246675de5184c4b09447dceda510b4482a25d4a20cf10be48236c15b61e1b0b8d85d1c91aa08a71aaf769462cb6b10132557a946180217b10fa087fac8922081b0b2d8f51c1511e25191f58a49cb8d5c251b8298786c2c36095b0ba39918c2d120a8914939a9dc6245f451c1308223b68a317595048751463d4a3b7b13e7791463fbe73e6d228c3004131217c954288236c18820a410f0d9486b50a309890be485d6c3eb6081b050d8596c18b60809347c7014612e621df3adf7fe463e0e088706438206c14361e1b06938289c91d27c48dbc8c5bcc90460cb30b758b9234f2317a321608258c4d9e0a86ddc8c2e942ffe0b79210d7ae46174a17ff05bc9f0ab17233de559c87ce462c5a446ad9c8c2e942f4a17ff0fffa824414d216150f7287795032216ff04ff82c5c2e6e0b7905069f0adf3220af74b808786c2c3637c5290d7e6463ffe1fe168b0827342b9a1e7f60c8b464417dec4e16d307464618b20a633d6982df5e3c1c191ef3082e93032317a505748af043ed2175b0fad8236c15b668e1040d8286c3c36171b061385eec1b761747290d8229c5e820d615790a4a451521ca9184169a9db15230ba50bff82de4141a9c90c948c20043d1216310f18822dc3d6e0b975930b8b833923989104e6820b43bda08f705d28285cbe6e58453e1585fbc12fe177105c285c244ab25ea4cc48f2244142e087f444872246a06e08f6c448c23dda1227237553074246174a0b850fc2821bb412308010f4482e942f4a17ff4870830cd362216910f8b85a5c16f20a0d2d698d6a4195616330bd99afbc174e4a4522358285b36230ba5050e82d8c2ffef811054e8300c14061603045b8247419c60b790506b5044ab3a0b7d6a88a07842dedcd1185d2823945d123829184c75446174a1fe105b4be444888ab91165087e446ce8a0ba4dc88c2e942f4a55a50b19828cc3ee617cb361a8c26412caae110bf783164114ab6a178f087e8c18c6087f4af085d8b5c231e890bb88889c1ae60b73049982ccc3fe60d8b06b5821cc1a460c31269b823bc100a22bb1a387284612fe4ddf353b9877c103a0c1d324297cdc1ada09ad23bb9aadc15ea09f5285b87f24146a16d11e70829447291d41184e6a10442b9a087f6ff0825fb082367770b7b7e046174a0a1d05b185ffdfdc217c30fe18208c3d6e089d05bc82835dfc209cd7960a00462b9a0a7f06bfb7f86ff8261df66707bf86174ac1e10ff082da4b98a58452ad29e30c2c660b7d0fb98202c2f161e2b6ef08207caa6e1e251f6087f2587c20d7f26ef9a9dcc3be4777324270f862ee20a4d1dbe82b542f31dde18bd285d8c18b208a55b50bc7843f460c63053fa5786d1c277e906b18309c2c4e081b0f0d834ec15761ec706938791d80c20892f8f0c258c184e081b04dd82eec2df27b84e0f0c27dd03c31f2d230d7fb8610021e8905d285ffd19c216310f18824c416020b790506a0b85c5c20b9739229e30c16fa35a97e50bd384155609630fab824cc19460c0b0fc5881e476f9e2e186048a0b46fd2eac0c170c2735f58215cd051b878ddd9c358bf5670dff0599c31e1b2c2a633866c62b4e0fa70f4e842f49b4e18bff82834843594e1bd698d6a42c6a69cae270c32ac2d561eab0b1982ccc19660bb30bd9825cc19e608b335f7b3584186190e185d285e942ffe1fff0b7f827fc162e173705bc82834f1d6b56104f2991a5ae0217271ad48786c195616ab0f558586ca43616330599832cc1ac237c505d985ecc12e60cf3045982bdcd7de2e8968b0830c42b9a1e7f46b082fbc170acd61987c930db1ac30c5905318f4936ac30ba50fffa45843c36161b0ba39486c5e820d611be282bdc16d2d16104e6857343f7e225f0f3f745877cc20ba4c8b0c2e942e4e8e614f3087f8416d2be61d530b79862eca5cd6cf30c7ffc15ee45cb1271a69831cc31fff04e69af9c15ee9a611be287fac1636081b0b8da2c043f7dda619ad49eb4b34c31fff343d82bdb54c355a513f4b5c0314c31f6f7930f49841749b26184e6940dba4c31f852910649863f1a58bef130c2874185e162f05ce6098610020ba50bd2828742ffe) (ReplayFast.packedGroup 6 0xe5496aa4a832418ca2e894864c590c3da29830d064c28742ffebb4928deb6fc42f660a730b19832cc12160cab0fb5879ac5c92347918d082e743d860cbd054189a93769317ff0b2187b449efac3497e189bc1c107217b30539858cc19661e6b39c370d26174a0a6504b28b924a17608eb0575824cc3e66088b0b85820e4b9f5d5498b7ba55263e226c98f2a4c2e94143a0b6355a88280c3c06091d0f689c84c61320a6504dc8f9c411161633049985ecc3c6608f3376160527e8920daf322a87ff42c1ac38912058c8ac3c3667d50b93976141ac69d314b84961dc185d8649d0a082fe3f49370574818b44c42f6608730b1982ccc1466178b05b9a8e23a493160d175396154524e1e1b246a88d0c10fe161d0f9182eb42f2a0cdd0b3e9492be8930ba5402482da4dd722e890bdaade4416fa9849063b87c4527119849d42487c455fa1a849843bb0e244816322b6dc48786ccfaa58770b93b6a24bb098049ccc49bae42f6adf89fdc4a4e25b712e1510ffe8902c64561e1b33ea85c9cbb0a0d634e98961dc10edfb89e1c487c4418eddb89c9c4b8e24b9821ffd120599f54876e1e1b0b939fa0327136c99063b78e263ffa9708d1c4f88043c11c38984c485e942ec646a9333b87fac1836161b2e608830c10360a1b0f0d9c14c16f60a470fc385c9c129236db1c718c9433313a68906b08dcc4a0da0a330f19834cc2c6609330599821ac17d60cf306758b924f96e0b7d6744b6c24f3d1ce8999158902c3c361727734490eddbe11e689cb8482abb4d13ff0105beba4242f6a71174d4476a273a620d62cd44dc15d206243510bd9829cc2c660cb30ef5879ad6111e28984c485e94143a0b630bff8236c16761ebb0fbd8211c3c8e15c70b9385a9cb0aac1312aa085f243d8646d50b5285cf418861fed0f0a9867c17c609ad04e28d3e3611364556d84a3c24b98246a9120590edc3c3617276f84fe1c4fd0232950f138346c9d2d8f098557a5c248d52449105e765c264816300b19158786c108e1e470b93bd5c3b6131e890bd282d8c2ec617ff333b9a9dc481673d70f0d8328c14c617a30b4d82cec19760d7b0b6385c9c11260c9305f18310c3d862e130f81879249bd21fc9382987d3c2c7227250fe2bac83d213080105d2a782414ca09651724942ec19d616eb041882ccc196616d10668834ccf7799e09b22a85834feae0caf238c91aa4f3aa6cd739eb8786c1ac61727779861826174a17e70beb82cfd7ae20b69710482115141317e17904d2164e3324259172498b5bc4130ba56e0485d9504130b850fc2bb305c181dc09850e85ffd0fe2240b13d78c8ac3c360d9b059d87aec160e1e470b93961559ae2422f0f1f82df4a8d60a3f6bf8bcfc42c861ed11b98828cc3c660d330b19824cc1666086b0fe587b2c19d60db5172487bd43d861ed54af875fc6115e67d506b194b542c7dc7f1865ea11c30fe30d6172f8bcfc4115ddbf18618820c46d820a510b288234479c1f3f1850e85ffc854a16430f68820c42f660a730b19832cc12161f0b0fb5879ac1072413d1724832f43d8695f18b6e9867bcbe30989787885ed563e2926126ef8ba9c183a081d17a0831b415da6a770be46c7c63c7e422f040083004143a0b7d0b1f97304175a73692cc5825bc167a165930cf8576413ba1edd0fe087d041642a2f10bd987ecc10e61633049982ccc14660a8b06c582dcc2d021eb10bfc972fc3c11a2f18400830c4106216d12dde858cc1766097304c5a13c4986e1e51067985b04166617f90f0485a2cb97d84f18f44830a42d624abaec78c2dcc16660873041885b4419a25bbcf878c28fce22e51bd05be858fc174af3b10f1f90d44e0ae4c7748189f8ac2f661fb30439831cc3c361633049982ccc3e6616270519877cc13d60b7304a58258c1ac609230b9187c8c12de30292910857bc2ee2608d2f61bf5c63f4aa140deb8c5ddd6602163f27e5928c4b655cd71c930992131ae3485349807d5c6131217a5382999f54129209631b6db51443c29f971861a8e11502e2087f050b828dd22e2d1712da7822e57c61d171ba558d6a322e3175960b89672c6a89c171845cace4302e30ba5050e82d8da962dbb152388280c3c061f17045b85bddc8e20b7d1205bfac5a8221e1b047785c9c3f0af8710bec822643fc2bc71184c821ac14d616330599828cc3ee60b7312589488378e30ba50532823942d721f0b0445858cc126609730f19823cca441e471ea089e30b48e3c7b14438b3ac308e33b45194f7e1c618761e3b040d8346c1a8e1e273f40721c7656216d8c438c902c3c365855493087f85cd6278c31ad4832ac2d5616330599825cc19e60ceb5bd88b92449625cd6dbd8c20043d1216310f18a0b847c2dc7b1840087a242d2257ef2d6976ec61ac2f3b159d887c5cb5a669ef1c487cec63f1aece0d9d8c2e94143a0b630bffbdac415fa177d047eb3ac5cd62beb106018280c3c0608b704bfb3445fd627337184c829942eca55a50b19828cc3ee6080b0f858e22454b236a10b5c821cc74d21f99059982ac42ee20b731f0b7fac77c620daedf58c20043d1259cb0b18878c5c5c1ceb18b7b82e5d69c1f6b1bc61b9ac42dee0b974a7079ac62b9a097f0f1baee430d63161d06138289c10360a1b0b838351c110e170d509883373656347933e9774ac63d120b630fa28331419ce0cd706878587c1b3eff31068f85ffc141ac0b1044fa52c5a9630c0979c8652c6174a1e7705b4a82c5d16215cd054fab385316358bf054f7a2c6f18635a9065587aac2c660cb30bd9825cc116673d4d058d0d541749c0b18ff0b1b043cedff31f098941b4d186cf310b8f7bcc73a6258772be073cc7ee626c990f3b7dcc613120ba50bd285d8c16d25fe73b9687ff4a436300b191599f54bb0a1e1b06b18211c3c8e17274e989c14c129236db0f0a8234c112638e32c3b82b3b3a6317633f4085c8cdaa243b6c698c5e941a8e0b470ba38206c14361e1b05bd8291c184e16bb04e38236c16761e1506b18258d80c21f231814744c62c1654770f05784c68d42)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16810f2482ac4bd8651a90f846fe6614fecf9904e282bbd0c92f260e7ccc20043d121fff4dcc8207c3c0a419304b885dc42d021e490ee682ac43e119b998bd2822951a621e1505bd87dec10361e1b0693b8e6691aa2e2711a170e67b7e217b30fd9829cc2c6609330659828cc12161f0b04f9879ac2ffe1ed10b2182004174a17ff2483820e42ca209b924e187e9414ca0c9904e187b0c2d021f5905588a3ac14ea1628c0cce552413edfe9984e18299448c1de998b0e85d8c3fd60b1b10618206c2e360c630fd18309c3e8eb299066e71a662ec62da71ff387fac2c3620c3040d8786c3f460c270b93aca6649660892e94ce43242ffd92998ff58586c163620c3040d8786c2e360c270b9387d1c6ebdac998bff830d4141a949904fbb52c414fd949985d282da43fc2e0990bacb05c5002217af6df885ecc10e616330599828cc3ee60b73793082bbbc13317ff3c9ba49841afe17550ae6938dcf18617af057eb05c39e331771206263c6610020ba5050e85ffd5232f419048a83454162a17150f8a8279c13ae1f0f050f8277c12020b1d064e82de5ea329e3105d28797c45de4b33668c82da43fc264a905be9af239a330d77793498fabea330ba50bff85d0c1abe0c0d252492ccc16d2240b06bb8786d2a920b0734236a46610020ba5050e85ffc2dd209e90af487e9c3f2e1e0f0b878313da2a20b79710c678663d120b630bff87b442c8649c30f858222c191616330499832cc2f66086b0479823ac14562e89172487f443d8616510541831d4b9021e48f10cc7ff4c8aa95490efa858342f6e0a8f455485fdc3da2413d2a22b38c3e8330ba50bff82de5c83194198b27bfac3c8330c010b0e85ffda5628d69044a83254152a08dd0af38575c3bbe17810520821742cba9fe90efa961543c361ffb0bfa9736412bd9fe9fdf4bfc0416eebb9104afb1fa4d8c651bd27be83585f5a21f2ee3f4c2d7c2c1a74b8fdf4c2df597d258550f0d87fec196acd68e5f4c2e955ad20b5f75c8aad4412bedd69060482da4e22e9031238bbdda43ebeace90b29afba41ac237310b5a828cc1a660bfb0ffd8201c180e163305998206c3c360d1b0b8d821ac3dd60ceb0bed8789c127609630bec8273c3f46e28905ac6fba6174a0a1d05b185ffce0ae43510bd987ecc18e60a7305f18273c2c6609330f99832cc1506090b04f58252c3cd61ec3041c9ce1c2e7a1f2f30cfb8a243dba1e1b0b138258c3f4609ef684895afc3cddace984c485e942ec617ff0ba1bfe4476de0893069382c9c2e4e081b050d8786c17f60c270b5d85eec138e082706dd85ad412c6094306b08598ce0ae16f954e487cbc18b208a52ca2b71a41b520a78fbb4c5d8c3ffe1f8d53c887d7dff223b6f04498349c10360bfb061385ad412c60d6105319c15c98ee1e6f684885ecc10e61dcd0b1982ccc14667d44eeb4c2ddc3e22c8d138836b5a62c1acd69ddc88257b1ad30c0104c4858742ffe1743463482fa42fd21fe904338215c2c9e0b81062eac9a43bea098f433482df42bb20c3b051d858ecb316081b050d8786c175a17ad0fd685d6c153608bb063d82b1c2f920d8311898309416a20b38c334eee4498fa68f506b09ec34c8fe1fb727beaaf443fedf269845cabf4364d358550f0d8226c2c76ec690604950dc3ffa57c4de34c303556a1dc698bd2822946d91ec698fdbb87443e223328c634fe5c4529208010f44a1825bf520a910b4887a443e2e5ad305beb21a4677e954905d3721a62f660a730b19832cc3ed61e6b1724991542c1a081745549ce1c12cddfa9840087a24174a17ff5054858c43c6208b7705482da5d15264550ffe85834106e8aa904ab87b442c86482b05d28595c5f9a098905d285e942ffe17437554a6aa5f8620d61191589ebc6016240b0f0d85a6c16760cbb06bd8361c108e1e470b638571c2e4e1ea70b1cbbaa4138a0ae50be287f150d5227250be49bf242c4a16ed04b687d5df0e21fa30bec962143da5eea98bd287854131217a50bb1a1c842fc6eb21065285f24c9ea38e2c354c2e9419ca164b0b198894335533cd12f617aaa6f18665a306b09698b15530c0104c485d8d8712322b120599f543c365d8506b185c9d3a62970938298ed7c2f46094906a38224c4f9e081b125982d3418760afb05fd85ad43fb2092106aa7a2a6174a08450bf097b0c12e6163306558866580a1e0a9caa482e5b41530ba5701482d942eca08650b32bc0a42f6af7290bc2823bd56a1f7298bffa20a5da529d297394c590c3da29b2904dc820e5f8624f7d222966ca6100217ff0f858322c2c660cb304d985ecc10d60a2b6df887f443d8608c1063aa08c414219d29c10482e93da53df8905d282e143f0a4717488082df520620a1d05b185ffcc8aace2906b08dcc4e7ae0a330f19834cc2c6609330599821ac17d60ceb6d84b90a43f060c4305ce82f8c15ba0c931814821bb9c531e89050e82d8c2ffe705721a885ecc3f660a730b19824cc19661deb04f5879adb612e4290fa187e0c18860b9d05f187b7419260d9304d6836b43c9208a91309824bc2ec6c38939eba5c2448161f530f0d9c4abc8530a1d05b185ffc3d8616dd054182e7417c61f3d05a982db416dd8829fc88b5523e05373b97c8882e95041273b8f014c2e95029298c94564bbb25c7920b697f80828742ffef3f11b98828cc3c660d330459858cc12660b3306598590c3da2086b0fe587b2c19d61eab06da8b9243dea1ec3045ebc503c7930ba5050e82d8c2ffe0b69388b91c5d2202a9c96df88dcc414661e330699858cc12660b3304358222c16160ceb1a3c820e46342c7f130cf6a726143a17ff0bd9829cc2c660cb30485879ac1072347918d09867c3d860cbd05418b893dd931e8905d28287416c60c0305018780d9a2264550b0685afc3da290312ff3826e4f03a0a650f2485944a97d8ac985d28287416c6d4c905018780d9a2217e1692485afdb7e217b30539858cc19661f0b0f358c26414ca672cea64cda6490b2719905d2823943cca096946b88a17c433198c985d285ffcdd72) (ReplayFast.packedGroup 6 0xda704a2a38133c0bb6051ef2a3814192eff00c702de30d24c2e6b0db02c2adc961dd60586d3beb032c0b1f793df579816192ebb90d302d7f0da6b1c6058bd285b9c2dae085f04a2a3c63340b15c51f127a8162f4a0c350b068251517f1f20585b4a2823640b0ba50fd287894124a8e80d102c7a24174a0b630bd987bcc2c961eeb382b8dcc41a660b330675a60143f4a1e250492982343c920be30b49859442d621628cc02c7a24174a0b630bff8ec0419ca0be30ae28310c713e1e48d002c287416c6bbf905018580c116e1f1d0b7185bdd9a2208ef0bf785f85f492705704b882dc42ee217b30b19b1d6377f308010f44acd642c621e31745482e5b17f348d50f0d8236c3d76d4797efc85b5c10be6fc3447c7f7e66c6217a566fc8269c2d2e4401447c737e7abf20a310f5b8f23d11f1d5f9840085e94143ab1f904f4857a418ae0c4f04a782a3c5782a91964fce78642fee17790efb6c7e6174a0a1d787c82da5edf2099d06db83474113a09bf15e091c5da6b2cef98bd2823e5c4c1f6f984008287555f20d15058a85c543e2a1dd704ef82404163a0c9d15e099aa355f317a5597c82adcef3a88f8d97ce8be4186e88f934eb85e9345f3711759aca440416fa0d6306138289c3c4e081b050d8346c1a8e08870f1d830041312e3c93e92a23e4166208b10f2b8355c98f61f3505c6858db11f32bc1478c7c3e78ef245b8d87cc2004174a17a5050e83454162a17150f8a8277c12020b1d064e9292418ca2e89694c85cbc2ef21ececbbcc5e9566b2e549145c71de62f4a0a1d05b185d643ffa0d6306138789c124e081b068d85c6c3fd60d470f1d82d6d12f2bc7915e0bb805a6b208f946bc8267413c6b178c6bcc30bc10020ba5050eac5e41a2a0b150b8a87c5412020b1d064e929242e5e0c65694c8ba2312f31f110bcb91aa362f30ba50bd2af1e45782ee0169ac823e5dcf20c651744a79e7a5321f4ef73cc58bc174ada790bb2821956cf31f4f0bff87b442c8679574d949e5341372fc31041c769e754f27cb729fd821db54f30ba50532825945c9250bb067585bac16660cb3069985bcd98f26d90de3cc300413120b310b98832242f2dcc798bd287de411f2bb490fa7751e61802098905d285e942ffe1641064885e441b4e0c670b738779c192e0997060b82de566b21ffd06b18309c3c4e081b068d8351c3c76d5b90bd387c4415d2f3b965dc8359c3da216437c18aed25b77251bd21a88b924a7f5dbb9dda4946f486a22e49242372ee62f4a1f794cdc7cee6174a0b650bb2821957b720d676b9c8239c130a1766dedcc5e942ffe1ed10b218799d36520db9047c822642fb1d5b9f2dcb8f241acde5b985d285e943ef2d739047382e15d37299b9a63d8799bd3730d61060082624174a17a5050e87ffd50720d9105c885e443f2215c906338779c2e2e09810fc082d2411920c33679c877d42c1a1f35045a8305ca37ab3590f8885e9c16d29031388bb8f2595b24351382b8359c3f660c730f33824cc3e6609eb04a5ae2e491aa0d630f0d8289d91720a1b0f6e85e6cc33e0b3d0b0bbace410e21f8d43586e2e61246c8b90f0d85d1d5e722342e45cc5e9419761ebb0fbd8211c3c8e16c722a28239cc11a09c520b3824e43dca1ed90bdc6bce718721616e79cdfc1418121ffd4b9c8585bae7347c50bd265ce62ffebd390fc68897c3c36090728df8305c17eaeb3985d287ffc16d24c77382ba40c43b9a17b34dac87c242c6617090519950837a731763449c8351c168e1747040d8286c3c360bfb05238309c2bf6172704b18358c91d2172305f68224c111a0ba3649cc20d419698939fc1c946fc182e17a50b0e85d8c2ffeb3590606b8f248c620d670fbc8799db47217230f91a30e419ba23430b2c8786c3d761727043c85ee415a60892ed1cc5e9491aa0d630f0d8309c144e0cbb0f5d85b1c2e4e081b050d85c1c2f3608870b86821c41b1a30b32e908779410398c398b0e8d57c3e460b27066e8286c2cb20c7d0b5d821e3f073160704838206c3c360d2740ec6a0e62f4a17630fffa00e418661fd305e98267c112669bf0b93600e613120ba50bb1bc36565b28ad960ec85b143d8a1e1f06648784dc7b21df50b0687c7d66b2e3c905b482cbd95b2ebd9a3548244418360a1b04cd85aec138e1dd1309078f662eb21ffd235487fac18360b1b10618206c1436171b05fd8291c184e16bb0fa38358c193e17a50b0e85ffc3e460cdd063e879f42cfa5cd90bca822343e3e0c1d060683055c7921fb90597707662eb2d6d8c0ecc8d0c6abe48d4df6ccaf049e0a0adb0f0d85c6c2e8e2343246a8229c8291d6d985d282da58db2a6d9acdfa23638db31df50b06b9365a6b2ee31656cbcfc4725e0caee56cdc45cf2ad8ad984879ad848d51b2d9ef1885e94143abcd90f0f82c741aee0ae9235f6f366bb7ee4d94634a23643bea0ba522dca536411ca435117246536789b27956f26ccaf04d37e08dae26cc2e9414d20c651744a31a43e2217a50fbcb4a6418ed88d9936c91aa3e1b31fff04cfa4363a1b31f11057b643663ffe1ffd2354a4a643f7d80d985d282da4bf7dbf598b0d88525bd319f5994ae8309bdeb3174771cc6bd6615b627af0b8d8229cc8d1b7598fffb5c041a7d97598f0d85c9cc8d1a759a7828a59b8eb31fff0ba585f2c3e5615d5184666d6612e616336c786ad662f4a1fe53b3b62d662f4a0d452b3b6cd6778d217fee9acc2e94143a0b630bffa3c64133a0d9d05e185f0c3f86082304f185a5c3d6e0d1d044e82b8d59321f3f40cc82da43feae95904df8583480d26da4f4acc5ffc2f6a96590ffea2aa520625fe70bd787b442c86a83105d285ffc2f6608730539858cc16660cb3048585eac3cd616fd7f4c65966174a08450bf0b0e642f5e9031263b9c15c2f661fb30439831cc2c660933059987ccc14661df30bc58312c1b160b7304a5bb164ae2678c2f62cc2df57f320ba50fd2829943d121fff642c87c941b120aa917488889c15de1dcd0efc87ac43eb23f48e42cc20043d120ba50fff9064c3c4a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa230f1185e95a6ca15f70574835144caa0c27040d87fac1776ab6510cc8e414810a358325e287ebc11327b85060f6ad966f8a294939f391b9c186a8a64e9b2ca5255cc9936590cc991fbc6cbd16541b28a525fe018365e2b2830d55aca3de5478c89c14fa49ad658bd285ffc3fca0c15057482ddc141a27057ed2a03138acb17a50bac8251552ca0c150574ba5978cca2bc0d4b2c5e951e3208f97532877d514c9d1658bff8230c433235a90bd28251574ca8f19447c82ba58ccaae65840087a24e22e37310618820c4986e08291560941a38ccb177705bbb93644f5dba658bd2823e554caea6584e7b2a9354cb8a65388b9fd5b14cbaa7922dc8dc1364cb0c010bd2858743ffe0be90bf48299c14ae0b0f0bc78213c3c9e174f0baca119416fa0c3304a298084cf8a15d9381ba23e308cb17a563d2b81943d0a9da50efaa5e941866f4195dc8931f4d1ea7b0d33e1781962f4a0c3304a2ab6943bea97a57a0c87de43feebb9114089a3d498fa2e8971e4aed232f4b17a50574bfc043f6dc7a585d285ffc139ab3a5059687cb4191e1fb705b487f84141aaa60d9d2c2e942eca0b2d0f968323c3f6e1fe134ca7f696460a0ad925e2b21c33b4b17a50619ab696174a17ff05bc82e942f4a17ff0bacb9a94191e1ffd70d285a3c181a91a5060a87de456f21ff706b087c443f6e0b6979f864696d06ee418f0d2c2e942f4a17ff0bda92f5c3c36163b0aec82f64182a1f7906b09de643fee0b694b52c7fd5e7e1e6a58bd285ffc141a28690ffb87de5c8320a690574a0b143f6dcaa58600826242f4af125064883644172217910fc88369c18ce16e70ef38325c13021f8105a482325ee4a1de5060a82ba42f4e29497c52aee443fcdf8a5861abe615250a53e90f0d832ec120e16c77f92ac2978b0ad0a58b0e85d8c2ffe174305c9828f41b05ff25a8df8585b7e4b0c270f138206c1a360d470f1d8201d9c01f7258bffa33843fce210512fc87ff43fea0ba562a2b949416d2e2850b0e85d8c634e09b50f5a8786c16aa1ebb06c38791c2e4e2391040e85e4c111a0d6d0449825b419a60ced3e1c9cd5c12fa513906b3794962ec617a73a5c87c442f6a168918d3826d43c36168d06c38dd4c4721f125cd62a3c65c24a6fc37e127849610021e890bd287c0411020a910b48826443e2e7e250fbc8259de44a0ba7751285f9c4bf246a90ffe87ad452920b5519df8cdc48721ea258bff82834d7de69ef2d697c8962ffe8b593e2e85f9cbaa60a0d461282df4b5a5fc25dae2bdf15ff8af8250bd28dc1516b244e4c612cf9e5484a1e1b0f2385c9c6eb22390d212c256c17b61747314e7e096143a17ff061a82835904a169d63a2720962f4a0a1d701282c741aee9025a599a5813c04b28690bd287de54e8a0c76ffe2c5e942ffe0b970fbca2d64f8ba17d705069efabef8b08010f4482e942ffe0c0905b4bc714186a0a0d0ff0b4f14190216310f18822ddc5c2e6b1391f97d4ba78b17a53bce82004143a82c5068a82c542e2a1f15048082c74193a66a934648ba9c5e81b5c5840085e94143a09e90af487e5c189ed151136c91aa43ffa1f7937748a5253c3217f6f8e2c2004143ab6c5068a82c542e2a1f1504eb8277c12020b1d064e8797c4db246a93a3c8a524cd51b6c59b8289b644bf246a90ffe8c69c3c3629490f238f23cdead9ac58bd2829a4182a0ae915e093c1415b61e1b0b8d85d1c2c4e08a74e6260b162ffe0a0d75c887f84f26d9cc596e0abd64d1c22f4158e0835854db2096306518b89d098a0a175862613163d120b630fa2823141a3e1e77054f85bbd9122d091678c6c317a2a2ff450b7b835dc2eee3b054062f05c418edff45e848858fc10020a1d0bffb2244141ad745068a82c54be91d745c94897cdc10feeb90d3a2df174f7d5c7458bd28325c2dee0ae969ac9f1743ef265ead5a2c2e942f4a0a1d0bffa5514132e1eb706db83474113a1f3f4d82a2d6413ee0b7905b4825154db25f073a3c826fdaa8b4717677c65516174a17ff05bcb15161802098951c2828c42e621f31045885b24156e0d810feba8515a28b0ba542c2821152e09a1458bd2825143ffa48d506b18786c184e0a270f138249c3c8e081b050d8346c2e361feb05dd8351c3bb608870f1d8201c16b6ca4544bcaf1e3948b0ba50bd28587416d2ff85060a85d5c3f0ac045238b9c45d2202e3c906ab9651411aee44506b0826d43fb24c7b069e87c63c88b1e8905d282d8d2062705721a8a1e15440a0c730b1987ccd640a094b1d808339417c615c50fb687923808b0c373a34858dbff0b081d06b694afc174a4717388ba4405e70a0d610bab87e15c7920d572ca28235d0f0b0ba548189c15d440a0c730b1987ccd640a9a056fe87ce162c3a09b50f5a92afde50a6b84d1c2c5e955b0a0da70beba6c14128aa6d91e4797c1b5b0b0c0104c4b2214192e09810fc082d241192f9850ff3716162e721e66c2c2ecd64ee71f9858bd2825143ffa48d506b18786c184e0a270f138249c3d7608470f2385c9c10360a1b068d85c6c1a8e179b0f1d8201c16b686850bd382ba43e22168911c8826d4191a0a70c342c5e942c3a0c09614283055250a09b50f5a85f65e50b1fd904be834f419b9928585d2b8a17d372a2858fc285d9b850b2391040e835b4174a17a50bb182da5510a0c1720df87bb476f67c390fa98b32411ce0b8574dcb38043d6a1f7905aa9cd5c1acda8858bdab51e3910b17a56b8282cfd16b29b050b7bb3444128a1ffd536cb4d6491aa25f90f5a87de43c360b5506d78791ce22a7356eb82e9c15ce099705f90282e93ce0be5050bd269c162f4a8b594d82b2c147bcadb05a272b4d63360b17a50ff29a3549e09cb0585d282da42eb2ff010bd282df4128a48d569ac897e43c361e47768283584deaded05eb6c9bd5b5a0b17a50bf287f958c09f5058bd2879dc15d2d4b1044f79416128a2dc11b82a23e30a0b17a50bbb8351415d237055eb87a41754f253fad482c20043d120a310b18878c41b4e08b7717093cfdcd61c1058bd2a78141462) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa2b55b5ab8054148e1e47040d8786c3fd60d470ffdb7ad62f4a71c542f2826d42fca4d65052a8ba5b6d6b17a50efa85834197eb359495a833dc3c8a8ab50bd2823e43f9deab58b448596dc32a6e76c55ac5e9418663d5f15c8aeb03256b0c0971e4b7353456b8fd50b06832fd66b21f11551a833db396b09890bb1a7cd4158a16c5058fad2d62eb20ba50bd2830cc128aa0b505b2ba2d5efaa09772edfafcd3d16b17a5059787de5a16a0ae96e6a825dba16b6585254cb7354bb7da0b58bd2a04d5d37209775f9ac2ba4e7d26584cf9ac2e942f4ab9e54d1a877d57c6afd350f4282d9410ca9b350422830cd626a0ae9429abd063366b17a50619a0cd418120ae969ac85b942bca17a522dc92a6411f2b678c19aea8d56269fd358bd2830cd5a6a0c090bacbf8d35a6b17a5589a82ba41a8ad35974dc85b942bca7cb705bebe4d30a6b977922dc7e4d62f4a1759254c823e4174a45b97482b04d418ca9e78d89ac5e94128adb050bd283055d2c9c135974494feb026b0c097f1ae80d521a9be358bd285d658c6a0c3305d285e94128af4192c9e823e50a0a0b69681a9cb5b8c6b17a50b0a87f94578268e10b1f668d62eb2ca34f51ac5d65546ba0356e6a728d67bca9034c51ac30042f4a161d0bff87ffc112a0c95054a8247c15be1edf0bc08290410ba165d04afae0d416ee0ae90f8887914b5ce0c0d0bd28d38c58529fe8dc1ac30242eb2dcd5681a82d7c2c1a17a50619945dcb9b1d035faea85ffb206b17a50619b2a93406bced505d285ffc16d2f7d50fbfbd754197e160d34ffa3f56d77ee014fbeac5e954baa9dd565eabef542d7e160d29df61f563fca9bd4fdeac5ffc181a8395184c66f562f4a0c15222abff9397ab17a5061982515e24a1df50b06b8f242f4a1dcf047cbcfc511f20d6157ac677562f4a179f04a285ffd6baaf5d58606b8f236bab0ba572a0ba6e43f0a0a6ed2eac2e942f4a17ff04e9829942ecab1d50bcf82515d372e54106069c45b63ab17a5050e82d8d73ca0a030f0182515954a1df50b0685afc3da25fe704dc73b56174a17a5050e85ffc14be0cff068e822747bcaaad505b48305496f209bf0606b551355ab17a5596a8af041866d358d96ac236c19b61e1b068d8586c2e8e46a938e29edbc6049dcd585d285e9521aa1e8506b287e143cdef8d5052f833fc2f5e1f790619b2355a6b1f8d58bb7829bc2f4a0c33646a97495c831c8d58bd283054578208db34df89ebb21ab0c0105d285e942c3a17ff532a82254192a0a95048f82b7c3bbe083f0bc08290410ba165d2d5287cbd62aa0d6105bc82da573ca8b5504a285e941866e418c5aac5e942c2a1ee50ff287da45782175b0fad8206c14360bfb06138266c2d7609c70bff85d0c3ffa0d632ec29736412460ca30efa8583498fa0b5f0ee891c5d2062989504f7831643f467c52d8aac2e942ffeae5515e085d6c16f2081b05fd9ac942d6a1df505bebfc035cab0ba50bd285ffcb5ce0b790606830cc128a9fe8d32ac2e942f4a0a1d05b1b5e54178617c304118297c19fe0d1d044e85ebc3ef2fc5566caaa15413a61f65740a7f156174a17a50bff835848d52161b05bc82da43c3608db0b938af0478024b7969ac826fc188a0c0d05778207d40aa7056d42ac2e942f4a17ff66ca9f2dc16fa0b7904a2bde5340ab0ba50bd987ecc2c660933040585e2c3fe60d8b66f287e944b8df795e9ac9ea84ba89d79585d285e94143a0b630bffb7f956a2ad99506018280c3efe0daf0fbc82de416d2c59566ca9feb42d7e0c0d0f61a0e5610d61e6b0b19832cc14661f7305399e85b9b2b17a50ff28af0411b61e1b0b0d85d1ce38a6d44e2cac5e9413a609455ccac9ebd11f1d99584c485d8d862a0cad055682b242c261eaf2e29a7a554329e19594ae9c713432b17a5061987ff4128a1fed15c8975133d2b0c0105d285e942c3a17ff0ba1829a42c2a1ee50ff292be43bea160d05bc832fc8e2e9031388bbfc0416fa5d4538eb8c8ac3c360ca333ea8366c3d7615c706b18248d312a1def062c8318c2fb20943061d824ec14f2081b0b8d877441a8e0c070530833743c7a16b4cc4ac7a256e2a4351382ba6d642f661fb30639858cc12661f33040582a2c2f1609eb04a598235cbca0b7104b8881e56bca1e48db8ac2e946e6216e105b0828cc3c660d330b99893e42c660933059987ccc2c961eeb510287e2c19d61e8b3046833e4f989c3158bd28d8c55a2a16150ff2830544f5e2bc0d68ac5e9469c609453e92b4d636a2b0d610bd2b64543cf20a150bf29714dadb2b9158fbc836bbb22b0911235485c443fd60c1b0b0d82c6c10360a1b0f0d85c6c19360b9b0f9d82dec3e0e0a4706638771c184e099b0b5d8271c11b60b3b0b9387d1ce38aa8150b0687cd46c6209890bd285d8dc82a16150f72877943fca0ce90fb48af042bda0b510ee885ab4102616130f579848414720d63685287ce41632087104c68228bc82b09890bd285d8db02a0cad05569b29bb02b17a51e00ba056128ad358d40ac5e95ffcae015197888e4478020945282a7805613121763065682ab48f7dffe58bd2858549e09dfe584c485e942ec60ac50b6287b142e920cc90f0982cbc3ef2ebd905d285ffc16f2ebe50f8f85835ebc9ebe58bd285ed43ffa0c3304a28c8ac481667d50f0d8358c2d360cbb0b63b42942d9e1739069c8346416a1cde58f02885bc2c09f5e5b4ff87c7b6bcb0ba50fd2857145a09e5e585d287e94d10a5ec2c2f2c30059dca161cdcf2c2e9413a60a6504b285d9411ca2e49285d87dac19d616eb0b1982ccc19660bb304b98582c3e960d330b5585bcd6dc9cee58b1d87fec2e8e73c4db72c58742ec6e0e504ae8357412060d030b81aab944332390521d1833bb55cb17a504a28a525d9ca0b7d1ad4ab9942e7e6eb90f7b9b6443e2290e505d787de5d1c9ece58bd2bfc057722173f375c87ff4a37ac4e5487287de4175dc4e58f7b9bae43e2251bd487282ebdd1cb0a2f37a38786c1b3608db065d87aecbd8d90e58f68b0d23c1cb161d0bb1b8d942eba) (ReplayFast.packedGroup 6 0x1fff6916826741b3a169704cb87adc1b6e0a5f04ff8d8c53f1a1e1b0b938f00516b2ced504fb748b6174a0a1d0bff87ffde05a169d0f4e87c5c192e0ab70bcf85bfda06216bf05bc85e9418668b590b7bad734174a08450bff82fd5905a53e90f0da9d6410fdc82d8bd2859154009f02d85d285ffc3ffea0cd04e98574c3ba60a6504b285d943eca08e51724942ec3ed60ceb0b75858cc16660cb305d9825cc2c16098b04b5834cc2d5616f359e682b9c3dce1ed777c68267b679b0801050ea3335259abacd66e687ba413d20c6745ac85eddeb9a17e1066c737371d9ad5cd7ae6c5e956b9b0945655275737e39a219954e6820043d12647f0b18824c416ae373b1a678348b539b0c912d69b40c5f719f1cd8400828742ffe0d15058a85c5413ce1de704ebb40c4acba0d5f06bb82fd42fc25650c766c5e943fca903573668779d7db1e6cda9f48786dffca0c9106d3a4d93759b17a50bff828c4134e0c570eeba913415d217970ffaab993259b17a5060a85f942eb2cccd6e668315d9549dccde552828c4134ed36566c6733363baecaa4c666c5e943ffe0b170b8b85cdc3e6e1f8f0b6f87ff4128a89014fc6bd6d43c3608db3e8c85ffc3ffe25b35ea682bdc181aae64d066eee346c620c0104c485e943ffeb74d0b20857242e2e09457ba6c5d652069b74d8fffa3e355a9a17370f9b87e3c133e16df0baca7e343c3608db0b938f794c8d289010ffe896cc6456bd4d057b85ffc181ae3c96aba6f53684f6168905449cd6ca9b5ad4d8600826242f4adf8d051887b2418ae1dd706c0821041a921f495726830dd529a1fe538c26a537c29a3c010b938786c2c761ffb0ba3b3803c29b53e90f0d8791c2e4e1ffd5f92858dd3c9b0bad247491efb5c9b17a50b0e85ffc2e8617b54a26829a42c2a1ee50ef287f9415d2179748808303566b2471712058786c2d360d9b065d87aec2d8e15c705a8b5135a06a0d570ee8a40c5568a1e570491b42943e72093d644675136d28a0ba4ca26c5e941866a44d8bd2825142c3a53e912fc8786c3c8e172711c8820743ffa27890f5a826d47cf20c270bec87f641036097d069e95613bf1bef8d4d1a67e362c36a38cf7c6c2b5c121e1e1f6cda63e362f4a1fff04d382b9c162e87d50bd29c065d02a17a4fdc6d22142ffdbb8d8bd2879e4142a16e50af285f942f4a1759047c8599c791e1df741c668e363ff617476f5a60e363d9e1e574ec6b2a94c6319d8d8fff87b9d696a099ee6c6c26243ffe1ec90f9b88414dded958d860082624174a17a50bff87ffc3beaf90d051882cc42e621f310b6487b24134e0c570b6b8775c3e6e0ab706db8360410820d490fa485834186e0b7959acbea341aae72bf0bd2830cc128a25b371e4af1e3f51b17a5045c87de43cae0ba50bd285ffc2e8666bf4046829a43dca1de50ff282ba47d8e17970f0d91c5d2062ff0175da85a6c1b3608db065d87aec2d8e15c70bab82d443ba2aaf9685287e1412461f39058cb2237411a0ca34c4a8235c18b21fa306319f14b411b5d854fac8d9bb011b1e8905d285e942ec6c50d0bcb82da48e2e90317f80baed416fa094557ac8c02c4816a2f90bab8786c3f0a1e470b93a7434144a1ea50452a45d4112608d70ae285e4d440a1e490ff6858cc2da24856ce86c5e943c2a09c548bab943411ae0c590442ac5042fb1e50dd102858cd6409c50d8bd287915d569f90d860082624174a17a50bff87ffd73ea0c9106c882e442f2215c906d38319c2dce1de70b8b8325c132e0b490464830cc2c1aea05060b8248c16f2b3590ffe82515941ae80d0ef28305448161e1b065d85b1d6149ca0d85d282d942eca08654c068902c3c360cbb0f5d85b1da14aa28505d285e942c3a1e670b9c82ce43f8a1767049e8261411ce30296b9c976141ace1e271937af6e3301bf00d0bd27a0362f4af3f50bd3ac035e01b08f90f336c0364b66240b0b448786c19620cbb053d85b1da14ac5850bb1827143f260c250bb382ce41032080504c58362c2c6609330fb98242c3ed60c6b1744820e45c92738722739f613e7eb0ba505b4bfc048e2e903175dab8f241ace7d250f3390ddc6016240b04738786c2ece0cbb04238791c2d8ea20520b3858cc138ab20548ba6e7d613120ba50bb185ffc3ffedef505a282b142d8a0ae7056b8243c3c3e099f0bcf8297c16f2b4b4ef7ac5e9599ea0c330b06825142f4abcf50f3c83054df8608010bd28287515ea09e90af487e9c3f2e0c4f04a7b27e4151d8af58bd29100545ea09d70befac3e41abda2f5a7ce85e948f2a3c8f6cda6f3d66c62ecf5042fae653d9ebd35957ac8af0399eb0ba50bd285ffc3ffe16ff04ff82c5c2e6e1f8f0f4f85b7c7bca0b796f3a829a42c2a1ee50ef28305541eaebb5057babd6484f5a0f58fffa1dd501b2647f057b886652e02427b0f558786c15b60cb30b8d822cc114e390577ac8df2ca1b187758bff87ffc3ffaaf5919158902c84f61e1b057b82cec197617276aba822e42c861ed179f8858e46e620a330b19820bc2f66086b0fe887b0c10a2c230eabac30043ffe09af33ea8358c12c6b17506a38206c18761fd90bec829643e820d1904176c5d63ffe355f0fdf645d6174a50bb06728592c2c660a330fb99e85bbceb0ba50fffa698418120b69318cbaed514ea17b559acb69d4c8d217270f0d94a15c79209aeed3ac5ffc2e86240b0f0d82c1c12198a758fff82afdfe0280d905beabd65f8ea64694e94bd1d3f8eb1fff0b9387c9c3c360d1b0ba38c094d0ae082efa3ac2e942f4a1fff18058c8ac48161e1b0f6d832ec2e4e16a776da87854144a1f6f0417a01d4135ef3f11b98b4b04146615c56040601d6131217a50bb199f543d4a16a562808358c112617c90f3682e4c1aa2fb010b9c87ca41a320bb9063885f64660a179af5dac2e9414ca09650bb28b924a1761f6b067585bac2c660b33065982ecc12e60d330b79ab993db6b17a504e282b95a282ff00fadac7fac2c360b1b040d8786c2e360bfb061385c9c3e8efe00ecdac26242ec69cb5065682ab4127e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xae91f4bb4d631cbbea5d0aeb85f5c2f4a0c330596825156e5a46a90b0d8f23c3c3608db447c7a97714ba091549f68257b14bbb25d0f2fbc7b364bb936d040085e94143a0d15058a85c543e2a0901058e8327418660b2d5b9683584529217a504a2b2354c351e45d8f2f85e94186642490bd285ffc141af05d06bb82ba41a8a902569ac7c176174a0b690ff085e94f5520945447c9a3842ebdff9d8bff87ffdb63adb9d05188269c18ae1f370b5ba5e750da21fd6cbcec30d57a3a0ba50bff82da4ed7e1ff575da76e763ffeb59d0fd387e5c121e170f05c787e3c149e0d4f400e8223c165ab72d05d285e9418661f110bdb825148d52ec1d5facb7f036b3b161d0bb185ffc3ffec19d04ae835742e261f13044b832dc3dfe899d436885cfb133b0c35660e82cb42f4a0c3314a4bfc04dd71c19d8fffa1a742bfe0b170b9b8267c3dbe177f5b4eadd64186a831cdb4eedd642ffe1fff045682bdc3feaff00c34ef2a74122e0d37056f82bfd0bda0c35618e72a7610021e896f8e858c43c620931062482b5c2bae09b70bd2830cd993a09cd0596b07b42fadcc9d8bffae2742faec49d45ac82e5c3feae8a9651a712763bea160d5e76820db713b17a50bff830d4141aa09d684eb0414146e1fe52c1b742762f4a0b970574b5813413b17a55f8e82e5c1a8af74cdf8efa2a5eb99df1d8bffa9c74f97e86d1718eb37b51bda17a521dfb9fb41a8a15f6d38efec743d2e0b2d42f67ec77ae020b2d46f676c76180209890b208772418cec5ecc58ec5d8c2e261f13044b832dd73c9e31dcb36830fd9bd9c31df1f6824fb063be26d740eae0737a3bc61d770e774762f4a161d0bb187ffd123ac11d068185c0c2e261f13044b832dc173e0a5d050987bfc15d2172d5a0eae795b35a941cc48ec5d8c3ffe09130f4b826dc18beee1d0aff70477bc3a0917069b85a7d8839de1d8fffb50756e59ee1dcb0e85cb5ac3af21d5b968337df839d61d848aa88732c3b0cf705bb8a5956e59c61dbf82bcfb5c43a8a1d750eaa8757039ea1d8f88835db543ba21d2629b66d3143b1f110f7b7c87613121dc90bd385cb56e59e21d8f88857db443b0be705eb830fdc839fc1d857fb1073783b80d94b5285ffb383b1e1f49b67b076186a0b2d5336730762ffe17b50606abdb3683b60d74060750762e5ac66cca0ec5ed5f4d9e41dc51a85cb416edc41d8fff82cdd06da177edc0ec7ffda1b1d81d8b9687c456e59e81d85d287ffdc4dac01d0f4282e1417de46a90b0da5d649989c01d9ef2a99b3003b0c3541307ffb63c5a912d23548586d2eb29298d7f6c5e942c3a0c330596a2fb42ebab3ed132a79fb62f4a161d061982cb517da175d132a857dd6e5a0c271b808b69b17db93ed49b67cfb63e221796d9f6edcb4977e0c26c9f6c2cb51469e3ed8fffa4db42efdc3edaca282eec2f76081b050d8309c168e0b272862737b7146ad9b4c6f6c7ffc1a7e095f0b9f824fc3fae08bf78f6717b6152eaeecc2f6c2e942ffeb1ed04af85cfc127e0c8f0bf382de5e3db25654e5a6c7b6174a17ff05bc82834b5a67ad2e0f6c20043d1216310f18b8b84e4899eed863b87de56721aeed8600826243ffe1e4104a0832442b920da70b7385c5c192e099706cb99084174a17ff05bc8a52505da0c17730287f9c2c1aca350bd2830cda28982ed8bdabae455ed9bced85d285e956e5a0d6144768274c14ca176504728b9243ed608eb0b19824cc12e61f8b0f0482e5c853a0d45634c8815c418588edbedf830242f4a0c3305d285e9577f20b69651a825148d524cc52d3182e143eadaf6d84c4aa5b58eda09c90b5b87f5d220217970b96a85b38edb176355b685c4c152e173f0596a44057ad9ab6df9b687f9d2202c56cf9b6f8db415fed36d849fa4db6165ad9b4f1b6f0db582dad26ce1b6c2cb44ac9836d867b85cb5b369bd6d8bd2858742ec69c6d50b6825741a061703052e8284c3dee0ae960b6a19b38adb09890ee482a5c1b2e17a70b96b05b52259a96d85d285d941312816d04e485adc3fae0b2d50b6edcb582db0d6128de605b7bcda1fe712b2a59b3bcdb09890bd282cb52cda1dc9054b8365d6e5a094574dc659b738dabc6d5cf2699b7d372b72ce336c24b43f7d866decd6be9b62c3a176369368257412060d030b818297414268c6d0b9f749b7b36ab72d045f789b63ffe1eff0aff85dfd225a0d3ede36c23fc15fed9b4ce36c7ffc133e1f9f0b2fbbe3318db17a50bffacd64181a09457236c2e942f4aafad0f7b82da52202471705be830cc145e08f905d2828bc19de1f8571e482ebdb95adf2d0ff78258c1ac60ca30491bbeb720629894d7d6c2624174a17a50604ae6b5075a0c651744ade4416fa0c332ea98258c145e3c15114ab4a6410360baf0bad87f1ca3cedcad0be482a242de21662c1d6c5e9418661ffd051783004174a3c150677bd2b4130a22950ff78206c46021feb0fec85f641a322200dcd6f46b42f49d9ad8bd2877d4c1ae160d59acad2b43dee1e4548d6746b611f20a2ec8d6c2e942f4a0c330ffe828bc11f20cef6956831945d12d29905d79bd1dbe5adcad0f0d8258c11b61f7b06c38791c18fecaad060d8e60c143608270b3172ab61802422106ad8346dee59d2ad85d285ffde95a086504c287fbdb95ae72905d7772b62f4a6f470452831643c361ebb0fdc7d2b7b7724ca6da56c2e942f4a0b697f80a40c48e2e0b7d0517b8f241866094538eb823e4175e0ca306779bd1c3f0a1e1b0f5db7cb41ac609234c4aafcb69c0a1feeef96c3004184e1e27040d8346c3fd6f72d8f1d8cb936e5b0ba50bd2858742ec617ff0fffa44b43b860c23051182c4c3d2e0d9704db82edc1a9e0c5f0fef877fc2bfe0b794a96877d59a5a0945769682da4852ded2d8bd2b44b42bedcd2d8bd2829a43fca0ae9214b857db2a5b17a50bffb64b414d21fe50574ac4b42bedd92d85d285e94128a63e70afb82da452924296d896c7fd4852dd12da04b9cf9b225b1fff4ac6bd8b4168a16e70b6b87a7c2f4a0c33568294fa43c36a759044f7d8b6143a) (ReplayFast.packedGroup 6 0xd9f05cf8217c18bef103068f830cc16f217a50bffb540c15fa35a904a2832ac3d561633065985ecc12e608b37c8182e942ffe0a0d18b0ba40dea0a435530bb7540e2f4a17ff0bac82514141ad9037c81caf04d1c2089eec81fa40cf88a78c2f481c2735954a98b10ae6bd413e2070c350bd282cb4186609457098adcb382071fff7b7e827353c06602104276780e3ffece03321085c5b9c071fff5b01900843e6db60385d285ffd4c0608ff573e6980e174a17ff0fffba80c3dbe0bdf061fbc5f3d4070ba5050e85ffc3ffecefd5601826743b860a5f04ffa80f43cf2097906bc85ebd47fa0b2d0f9f6b00e3ffe87fd0b7f857fc162e099f0b6f87ffc2eb2b803069f87ffd4101b80385d285e942ffe1fff061a825154ffac17104d7825e5ff3a35a9065585aac3d5616330599832cc12e60cf3045987ffc3f7e1fff069682bdc496220b1453069ff63cf28f7d7fce61ff6174a17ff6dbe82e942ffec3fd057387a5d407a1e7904bc835e412ce2a3f51fec30d51721c3fd85d285ffdbbfa165f78be777f6174a17ff0f96a7bf4186a0a2d7cfe857dc2deea03d447e879e412f23de540627e7f6174a17a5050e85ffc2eb2094570fe877fc123a1f1d7e6e825e54db9e1fd85d285ffc2cfed35d0f3c825e582e20aaecf7ecd8c5407a0b2d045f73bf63ffe72210f7f7dbf6174a161d0bffa15f5a5fa0d5d05ae8200c152e16b70aef82ffddcfa1ef705bca1b442e7e8a1d6e8e74bf6174a17ff617e85e3d5cf9c2fd85d285ffd39fa1f0f05a7ad9f339fb0c01527e82d043bae0ab706dbbb9f519c21fd779f6adcb349fb1fff63be85bfc13fe15ff0b8b8267c2dbe1edf773eac3f311fb0ba5473e85ffb61fb0ba50bff87ffc16f2ff9d6fbe82bf5c4dab81d069f77df63ffe8f7d7136834fddcfab81cc7bec5e942ffe0c3505068c1a4f3d61f7945c871df6174a17ff5ebea6df5b6fb1fdf78be66df6174a161d0bffa0df42eba1dc30eff82de50da208bf6936bb9f5c439837d85d2bc5f42ffdbd7d85d285ffc3bce0c9704cb8365d8afa0b790604b95f57a3a1fe6f2bec5ffc141ab8bce2beec5f42f4d857d85d285ffc3ffe0c9104d38219c162e08970f4bbc5f616f2a03cd8bec2e942ffe1fff773e8779c3bae1f0f066f85b7c2bbe1fdf673e7b9f67bcad67cd73ec2de5c579ce7d85bca87731cfb0d79057ebfe736cfb0b797c3e759f66c620a1d0fffbe1f534faea7d04018325c156ed87ccd3ec23fdc579ea7d8fffa29f5a4fa1f36c53ec7ffdc4fa1eff693ec5e941866b87cf13ec5e942ec617ff0fffae1f418661fd305e9857fc2e2e099f0f6f8224c2e4e1e1b0b0da1b443ffee26d2354834fbf0fb164f59326e1f65292f07cec3ec5e7c3bbe1dff048e87c754dba16fef83ec2e942c3a17630fffacaf412ba0d5d04018240c1a060b030b8185c4c3e260a970b5b87e7414ba0a130f7fa2c75ff3a0b7d05b4b6ef57722173eeddec2e94186a49450bd2a5c15ab7a60d7238bb40d4175e7d255a5691aa43fd60c1b040d8286c184e16bb06b18258c12460ca377d6afcb3ab7b81bd4b5e91aa42e221feb0b0d8206c3c360afb05fd8291c184e0c1d040e8358c12c6f6bd05a69efa4196a088d06aa606f6180217a5060abff943c36161b0b1d87fec8d524b52fb5ee5af48d52a6bd176765af70182687f723669af68d5209110ff58306c10360a1b05fd8291c2bf60c1d063f822359271b2bdf15e82e9416d2bcbcf15ec7ffc1a2e0b370bbf82bfd4079bcbd8fffa32f417ce0bd70f6f830fd1bb98cbd8fffa12f41b2e0bb70eff857fd7722afed045f612f7a17ad8bd46706e2f7cc0a8ddcec5ec28743ffe0c97055b85e7c123a1f1d5d6e85bfba17b1fff5d9ea7cf57e7aa1dd0b7fa99b41a7dbf3d864ba99b43fcd9f3d85d282e15ee7a8ddd064bb1cf3ee7b1fff0b8b8267dc4da0bef4860834fb8e7b8ddd0ff3a4a156e59bb3d8600826243ffe0b310b9887cc4116216c90f6487cdc156e1fd77fcebaed56e5a0b7d06b0b5135783af20906abb0fb56c7a08d7649e830dc2c6e463105d685e54131a1f0704438206c14360d270513a7933927b4717489eb04f4ab4a3929481e644f6146616330bd99c15b827b1fff2f52b78f498ee1dccef1ec5dc4bd8617570b5887a2520622b7543c26d8f6174a1df50b06830dc8e2e7057481890d4498ee17b30fd9831cc14e6e3c90b19824cc3e660cb306aba6d6414661df305b5827ac12961e6b61f68235c170a903d7c1e85dc4bd8616373470aabe41246608d7eb885d5bf07b0a1d0bff824dd9522aaf90491bbeb43e7a09a305ce8310c60f1903daf52bc9842eada03de7ee8245c1a6e0b8f066f82b7c3efe0cff4670b4db39fbb080105d285e9547ba0a810fd387e5c121e170f06278253d003a088f6c0e85edc7bca0c330596bb0756e5a0b85235493314141da3dd8bd2a377414be083f061985e94128acddd2c22a98139bbb723715e06377610021e8950ee822042d220ae70af387c5dff3a0b7d64ee85f9c2f4a09457ff68285b93bb0c35751285e94174e38450574b52c4142da1dd8bd282875b9ba169d045b85e7c3bbe091d0f8ea9b742dee0ae9061987cb41a8a4f9d720c69b761812badd059f82cb5d469badd8bd2830d4186617a50bff828347bcafcdd1894b898411f282dd15e09a38410fd82dda222b9063f9bb17a55c8aa5063b9bb17ff5a6e82b5c3c3e091f4368a7074163db4dd8bd285ffd1cba0c356aaea6d7576baff9d1ad482bf4195616ab0f558f7942c660b33065985ecc19e608b357ae82ddc18661f2d0574bd064141a28692d526bd762f4a0c331c2285e950eba0ae90f96b4d643ef208f93a3561d762f4a28694f766ed761002cb5d050e66d7610020a1d69aeb2d76122a0b150b8a82c75c8b9d35dffce8d6a4195616ab0f55858cc16660cb30bd9833cc116624b1105885ffc141a5bf335f77557610021e890bd285ffc190216310f188575dff3a0b7d1ad482bf418660cab0b198251412e6de5d1c16a40d43bea282d7358aad655209de5d8bd282e5ce48a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa4f06a7bc5f331071e8905d285ffc3ffe80830518829241b4e08570b9b832dc136ef17cc041c2e942f4a17ff0fffb040c168a0ce70b7385b5c1a1e0a1f0b0f85a7c3d3e) (ReplayFast.packedGroup 0 0x174a17ff0fffa620c2dd20c67062b8783c3f1e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| pos 22 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 60 ||| pos 72 ||| neg 84 ||| pos 90 ||| pos 103 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 22 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 60 ||| pos 72 ||| neg 84 ||| pos 90 ||| pos 103 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 22 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 60 ||| pos 72 ||| neg 84 ||| pos 90 ||| pos 103 ||| neg 124)) (b8 : f 8 = true) (b22 : f 22 = false) (b39 : f 39 = true) (b42 : f 42 = false) (b45 : f 45 = false) (b60 : f 60 = false) (b72 : f 72 = false) (b84 : f 84 = true) (b90 : f 90 = false) (b103 : f 103 = false) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 44, 79, 84, 90, 120, 144, 169, 180, 206, 249] := by
    by_contra hno
    have : (neg 8 ||| pos 22 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 60 ||| pos 72 ||| neg 84 ||| pos 90 ||| pos 103 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 44 ||| 2 ^ 79 ||| 2 ^ 84 ||| 2 ^ 90 ||| 2 ^ 120 ||| 2 ^ 144 ||| 2 ^ 169 ||| 2 ^ 180 ||| 2 ^ 206 ||| 2 ^ 249).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h180 : (2 ^ 180 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h44, h79, h84, h90, h120, h144, h169, h180, h206, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 180/2=90 by decide, show 180%2=0 by decide] at ek; simp [b90] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

end Packed33Bank.L0Data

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
theorem Packed33Bank.L0Proof : Packed33Bank.R0.H1 := by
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
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u0.mpr trivial
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := Packed33Bank.L0Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L0Data.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b90 : CertH5.Sinz.extAssign p w 90 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, false, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b22 b39 b42 b45 b60 b72 b84 b90 b103 b124


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x3ee0dee87ff03ff607fc1bfd05fec1bb813ba03fd00ee076e877f706fe02fe823743eb81eba09fd80d7035740aba095c01fd0f2ef032e0d2e8717031761efc0efd0ecec3d381d3a1a9d054e037e86bf7078e0d8e8347412383c3a0a1d82bf00bf417da01ec1eed0576f873f013b401d80edb02b6067e839b6066c1a6d0e36831b011b41f5b82eb013f411fa03ac09ad0d56c155801fa0cad02560f9682cb7834b014b43efa1c2c042d07e6c0f983b9a09cd00e607be81df70166046687d343a980a9a014d806306df416fa088c1b0d0f7afc06f83afa06f41af582bd00bd439eb067a027a86dd416e83aea0d75c0ae812ea017506be073a819d6057c097d053a809d031d408ebc10e800ea1fb407b586ed02ed4076b00be0eda836d40b68136a01b5c1d680d6a1e7d073e0d5a82ad602b40cb5045a87cd03cd40e6be1b340b35019a0e9ac0a68126a0135838d018d4346a02341c35061ae04340835001a87f503f540fab0dea05ea80f543ba81baa067de09d401d50f6a83b501b5415ab016a066a803541ea834fa0355c3aa81aaa055504aa00aa8395606541a55052a80950715418abf81150215400a81f2b03ca053e82e560394027d06ca816502654032b87a503a540d2a1a940a95014ac3928192a0895078a038a86c5782c500c543a281a2b0f0a030a82856021408150ff283f901f9437cb80f9071f43bca0de40ee50572c05c819ca0f6503b20db282d97c1ac80aca0964016583990719418cb0fd207d281e943748174a03a5c3b4818fa0da5023e02d28069606a4087d0552872903294094bc1148014a1f250792039286c960b24032502928249004943c4b8389001f40c4a0a2402250212c1048004a0fc503e20de282f17e03c41dc502e200e2c1d880d8a1ac582b100b14198a04c41f450fdee0b4403450ea28351015143c8b03220d22829140488388a0d85e0584098500c28321012141f7b03de0dde82ef41208020a03bdc3c081c0a06050ede06de816f61ff807f902fc827e007e43df3e0ef80af9017c067cc09f001f21f7983de01de436f20b78037904dee1d780d7902bc805e079e41cf30d3c013c811e410f000f201bde07b803b902dc806e07ae41d73035c0d5c80ae43970197204b9c3d78117200b90f9c079c83af61d380d39035e814e024e40273fc3c701c721abc0639828e008e4157b015e0e5e830e408701fb207d9c37b017b203d90eec06ec87b6602d804d9046c8036039640cb3c34b014b202581c598316011643f3307cc03cc86e64173007321d99c1b3013320199065e034c86a660a9802990e4c8326012f40933e08980f19038c018cc02301c3208bd868602864043200bc0819000ce1fe80fe903f482fa07cf407d30ef406f481ba435d015d202e9e1ce80ce9007483cf01da436d30eb406b4815a412d03cd20e69c0cd034d20a690e34023481cf61b3c1ba90ed4816a07aa41d53f03540d5482aa00aa61ca80b3d019ec01503e521d2906940294824a700940f14874f4145018520429820a07f241f920bc803c9069ef0ee406e4827240a7803921ec982b200b243e920f4807490da4e0b4803490ea480520192434930524012487124189008920849f07c403c486e202e2603881d8906c4c0b10131201890f44074481a270d44054480a24391019120489802207c241e1207081b090184f0e840684878240c1008121ff183fc01fc417e21df00df104f8e01f01ef1049e804f023c401e303b806b8805c43ce00ce20a71fc18e008e20870007187ec078f41f6303d80dd880ec43b60136201b1c3d601d6206b1071e0d5882ac602b00cb10258822c002c40e63c1660066209300131878c018c4346305180118870c43fa00fa21bd1c17a007a21dd1031e06e88174609d001d10f6883b401b4435a3e1a3c02d10e680668c0ea036a2035183540154402a20e5006510d28e0a5002510e288314011441f2303c80dc882e440720147a1d91e0d90059104c883a401a4435230e880688824440c2004221c11c18200822081107f003f086f860be003e10ef082780078415c3f01700e7083380138608e0023d07b0c38780ec20b6101b00eb0835870f3007308198414c004c21c61831806e8417421da00da102d0f061e021e87a841d4035420aa180a807284194204a0083d0050e1f200f21001e81c806c84164301900e9087084184008420821f00100fe083f001f0603c01dc102e0c03803d820ec10d600160873070660026087f74118001821f4183d001d04368203400d4104a0f00a00f20839040c8004821c41831001104108200401f8107c0e03800d8102c0826003a041fbb03400040874041a0010020001ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d158e72828022a2b0449079d816ec09760bbb02838375c0b0e0b890b0282f72202b05b9023c85f9615fa0fa28df2c2e2429e214308ef2c280413da0b8902c48377416820a09055683bd239cb044102a0816e231cb130905ff4439608920ed302dd859a417760e5d02c3813dc28621a990264459961f56056b0888449960802046105b08380230cb1039070044196247219088fd2c3f7417fe1ef907ec857641c260bd908d2c29f41e060e3c8b52c3b2c17960ff3028582aac1cb61ef907ec47c960ac60e3c8b92c10041f1217c107648380416e205088892c3f6c37311e2587ee82ffc0b7a0ae30509470961f160e4b07f982c2c1bb60beb0dcc81252278b0ac90264477161fba0bff05f98382c1e160ff302858122c15560f5b07ed8156c1fb21b99071e829f40a251d4582008116c0ab60ff3024583e2c1e160e31024883802288b040107ee82ffc310a0e310248838043b0b0bf3070583c2c1fe6050b024583d6c1fb6055b0dcc87ec2310b0fdd05ff83e2c2bb20ff30551874223a0b0e0107ec816041c61110585f983fcc1d151605821481322340b0aab05ec448161d960bcb07f98142c15560e0b05ec810041fba04590b08838f422320e008f7cc3f7417fe04c3092c44be616a20e008e7cc100415ca0f690d3c83fcc1f16041b09f8838c41eea0b75021082e0409a213108d3cc3e241fba0bff05f983b2c08b60ddb05a486e643e720a4b02a5857640a16048b050d83b6c1eea0b750709862e608fa0b03071e47ce608020f8909f8838c41ca204a9070082e041d020f75086482c2224730fdd05ff82b0c1e860e3c881cc394416911fd987478283c321209ee89ecc2ffc15c60eee8aecc2ffc1f16054b07f98122c1bb60edb082c47366081a048c8a6cc2804087a09e906f4810e22eb304d1051846d66153a135987ae827723ab30b1d026e86566099a05ac88acc2ffc1bc60b2905c883d3224b30ec3071e4716609a20b488a2cc293417fd185987c682ffa20b31b99028947e66177604f68bccc2ddc14651b99857282b4c17fe0af308f0466661fe6053a88ccc2ad41c011e9982b983d722d330e5d051946a66153a0a32894cc56a40a251c9987c482b9416d2056905a447c660a0e04bb025346c661fba0ad305ff8288c1c460fe2888cc38641fb11e19858d82e6c143a0b0c890cc4a2415791c19829c84a241f860abc880cc2f0c15791fe982ae813222fd30bc1070046fa60a9a0bfe89f4c12a416911de987c482b941bb60a3b07f98122c13d6042b05a483a94092918e987c482b6c1db6050b02458132c0a961569874483b241c6111698200875441c011669879d816ec09760bbb06eb813dc358110698a1483f4a3f530a0b04ed45ea635120eda8dd4c2ffc1eea18710289456a61fe60f5a8cd4c10041f020b81074487bc41c6112a987f58175239530e810748452a615760ebb0503442a608020fdd075a828841c7a0a89022d864a61fe60b4a8894c13240aaa1a310543468a61fe60bf28914c38041ce20b488a14c3fcc1bb5182987e98122c14751fc982008398409c20e0089e4c10f409fa12488ae4c10041f420561070047b2615ca0bff07b4815341dc20a8907ba8432615960b0b070d45d2617fe0adf0287827fc0b5e045f057f8113c147e130907f7449261dfa0bb28e24c10e41df20ab9079c4412615be050f04ff816bc08be0aff0227864241fdd118985728281417fd1689874c82c923513048b02a544a26087a053902c1810e231130bff02a683b8427e216f107ba44c260a9a19088e84c116c1c791509879c827e2321311a10cb0873842c130f8b02a583fcc0916045b06ed83b6c31211ff1871e83fcc08b51bf182d283f4a27e30ae505ff83da41dc2054d051847bc635e204ca8b78c286c35e3050b052544bc6177605870264453c617760f068c78c10f41506048307b945dc61dca0ed3054383e1c09760e7b02b38375c1dee055505ee837741e3a17308c38c2b6c0a160a1a8fd8c38f4154605128dd8c11241dca0ed302c383d9c1fae04f70a18813241bba046905ae815540b660a328f98c2dcc0aa9173185b9828ca36630449077283b4c16ba046905198155416ee1a31825d8159a24630bbb07eb470c616ba0a328a18c3f5c09ee1e0105ee47f461e9a0bdc8be8c10041f120ae5070082d2408420569051847b4615220b488b68c396c0a160fda8968c11241dca0ed305438291c16ee10908ba8c5c441dc91b51825d8375a26a30e330519475461fba0ad305ff82fcc30a219608b28c3f7415a60bff07658468430a30ff305118388c3901179182d2815e237230ae505ff843041c261fe107f282f6c08760a0b058582dac1cd616408c48c4304342110918264828cc2e230df107b2829a2262304010d0083e222a23040105308790222230b390f804784616720b788b08c3e6417b11a1187ee82b4c3fc20e230f7084b041fa51fe1857283f7415a60bff02098384c144611e1877983f4a3dc30fdd056982ffc1c4616208e70c10041f120ae509d0838040aa20a6105188608416d20b488cb0c2b941fba0ad305ff82fcc1c160f0b07f98142c09160f5b07ed8156c3a4113a187c483d842f82182105a44468615ca0fdd056982ffc1d960bcb021583fcc0a16048b07ad8396c14761d21886083f4c1de612c107098588616c60e3c8d10c11241dca04e905748132230430ae502b483d44146117c1857282da41e220e308ee0c141c1e0e04bb05dd82ddc1fae1ac18f008377225830ae505ff83bcc094605128860c2b9417fe0af302718384a26830a0b024d475060b120b8907f8845061f620f008f20c3d841c011641859c815e234830e3d07008156c09160f0a8c20c15040a711041821482f723f030bc3071c45e0609760bbb079d83c1c2b030f0107f88162223030a0102dd83c1c1e020bf102c4472061eb604128a40c2b94084a0e45024a47c0615ca0bff0202839e226030ae502d282ffc09c60f788880c2b641e011e018772848041da51a018a0083802240309f306f9828ca28030e0b028582f2c1691) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xedf0df547fae1d460fd28bf5c3f6c1fa51beb87ee82b4c17fe166b05118388c3dd7041307ad82b6c1db60ff302858122c17e60ecb050d8152c2a220f750ab5c10043932195505c0838c22cd71e4b05df469ae20960e128935c2ffc17e60e0b07f98142c1eb61125028946eae1fb6055b0e0e476ae08360a1b089583fcc0a16045b06ed82b6c38391cab85ff82fcc2e560e0a8855c12d41c791f2b856a846622e570ff3028583d6c1fb6182a8a95c142c1fb618cc8895c2ffc08360a1b07f98142c1bb60adb0c15c6e641c25102b8540838023f970e45058f45f2e0ac60f6308a544f2e15520b488ee5c28041dca043d05c48141c160e0f07025d83aec17760f3b051b815ec174e0f67078082af40aaa168902604452e30c60fd28f25c639421a61b8b0f0582b94289705cf05a282c7a20970fdd07ba862e416e91b8b87c482b940a2a0f150dcc8173c1bb60fdb051d872b41dc20ff302858122c37a60f8b05a58382c085615690be84642e1c7a0e6307e94782e0b9e160b820083e2415ca0fdd056982ffc1ed20ee10de9865540a260e13093987ccc1fe60bf307758116c1bb61a790700829243ce6047d0854838f416ea0e63050d83f4c1f4a18348f39c100431120bc10f64449ce1fba15b307ba82dd408fa0b030854868cc288a0ff30954456ce08360a1b070d83fcc0a160b0b05f9869e414960acb0859c5c941c611f3387c48162c1f160b4b020d838c41d120f750764814341d211a33820083f7417e6045b0700838f416e2047d0f6446f4e33520f75020d8286c1fe6050b0d3c8292c2f811ad387f98142c08b60ddb056d8487221a70eed0c3e837fc2fc61553055785fb22aa7043d07698414c3dfa1bed05dd8149c1fae1bb10e3e8377220a70a01022483b941da604c90a8a82a1c1d0e0f87025d83aec1cf6050706eb8389c1dee058905c482f741bba0fb1028e83c042e9204a102908504c14660b6502b9848d22827043d076982c8c1e460df88bf1c280408920ee505ff8378c32060fb10cd187bf409920a8707438161c09760ebb05dd8141c168e0f1706eb83b5c0b7605890ba482d9429b20f0107f883d742905186387ee82ffc1bb60fdb07f98142c1eb60e5b0fd84668e140204490772810f4228604c9054383a1c0b0e0b8707c3812ec1d760bbb023d839ec0a0e0567078b8375c13f60e2702dd8171c1dee058902aa85d2423860de905f482c040ba20ef888e1c28041dca043d076982ffc1bc60f01091a812840a420b23077c83ce41c4a0a3302b98520a22871a430ba44790e17fe0de30a414690e087a0ed305ff8378c175e1bed05dd83b1c0a4e049707eb83edc35060b23079185bb429051a8385ff8378c310614838dbe8277231070449021e82ffc1bc60b5d07d484e341e721a8c8c81c112417120507058383c1c09760ebb05dd82a1c144e0a9705bb83e5c1ece049707eb8132429fa1efd822483b9408d211d502b282fba29fb0ee505ff8378c0aaa137d0dbec38741e99137d821e83b4c13ba0b5d02ae82b34085a0ab30519871f616460f230b76461f614020449021e83b4c17fe0de307a482c7417620b89028382c1c1e0e0487025d83aec1776047b079d83bec144e0a97051b82ddc088e0e47077383e5c14ee049707eb8131c1e6e09dd05ee84d7422ba04bd059183c8c167a0f3d05f78108c31ba12dd85fc827e4164205d08c6ec28041dca0a9508ac866541e01135d821e83b4c16260f130216445761da60bff06f186a74159a0e5d0f5a8456414660b2907a683e441e1a0e2d024985364233b043d055e8166425111a9d8500810f4085a0fcd077e84c7416520e410786814d2263b0ed3055982a4a2a3b0e3d07318384a223b0a0106fd82d1c30820470890ec384c383b0fdd056982ffc1ec61d948ff6c2b141dc917ed8de686ec237db0a0102dd83c1c0b120b890778845023ddb12ad07e945bb608920bff05ce815741f520fbf05fc83cd417de1065057182b4414b6134102c6445b61402044102388387408a1126d822483b94178e0fc7025d83aec150e0b0705b3813243e2a05888cd6c4104171111ad877282b140b9d16ad8dc8856a42cc912ad87518144a395b0ddb07ed83fcc0a16041b070587f2416e9132d8285829aa3a5b0fdd021e82ffc1686058302898104c157a1b9902b183af42f29102d879c8289c0b6e1a8c8de6c2eec1e8e14d88ee6c144c1c260aa30f924473615da0bbe8f66c79341e1d16cd85a385362359b0ebb06fb44b361bae0bdc8e66c3b940a4a1b8c8c66c3d8c1fa510cd857282b4c17fe056b06ed83f4c09c605a505bc4453609320abc8f26c10041f120531059883c22389b1b510543451361da60b7705fb84bd23f1b10e502ae859a2371b0a9d05d944e361dca0ed307b3813dc3cea05548f46c28cc1eca05548d46c2fe41df2044307714523617d604948c46c2b4c0ad60ddb0bea45c362b520e128d86c2a0c1579130d821e82a1c1d0e0587025d83aec17760b47071382a9c1e4e0e37021c82c1409320ab907c282af4170609f88cfac3fcc1f160a308f7ac10f41e8e0e370e0c44bd61ee60a328e7ac3b941da605070783812ec17760a4705bb83d9c14d2055505ae879d61c4a0a328b3ac280408220de10780471d61eb605128a3ac13dc30eb1a990a18441d608920ee5079d816ec09760bbb02b3850c4236b052902aa47ad608920ee50769814a40a4a169904ee462d614020ed30276843941e0205b105c486f940a0e1dc1054e812ec1cba1798891ac28040942052107fc460d60a160f3306f5812522fab0fd30deac2b9417fe04e30bc8457561dda0bbe8ceac11a423ab0449077283b4c0b520f6502c48141c1e0e04bb05dd82ddc1fae13558519875560a3a09dc8aaac140c1c791955820083d6c15b60edb07f98142c09160bf307658286c0a9616948bcac5b441c791b9587be82af2272b0fc10518476561fa612c10f92466561eb20e3888cac3bc41da20a688b4ac38042a221c9905ba8108414611895821b839ec09cd1f1582d4815522e2b043d077a83a0c17e9) (ReplayFast.packedGroup 6 0x4df06f782f7c080a18e49050c280408920fff07f883c041e761f1b025d8c4840a0e0dd7055682e24085209dd055f4c48614020ee507698bf040976050702b3816240aaa0ff105b983c0415760fbb0f8d83aec08f60a5702cb865625f830a01079d82a5c08ae0f01026683fc408d93dc1851b838dc0a6e04bb05dd839ec0a0e0587053d8681a5d830fdd0ec282ffa4d83040109328380408320fd89160c2cac15513cc187808277436a20f3a9260c28041e0214a905044c30614020fbb026383c041db20e3893a0c3e2414960bcb0a2f4cd0615a60bff0705854ac3955354187f98142c08b60ddb056d8684242830ee50f2b82e240a0e0b070783812ec1d760bbb079d82b1c16ee044707e382adc1ece055502d78fa025f03043d076982ffc1bc6047902dc83acc2fc93d81877283b4c153a0a3305b2812e454020fae90c0c69ac0a253e8182008280417fe0fff02278117c13fe0aff027f8143c15be12df05c6846242bde1fd7050682bbc377e2a01059484c1c2efe0b1102c8838cc36de0f010fdf82a8c15820e130e558380409b60ed505058786254030449021e82ffc1bc60a9d07148a0042fca05b89400c11241dca0ed3054e838a41466047905b2812e22bff0f89056982ffc3f7e0e1307ad83fcc1d960ddb029d82d2423de0fd28bbfc3b9415a60bff07b383f5c260e055504ee838cc1e4a0b9d0fdf851fe1c2618ef083483d6a3f7f0ad30be582ffa377f0a01077283b4c17120507058383c1c09760ebb05dd83cec16f60ac7056b82ddc088e0f6707eb812e40aaa0b65057c813e414660a9d09eb82ca40b220f0105da83fc40b4117df8aa3811c237bf0fc3080c44f7e1da60fd7027b870c413b911df850082fc409420df9027244b7e1da6050707838770409760bbb05b982ddc30e9135f822483d9c09ce0bbb073d83c1c086e19ac8d2fc11241f9205290df24517e16921c990268810c23f3f0449077286a7c17760f0702c4816a4175205550c4a82772353f0449077283d9c1fae05550234827723e3f0449077286cc42fde0bbb078386fb40b1205a902aa82d9c09ce0ebb073d8155c086e059d04ee45fbe1dca0ed307b3813dc3d1915ef8feb867be169a04be88f7c2b94174a12ee8b77c2ddc3f5e0f768977c117414e51cef850081284141118ef85ff8384c14e6199907ad46dbe0b261fed0a9d83bfc3b5d196f8224816240a0e04bb054382a5c08ae04c90266815741f591faf825d83aec1bae0ed709ac476be249e0dff0f57466be1712194f02c447abe0afe0baf07ee82b4c17fe164f08a78780416ee04f7077b812ec17760e7b0283816ec1f0e0b8902c483cc436f6194f023f83c7c0a1e18db052983f4c1c7a045b072d83fcc0a1604eb04f583d6c17960513029983ccc163e0ae5072283c141d0a1c99024a4653e3c9e044888a7c3ffc09fd1e4f8f7d846022c9f0fff0aea813fa249f0dff0bc7815fc1ffe04ff04f687f5a2f1f057f0500810f415a6173706f483fa416021e7705e78636c1fa60e33098781624090e047b026385362261f044907ee83b4c17fe1af7071e85e6c08b6052d07f983d6c1c260a630a6c82d1c0976040705bb82fdc14120a3302d482ea41ee51af782248294c165e0df10a6c82d1c098e04bb023d82a1c090e04c905c482ec40a5d1e77877282b4c1da60a85085b81024165e1c0705c983f4c1c6616b707c283994336f0a3305bb812ec2d9916b7825383a9c09760bbb028387d1c171110b782c487c640889173787ff874dc09fd133784f1851323a6f0fdd056982ffc2a2e0e3d022d83fcc1eb60e130531811cc2fae1fd78d83828fa2faf15d70e4b8162227af0ed3021986d622baf0449056984a5c380e0a850bcd83f4c0a5a16fb0719812fc169a16570f2b813240b520ba90a2686d441bb91e5785d882efa2caf0449077282ffc1d0e0f870bb883aec1cf60a9505038389c1fee0ef70571845ec1fde0ba9091a82822252f0b890e4bc141c09760a8705bb82fdc380e0ae5028787f2c35751517850081124087a0ad3076982ff4360e1fc707c98294c1fa60a3f023f838cc28ce0df107f887c9c3eb60b8905198141c160e0f07072e812ec1d760bbb079d82a1c146e057b07eb83c0409920abd04ee82a641c6a0e2902604519e1402043d0769816240a0e0487025d811ec1e760457051b82ddc098e0abd051983f0c3e0e05390853c2a641e011f278500811241da60df107f88551c3eb60f01051983cec0b760e5d025d82eec1bae05870b4347f1e15a61b07051f83c7c228e0b8902c48102413e2047f05c983f4c1c661f4705dd8551c23011f4787698161c1ece04f70d43828ca2a8f0a010ac381122228f0a01021e8141c090e04bb023d83cec146e04c7055e83f0c0a720e39054c844022b0f054102d884bc43de91e8782a087bd22d0f160504ee46a1e08920ee504f88399409920fc902aa47c1e1cba0bb5053646c1e0aea141a8983c3b941da60f6707eb813dc0aaa173104ee4681e171212078dbd81622380f0fdd056982ffc1c7a045b052d83fcc14160f5b04ed8384c08e605528f7dc27c420b516fb87ee82b4c17fe18db052983f4c1c7a0ea3094c8116a36f70a01022483fc428b5157b85b983d7232f71f3104ee445ee15a60ed30531811cc1ee6135107e9451ee08920ee5076982e240b120fb102d8813240b520ba902aa827742d7705b302ce46aee17fe045b072d83fcc0a1609eb07ad82f2c0a260e130531860ea2a770fdd05ff8376c1fb60ff3028583d6c1cb615550709460ee1f120449057282b4c1da60fd30e4c838cc1e660a33024a83c94094a0f7305a482d74278918db822983e4c2f351f5b85008112416ee04f7077b812ec17760e7b0283816ec1f0e0b8902c48516e1e020df1082dc16c409911f9b893282f622f370fdd056982ffc1c7a1c9b022d811cc2e191e9b822482a1c3fd212d0894dc2d441d191c9b87ee838f41ca61fa9052d47c6e08920f3b02dd812ec1776050702c382e240b120bb106f88132224370f6902184706e246209dc8a0dc297c0a1e))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x40105008141c160e12df025d83aec169a15ef079d82b1c088e0fc7055b8134408620a3105888124416720e01056083b041e020e7902d88f604165126f98772815d42cd638f90d2f84d7c0aaa12df0f2b82e2271f30fff13bc814b40ad920f9822483f240a520a291f3c49de6177e0bb1058e8f8e41711237987c482b4c1fa60bdb051d8282c09160b2b021584f2a7cf30b89058383c1c1d760bbb022383f5c3d6a0b289e3cc54442eb12c7987ee89b043f361265072c83f6414320e3c9fdcc11241dca233907e4814a4144a052505c48141c160e0f07025d83aec17760a9705bb8111c1dce0f97053b83f5c617234b90f5a82b344ed2056e9a5cc3ffc16dd24b985ff83a6c35a6059a985cc3ffc6e721eb505b74bce625ba0a009b9cc3ffc159a0b6f0d2f8af440add233990a08cda4229e343905df82ec4163a0b890df28f8e60a0e0b07025d83aec152e0447077383e5c14ee0acd0d4e4d0e64f320ae505ff8117c13fe05af056f85164140a044907728c76408520b89028383c1c09760bbb05bb83d9c6f3131d9822483b94087a0ed305ff8378c48b20b4d1d2c8a6640aaa056705b383d9c09ce04bb075d82eec1cf60407054382b1c144e0ad707e382adc1e0e04370cd782e240b1209dd050482f241eba05730219848d45bd13a59877283b4c16ee16ef025d8159c1bae197a922cc3b9426be0bdd02aa8375c09760b7714cc4de665332055493ccc2ec4163a0b89028383c1c09760bbb056b83f5c27ae130694ccc2804089225e905c4816240b62042905d882f241d1e0ebf130c8930415420a0f021e83c7c08fe2519077283b4c097e23190719828cc16ca2418918cc2b4c2bfe045305298452a4a330b4d0a1882eec142e0e3706fa83bd416fa1018930cc3b941da61181073282eec146609d707eb84f5a4833043d076982ffc1bc60a3305b9827741bae0bd7025d83aec158e0fc7055b8b7a60972101502b7497a608920ee507698141c160e0f07096f812ec1d760bbb05a682b1c15ae0fc7055b83f5c27ae0a33098382d941c520b1d025c8be040add276987e6810b4086a0a9299b4c28041dca0fff02968f70469a23af107f88102461922cc902aa8faa41efe04af05cf8137c68d20f010f8d82afa68d3043d07ff816c417120b07024383aec08f6057b070b846245c520b8d0c2c86fa40a7e0bdf07ea82e442e2a0bf50dca813027d530ed31c94816c417120b07078383aec1776044707cb83f5c7a522f29054e82c7414660e7319a44bca614020b2904ee839041d5a0f2d07e68cd227a530ed31a448dbc41ce60a329c94c3b4c54c23e91051982a7472a12e29876983ffc0b620b89028382c1c090e04bb075d811ec14ce0e77022383e5c1bee04c7070b8e7241bde04e507d9839cc69120575073683a6c6a82059a9ce4c3b941da60fff05b2828cc6592200910e882ca41d3a0abe9964c3ffc157e3ad119e84b3261ece226105dd816c41e0e0b889864c3c5c092e04bb05dd83cec150e0f070dbd82e22669318b505a68ee241da60bff06f1828cc7d220a9d02d882e24160e0f07024383aec1776047b022382adc14ee0df707eb8385c165209dd02c882ab47ac20463074982eca77130ee50769810cc16ca2a6102d882e240a0e0f070243812ec1776047b02a382a5c08ae13070263875640b6a04f504ec838e269130449057283b941da60bff1004810cc16ca2a6102d882e240a0e0b070783812ec1d760bbb056383f1c156e04b91b5084b7c260e0b8d071482c74093a2f8102cf83afc0b7e09ef0202838bc1ebe1fd90537480261da60fff05198fa440b620b89058383c1c090e0ebb05dd811ec088e0f9706fb8125c098e36f119e882afa6de312df054e8456275e30ee5076982ffc1bc60589028382c1c1e0e0487025d83aec1776047b077d82b1c144e0b27053382a5c08ae0e77022383b9c1f2e0a7706fb83d9c092e0fd702638385c0aaa0f2508a784b7c171a38b117d8828cc7d220a9d02d882ca4172223b107a64bec61da6043305b984c1c1f5a0b1d026648ec61402043d0769828cc7d220a9d0280816c40ba20b2907208164414820f3912588f58413ea0abd02c18120c69c124b1827a814e271630a01021e83b4c17fe0de302c9839cc14660e33054e82774173a0b2d02568d8c40b620b2905c8839041e9a09f51eb086c326c633351021e8af440b3e0ebf02df8a64415ca0ee5021e82ffc0a7a0f530232827bc080a0ae30569851fc17fd2bd185d886a7267a30a01021e83b4c14663e91074e82ca461c20a41090c4874614020a410944810e40b0a0f529d68c10f41d3a30e1051a82af40b6a2f909a68c2ddc3eb604bb07f88141c0b1120d18500827dc1bee04bb075d83cec160e158099a8c2a746f22395102c482c1c359a21509ca8c28041fe20ead1e60485461402043d028382c1c090e12df025d83aec08f60b4d079d83b9c1c2e0f0105da8f584157a0b3517c8c2a0c13e93791821e82ec417120b07024383aec08f60f9706fb8131c61c22991855e82a0c1c860e389f48c28041da60fff13b0816240a0e0b0707838121c09760ebb05dd811ec1e760ac7051382c9c14ce051702db82ddc088e0e47058b83e5c1bee0497026383c041466114f054e8ff840aea0bb517e082ec41cda0b2902cd82c440a1612df05c68113c08be050f08c489d027fc3043d05ff8378c153a12df14f082ca417622fc1023a82af427923a6107a64a7861402044905ff8378c17923f61079c8a3845f820475079083a841dc634e186fc81394160a10b69470c467461c313c90249838b27ec30bff06f183e441e992761850083fc41e021f1b05df48d8609b21f809eb0c10f4279209f502be839f4399929619f3084f2442c30fc304fa4f986087a0abd059a82f0c13e93a6182d18736254c30ed307398d18244c30a0102b385e041ecd3461850083b941da620a102c48141c1e0e04bb05dd83cec152e045707b383f5c1e02055505b282dcc1f5a0a6d026682ed46d420b1d04ee4da8615ca0bff07ff82dfc1efe0e0f02c7812bc173e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1235077c83ce41c4a0a3308e1815cc1bb922dd857282ffc080a1c4907f74937615ca0bff0df682eec1d8e0527024b83f5c1f6e1bb1050286a0c2e91235d822486754089204c9054383a1c1f0e04bb075d839ec1bae0ed7077b8c974659a1748992ec2b9417fe0405196683fba68bb04490f8d8d6740a0e0f07025d82eec150e049707eb86ec40992055d0f2148e760a260e13075187efa6b3b1d410500496764c2a05549ccec12ec08920a870523813241402043d06f8815740b12196f0283812ec13ce0a97022b839dc099a0bad05218dc741e420a749b8ec3b9414d217511d524ac76087a0f47071b87bd446c2114c9a8ec10043f361265052c87412623b36ed0dd882eec0b760ffb070383c1c17ce0a1705c481624703a23ec9a0ec2ffc1c9a04be9c0ec280408920fb10df683c0409920aa1054383bd4097605cd096648fb608e20a01028082d042e2a0ef5073a837c408121b7b0e26877926ddb0a01022482d34742a0b8902c48fdb41be20ff102648161c177605bb0aa383c027edb220d1e668ecb440da126d12368280408920ee507698cab40b520ef10f8f87e7c0aaa0eb302b382d9c09760ebb079d813ec17f60f0108b68150414f1246d822483b9413e204650894481b61dca0a950500811246d5a32ad05d483bc45e5a04bb079d82a1c1e0205410f7a82eec1ece0b5707eb851ea6d5b044904f882d64261a04c89956c2804089204c9054383a1c09760ebb06fd8281c08e2050105044bcb61cae0dd7195249cb61d4604b29d96c28041f622c2d0778897d41e0205cd079d82aec14f604bb075d839ec168e0fe706f3814dc087a2361055e839d442c12c2d8500811241dca04c9054383a1c0b0e0b8707c3812ec1d760bbb023d839ec168e056706eb8281c1c4e0ed702dd846040b8e0ef70780873bc0a4232cd0e2481552659b0ee51aa683b4a799b0449077283b4c729a240d115281324150e0e8707c3812ec1d760e7b02b38375c1dae0ef702aa8d53616ca261509aa4e5360892043d076982ffc1bc62e8d05d4816a41d52338d1cca827741bae0bd7025d83aec158e0a2702db82e9c1e720ef9059282fe40886043307714ce361dca043d076982ffc1bc605550f8f8159c086604bb0563840b25d1b0a01022483b9417fe0de3026482a1c1d0e0b87025d83aec08f60b4702b38395c1bae09fb05038389c1cce0ed705db8171c1e722e0d02aa8119416ca0a0902908477c46c20ee29706c3b941da60a9519128bce43d3209dc9106c3b946d2a0a9518fa8cd52481b0ed31bfa86fb44bea0bbb02d983e9c164937f5822481324150e0e87025d83aec0b4e0dd7076b889524beb044905d48706c37d931f5822483b941c4a2b3507d88a5d479ea04c90df682eec27bd3cf58500810f4150e058705c3812ec1776047b07f382e5c08ee05bb074b838dc1e020acd05508871413ea0bcd02be82a4a52eb0a01022483b4c09ba05cd1ada81324150e0e8702c383e1c09760ebb05dd839ec1fce0bb702bb83fdc0b761181077b83c0414660aa1105a827d41ee618f102694d6d61402043d04f883bc437da0f0105dd83cec15760fb7020784e3409760ebb07f3815dc416a0f7302698290c31e209f4905ac10f417fe0de304f1863c41f0609f4959ac28040892043d05ff8378c4faa3225072b8155c16ae0f57025d83aec1776047b054382b1c13ce041707fd82bec084e0eb70264812e408e2116d077881504168228d493eac28040892043d05ff8378c5eaa0ba9077884f7c13ba0bbb06eb82f5c0b760be7050b812ec1d760f01056383f1c156e044102a082d04097228d587dc83e8c0a7a0e7d14124bd56089204c90543812ec1bf617de99aac11241da62455026482a1c1d0e04bb075d8169c1cae0dd7076b88954644a09dd07ae810cc16492255876982c940866051d09ac4915608920ba907788ee5437da0bbb07d383f5c3aaa0b249dcac2804732a09dd06eb83f5c09760bbb079d8fc52732b0ed302d98c894164a04d7073d8119a6d2b0a01022483b9424da2f1502aa8159c1ece04bb05dd83cec150e04c907788fc563d0e0f00978ac11240b5204c9054383a1c170e04bb075d811ec1ef60dd7025b83b5c0b8e04b9130a82774768a0aee930ac55ec1da53a1582248141c160e0f070243812ec1d760bbb023d83cec1df60a87052382b1c164e04a704f382a5c08ae0a3702db839dc16ee0bf7027d83f1c174e0f9702ab82cdc156e0a7707b383f5c098e0e1702648aa941402043d0769837c40aba09dd1ad288a940a3a11d5051987a6c68ca1195078083ec4146a3665055e8772c2d120a511d32815f40a7136658c78816d413e93a65821e82af43b960e99075c83f0c1bf934658500810f409720bd1028087c1c176a045105a982eb4157a0ecd04fa83df41cfa0fb905924d6961dca0ed30266865bc644a059d05d681554086605b51d52c29941ea52aa585668b292654b322504ee48a963e3e051d0fcf4b29614020ee5021e83b4c758a0a951312816cc09ba322505198f8941de20a69057783c84438a09f50582863c4604a0abd02be828b27c4b0a01078083ec444492625877284f7c1c4a0aee9912c5aec1da52225851a828b41526043d029e815f4504b0e7504fa4c09614020ee505ff8378c1c4a138d0e7a84f7c16ba0ed1079082c840b9a09f505c2863c409a6133690e2c10f4146a0af5021a89b1661820abc9d62c11241dca0ed30f8f815543f3e046908ea815941d6604b902b7828045f020bb9052081142768b2f810e8a81142668b040107c48112415ca0ad305ff83d2415923fb9057983bcc1fca0b15078a85164229e044f022f827fc15fe05af028782b7c1fa60ddb05ed83f6c08760a3b07f98282c0a160b0b024583e2c1d360b6b0705839ac08560b49137c828fc690a047f1e42812a415e20a310815810c2790b04d107ce88de2690b0a01022483b941ffe052d1ee08d34459920b6d107c81554780a0b8902c4816c408520bb10f9383fc441a20f010c5a83cec169a04bb057383f9c1bae2961055682772780b) (ReplayFast.packedGroup 6 0x274b877282b147d152b4b87728a52c08aa0a5502ca8141475e604ef10f94a52e1dfe314b822483b941da6384b06f682fb478963af3076e83e5474153c4b877283954172a3a0b056e4e12e1dca3f8b05ca89fcc34413f8b8772810f443e62c0b07ca82f0c1f86348291c5c3b2c1796042b07f98142c09160f5b072d828ec24393e8b94b98da8a5d17045b06ed870724d17058107e08380255170ecb05e5810ac1fe6050b024582aac1eb60e0b072d828ec17fe1b9907098144c1fba16a508d287e6a461705cf076f815fc161e0a4f05d783bfc14be0dff025f82d345466228315f94e82e63a60fd69505cf02c17760a1715394f02e09ee37f29605ceccc54661e0105bb813dc09760bbb07f3838dc606537f38f008d74a4fe70a8717998161a57e70ee502e7815fc161e0a4f05d783bfc14be0dff1db9812fa43e72a331eb94fbce1da6042f079783abc336d3af3822483b4c1bda0bed0797829fc1cfe0e3f04ee82d341bae0fd7025d82eec1e760a371cb94edce1dd20b4d151982b147ae729731ae98920c17763973850b890ca52e728b307724c5ce2ca21c9890b9c10041c02110504f04d9ce383a1caa9339c134416a213109539c38dc4865327393d98aeca44e70ddb05ed83f6c1fe60a0b028583cac155604ab07058396c3df2275293d9c3e2c4d462aa295d9c28c41f12182102a88c6cc3df2120508b485f04169131b3820083e241cb6055b02858122c17960f0b05a485f041c013cb387ff848e409fe05cf1c59c27b4147d28b3852a8780416ee04f71799c12ec17760fe71d694ecce169a24831ae98a8cc17760a1718194d4ce08021ef915518116c0ab60a3107f98122c16960f0b1d19c5fa40a112a3382dd859a417760587027b8fe0c28612433821e8af4c37be30338500810f417ea0df505ea83f5477060abc95e9cab4c140133d3914182d340b760bbb1ae9c161c1fae04f71851850c263a70bbb10e9c285c75a53ed3857282b4c092a1de90df84eb4e44c61ef49569c3f841c220f009169c3fcc16b53cd398a983e2259a72e230dd84d34e08020f890518838c409220a910c324fd4e1f1218210f68838c24ea70fd9020083f741c62351d163c8af0c0b020a3d058c4e54e1f9e049f1e294c54e1bb60a3b07f98122c1f16042b0718828c415221c589129c68a41eb53c53822f8a14a58a7050502374d14e1c620a31024884be250a7044f1e894c14e14022123021e4fe4e1dda2ea297c9c2a244b260e8893c9c28040892058905c4851ec41453d93854483a24163e2593820083e2415620eb109144864e08920ee502c383b1c0a4e0f6705ab8275c1fae0fb717898a24c099205650c414a24e08920ee507a4828944b392f13877283b4c6c4609dd021982d947e46059c9e89c100415ca0bff05028938c2a222a1315b189f8c1eea0b75026a8e84e08420e009509c2b941e2a1b9906ed828ec1fe6048b07c58106c08560e3105ba82a44092217d093f1c2ffc53c61c99076582f2c1fe6050b020d83d6c1cb6218094f1cae8c146131e3820083dd416ea0b8108cc4db8e55c60bfe9371c2ffc45c62ae399a08128c24d522e38fe48f38e08020f750f9582dd249c70bff093583a8c15a60bff07058bb043956050b073185faa56c70fdd056982ffc08360a1b089583fcc0a16045b06ed82b6c0a260aa307518642a4cc704b50d204e98e24360ae49531c142c15b63ea29131c10f47e860fc304fe82fd248c70bff07c58152c1fe6048b022d8376c1db6121c93d1c3a8c40460fd295d1c2ffc1f160a4b02a5857641fe6050b02458116c14360edb0d354fa8e473a0bfe9751ce08c171136a399a28c4724d470ff306ed86e6255470f8b05258152c1fe6050b02458116c0b560edb0fd24c28e7f060ddc9051c2ec46f053f238512815525e471feb05094dc8e1fba0bff056d82cec142611ef05518100c1c79352387c483b2c0a560b4902b882aa242470f59026c8b40a5c47147507694d88e1dca3ac302b284e3254470bff07658b70c1fe60aa30e3a4d08e1dca2423828282bba704704490df682ec40991202385ff8152c310a048b073183b6c1c252bc3820087e6c24ca139502ac4b70e1fba0bff076582f2c1fe6050b07ad8396c2a392ec387b4814226d870f07050b8ae0a7587044907698161c1fae04f7026486a6413b924c39b2182b92718733451a814a30e17fe0ae3056883de27e870a01021e816ec1e8e0a17071b82af42e2a0bc306fa83ed40a860f0107a0828e262870ae507878990c64863643828a8da0a4c870ae50584838540911324385ff82d2c09960acb07f98142c1616045b056d8386c43013f8382248cc0c1da53783826483bc41e013b8387da83c025707228305c4816241762381c96c1c11241da6058707eb813dc28620ddd028e82c747a053683857283c5437320ddb0c9487b3245070a0105f0828441e013483855e8920e08920ed3051b838dc09760bbb06eb8161c09ee143106ee8cc0e093a0f1d1e81c70c409912d03885382af26a07311d0a2c8280408920ae5077282ffc089e045f04ff82bfc0b5e050f056f828fc5a7a3dc11a688d174667a04c9054383a1c0b0e04bb075d82eec0a0e0b4705e38159c1e2e0dd704fd8389c0b760b8902c483cc414e2040907f883c7c1e020481022081504163e0e4516be82a54140a0ee5076982ffc1bc6174905b2828cc15de0a79075982e8c3fa12d7d877281554178a1189057785d2408020ae5077283b4c1c4a0a3307d9817447f7a1cab165e838042a220f150dcc82d4433ea0dda9fdec3f74087a0ad305ff8298c0ac60ff9026c83764223a0abd075e838f408b60e5b07f98142c1e5604eb07ad83f6c0a321d2d07e9814cc09092cbd820082ffc1c261cab07ad838042a220ff3055a82d4408720a8b05cc83882667b0df102c48e6740a0d2d3d85df8280408920ee511ae8937409920a8707438161c170e0f87025d83aec1776047b073d8141c168e0567078b8375c140e0e2702dd8171c1dee0b8902c4815541f6211810780873bc0a4222dd0ba483b941da6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d111abc846c1c013d5785728938c4cae0f150dcc8376c14760ff3024583e2c085634d2932bc2b4c17fe2dfb0e4c83b2c08562a2307f98122c1eb60a3b0f764c15e17421fed1fd34fe5e1dca0ac502378141471853b9782008fc5c17420a6107b08113c1c020bf302058382c1e160ff305058142c09160f5b05b583f6c0ab61fed07c483b9415a636730762817144f8e0e051c614fc5e089e045f1e8b8a01c574633e70e4c876ac73cd3d17857283c5437320ddb07ed83fcc0a160e0b1d0b4f85e23123b6705d08bb9c642d3a1787c58106c73cd32179c0b859d40a222a3302478f14c151d381798f389f9c2cea05bb05dd8b60c0a220dde93f3cf44c097e2a330b3a4cf9e1d960bcb07f98142c08360e5b17234e79e1eea24a705ba4c79e2cea051115198d0ea5dcf0fdd056982ffc14460e2305e982e3c634e041307ef83d6c1db633d307f98122c167e0bf307658152c6b353b67877282b141dca326707cf8a59c141a343b16298da8a52cf0e9f1e0582eec1e0e0b8902cf8387470461c4d05ee4c99e754e386707ef8da8c1dca2467828283dba70cf044f12d3828341bb237a69fd3c3b94484638c29bd3ce30c147e352b07728381413de16510e4c8cb1c7db525a794d388c2c13bd29a795a5828fa634f0fdd056982ffc14460e2305c787baa754f0ee51c6183814209122a7857282ffc15c60ea505bc4929e08020e3116cd828c2614f0401071889a2c14612f2794138291413fe0ae505ff8281428b20ae507ee82b4c17fe322705118388c171e0acf02098b71c1ed20f5b0d148e2ea644f045f02278173c15ca0f6910a38dcea704f0b4d1fc54a09e70760b8d1f238113c5b8e045f19e349f1e1dde13d9056882de2678f09ff1b6348f1e1fba1dcd05ff4b71e15ca0fdd056982ffc14460e23056782814605615c89b63c2b9417fe0a0510a38173a658f040107c482b9417fe0ae30b288582415a2043105488124416922173075283b042d592b4787c482b9415a60bff024a81294154a0b4907e9810744e5921479f3d857227c8f11891b234b91e74560fdc9b23c10041f123787029882cc40a920b8f07c783c3c4986314302478990c169a04cb153182a3a6f0f0ae505698921c6c0e05d3076783da415ca318705f983fcc5256206a98c3c2b94590e043f05a683cfc4b5624bb07c583fcc1d96292b15cd4b21e15ca292b1add4921e15ca0fdd056982ffc14460e2305e982b3c08260f6907ad83b6c1fe6048b05f983b2c0a9638bb1a6981454168a23fb0ab586ea26c0f0ae5117d838540a2a340705a78f9ec3b563f7a9a03c2b94168a041f15fd4a01e17fe0bf3078583fcc0916041b07ad8156c43012bfb992d8b7ec47f70a1f05a68387a5bf70ad305ff8938c55f60ff307c583d6c69a6051302158a88c1d461828957dc3b2c1bb6246a917dc2b9417fe3c7b05a78f9ec3b563f7b078a883ee47161c989fbdc2b4c17fe2d7b07a782d34099e3cd3125d86e6460d52d7b87ee8c78c79c60b750718812d43fe20f8a9f3dc2fcc1c160f0b0e5583fcc0a16048b07ad86eaa78f7040107c482b941ed23e3b050682d346e760e49054f8d6ec17e60ff302c583e2c16960e310e5483a226b7704011b5d8292c0a160a1b07ba89f2c33520e009b5dc10041c620a3118f182d441c360e01058583a04625524bb9a298100271770adb076d8142c091604cb02a58b8ea6e770f89103583fcc1d960ddb0dcc8c4ec1db618e9024582d240a961758989dc2ffc5d160e129f1dc117c4c752e3b85448c0ec1d11263b903583fcc17e60ecb06ed86e6448d604be9a1dc2a7c72a60e9e9c1dc2ebc08be37da981dc10041c620a31074085fa26fb7044f05728ee6c142a0e15028a8b36c0b9d2ddb9ced82eec0b76239a9cedc3d9c1fae1431136d837727db70ee50282882ac695526db822483b941da62cd30dd882dcc23692cdb857281514168a245b028f83b7c08920ee5057f83c7c64b60a3f10ad82eec1ece14311e058fbac69560fef0dd8811942369215b82dd8285c1c6e2bd312198874c7dd634aa992dc2ffc0a9a2ba30e7c85f046455245b85d0857241dc20bf307f983d6c363209ff076f8b26a773709ff19cd4ae6e5f26051e99cdc2bfc7b35239b95e98874a7b37259b02e74b66e17023a129acdc726469a5259b857282ffc51360ba1050283b842b922c9b15558285c17763c0b0a2c8938c16bd2c9b851f8fe2c097e341d12714a26e231239eb057283da41dbe291b0dcc8376c14760ff3024583e2c1696042b07448986c1511291b97558f06c1fdd211b87c482ffc16920a4d0be04986e08020f890740812c427d20fd09e0dc3b94177e35eb1f358b60c1fe60e0505dd83b2c1bb63b2b050b838dc61d6160b1235828fc486604be9af5c2ffc149a206a9cf5c3b7c15ca0f6917558dbaa7dd7341d1455812fa6dd7040107728f9ac1c02276b02658142c1fde0a4b07028ecac16a2376a9875c2ffc0a9a341d1219828fa6ed7316b051849dae08020a8907b882f0408fe1f8d1cb583fcc1d963d929cb5c3e2c40d6316b89f88d1ac68393e6b877282ffc17e60ff307f7881ac1c0a054d1a0e8ecac68d72a0b051f491ae15a60bff1a698c1ae4f4615d89035c10041f120f8b05a5838c414620e89054483b241d020bc1025484c424b570b4b026583fcc0a160ecb05258d34a5d570bff052682b442c120a309555c2804087a0b5507aa83bd40abd34ab8772814141c0a0fae9455c59442c123f529055c75442ca216091a69839ba4e571bdf021e4ecae1dca05bb05dd8b34c37620b65083a4d4ae5b060bbb02dd8db0a52570b45028f4c4ae15960e889095c16ec1e8e0e371b15c38e460a605389d15c2dd479c610aa9915c10041fba0bff0226876ac405626e3133182dd2605722530209480ae17fe044d0ed589f2a6f972d8305df49f2e17fe044d055a82dd267970ee505ff8378c1c0a36a3074a827cc3c020b7707bb813dc15ee04bb075d82eec08f60b47071382edc0b760e3717a587bd40b8e236107718c14c2a112f4b877282b145639) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x415028a83c543732274f07ed828ec0a16048b0705810ac5bb60b8d05a68d34c097d63818a2c90e061f120449057283b940a222ddb15e98173c169a0f3b055d816ec1ed204bf025d83aec17762e6f1c5f8159c1bae0e2705db8161c1d8e0aef07c58112c0a960ff305058122c1f560e2b076d82ce4525e0fef139f813241e5205650c4182d240aaa09dd054882f141fda291f02e457c06175e05af398082ffc15be050f022782bfc13fe045f2580cff7c147d730182ba8a5fc55fe0edf057282ffc140a0ae505ff82b7c0a1e044f057f827fc08be0fef02e78e30c16863b33025f8d0745fbe0ae305688b53c08020ae505ff8fbfc6e5e0de51fff82ce416f2056b05b583dac1fe60a0b024583e2c1eb6040b054d8b9bc08620a130248838341c0205c107464fffe15a60bff07d5811ac14d60e6b07f98282c0a160b0b07ad82dac1cb6043b05098b57c3fd53eff857282f94393205cb14a783f2a55ff0ae505ff82b7c0a1e044f076f82bfc13fe045f07f7810141ed23827025f8d074775e2eaf1c5f8b5bc5cde2a6f0ae482ce4265a0e0a94bfc117c089e0edf1c1f8143c0b9e0ae505ff828141ed20a4d056f8e09c15de2b1d05dd8161c1d8e052707b383f5c1f6e04bf07c4811241dca273f026483ca40aca1883058f8155413ba0bc507f68e2fc16920a9105588172414560e2b07f98282c17e6044b1b9f4e2fe1d960bcb07f98142c1f160e0b1b9fc57245cdd273f877282b24144a055507928119416ca0f1f1b1182e74587e0ff307c58b9bc2b92056107d08102c26220a0b0268815c445812c3f87c483b2c38b235229c1fc38241bfe0baf076f8cf7a7fbf054d126f4bf7e613e1ef9022d8396c73be055a99efce30c168605af056f8d37c766636de9cefc3fcc0a16048b07c582f2c1e1623f69b6fc84ac1776058707b382d5c1fae0aef1c578ebba69bf30df051f4937e15ca0bff05028ed3a61bf044f0287827fc15fe118905ff81534769d2b5f8772839a41dd2376f02e74b57e1fba0bff027184c0414260e0302de838f27cbf0f8907ee82b4c17fe0bf307658146c1e36045b06ed8572416920fd305588a67c7b3e0a1307fe838f47e9e0aeb05058112c1e9610b29ecfc3b6c6c3e048b05b88152c75ad299f87ee82ffc17c605bd07518c47c483e0ff50501813c4253605090f788eb5a693f38ef052483b2449de3ad6984fc9c7c17fd209f857282ffc1c9a0f69163749c7e1c9a328e9d8fc297c7a3e0ee5022a8c52a7a3f351f1d798fe2a6a3f0ee5052a8c52a723f300f07724a47e15620b1e988fc3f741c7a05c311698116a6c3f0f8907ad82b6c1fe6050b07658132c16920ab102844907e08020f89057283f7417fe0fff07658146c1e360f9b022d8ad3c1c7a0563050183a34151a129b0268829741c020b49108d82a941f8a274e9d77cf3bc1712279315678864a79df05071e578121a69df368f12fb493be17823df69c77c10041f120b490748812a41d023df69bb7c3b845c9e2ff69db7c3b940a0a0e0507d78b9bc5adf0f8b02a583fcc09160fab076d82ce4525d3e6f9bbb810f25cdf0e31051882a44092226729537c3e2415a222a70f688e98a58df24e30ae48b7ea48df045b072d8156c1fe6050b024583e2c17960f0b1f574eebe15ca0fe5020a814543732274f07ed828ec0a16048b0705810ac7d5f15c91a694babe0ad60b6b07f98282c1f16040b0ae4892ea795f04bb023d828dc098e28ce9c57c3cec14f604bb073d82d1c0a6e28ce9b97cc4bc1f16054b07f98122c1f56045b076d82ce479663e2f1497cbb3c17fd312f9c59898bc5c5d3e2f9185828fa5c5f0edf15f9828fa4c5f0401057282ffc15a20ae30218828c41522049110b983b040b8239cf07f9827ac1eb60a13070683a8c25363ed3054d8279409160f6b14614e73e1f120ecb07d5815ac7a9e0b489767c2b4415c610cd07518284a559f3dc1146782d1c098e04bb023d83cec090e12069467c10f446c2114d029c4fd3e1fba0fbd05de812124e9f1c2505724ed3e489e258e95a7c3f7415a6052307fa4f53e167222a696a7c3f9437320bdb021d8a53e14160b0b05b5839ac3c212e4f891c8116c1cb6055b07f98142c09160f8b05e583c2c709d244f9427848e2709f1c991ec74a13e08b60e5b02ad83fcc0a16048b07c582f2c1e161c990a888f63e14623c7905a88c6ca4b1f29b7181b4e63e1fba0bf30e55877141fe60f030d024da3e0aea09ff057f8117c791d328f9271849947aad3c8f85ff8e09c097e0e4d057282ffc1ffe0a051271892e4089e3bf707b64ec3e1dca04c5078f4cc3e15ca0ee505ff83e5414aa1e0114b982ddc09ee044f05c682d3409760bbb025f82d1c0b760e3705028995c4e5621471b158c6dc1fdd300f87ca878043f322b1c97fbc918c7cf615c91beb4efde15ca0f690ae48f8da47ef12651acd4f7de5d860ae496fbc7e6c614e0fd892fbc3b9417fe23b707ca829543c0209f306f982ddc09ee0ef7025d82eec1cf6050705a383f9c0b760e3707c38293413fe044f1dbb4ddde1e32049913624edde15fe0ae505ff8281408be3977181b4d5de0b9e2283051f4e5de17423477076f8851c536e22770a6c8c9dc099e0b4d12194c9de33de274a913bc28bc1e9e3f9306ef4d1de7a2624e30ae4849947de631b7076f8aedc1c9e0f4f158e8153a576f0a3f19e583fba476f2f270704827fc28b20edf05d7886da536f3e7b0a884c6de62e632c690dbc2b941dca0fdd056982ffc7c2e393705118388c17a60b8f05028104c634e0f5b076d83f7c1fe6048b05a682fcc1d96054b059f8726449760ba105628919c7185393788c48ee5c089e3057121b4f8de446e0ff307c583d6c146223c705a887512446f0bf3022d892ec2f5223c6921bcc0dc153e05111fcb4c0de17fe22d71231883ec6faf040107ee82ffc14620b5102688c6cc75ae0ff307ad8384c383a0563051d838f4091636e3021588d5a75af040105f983b2c46ad22d7820082b9417fe0ef3078a86e6466820ddb051d83fcc09160f8b0215828c416a2) (ReplayFast.packedGroup 4 0xb1eb950c52048242274eb150c78046f9542a18572813cc1fca0415028a83c543732274f06ed83f6c14760ff302858122c0b160b4b0705810ac1dfe0dff0a2c83b94d64205cf0774846b448467240b590c10041f123baf0ae4838c4146238ef076485f0474654d219c5f8b9bc79a66e213e108392c1fe60b0b391082fac290204952090c3f4c1f8a045d05a45b88615ca38bf17379f0841c960ff305859c884587e0fc50a465c88615ca09e5025282a947cbd7c2187c482b9415a60f8b0515827ac1c762e6f0ae48382c0a160fdb33e082794094a0aa515a382d241fa60b33054882ac40b9167c187c482b9415a60bff0a40812541fa60fc507b18dc8c16917dc19dd78edbabb830bff3ae0829349e8175c185ff8293464e565c185a6812fc15fe59c185ff839345fbd49c1857283f7415a60bff07b48eebc48de209f3a60959042b920bf302058382c1fe60a0b028583d6c16d60a6b07ed8789416721ee13b208c47ae9830fdd05ff83e2c0a960ff3024583eac1db60b390f1287b84623e0a13070183a8c31194f4187c48bf7c15c227b30718828c444e61b9922a087be408b60e5b07f98142c0b160b4b05e58e3bc2f820ec91a995150608020f8915458e63c5bee0aab075582eac1fe60a0b058582e2c1596349ebb20c380c948156418718828c43042049105488154426214a418dea8bc8ae4835f0105d082ebc08be0ae505ff82b7c0b5e050f022783b7c15fe09ff05029a10617fe4b01057298e041fca))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xe4d1eab891bcc4c27dc105f98382cd0820ff3028582f2cfcc15b619c138d3bc097e341d05a18d08cc4c20bf3070583c2c1fe6050b024583e2c1796055b0e4c82bbcfcc25f011c8f83fbc9382262ebf30c46b4761e7c21058f5398615ca59c132e0812fc54663b1f05d08d5dc1ed20f452ee05498696020bfeb130c3e2415ca0ad336d082e84c7420b4d32e0812fc57a6051102dd8173c17760f6912379f704717e04f717378f34c3c020f8b072590e041fe60b0b1d8782fac163e722139509b882c7432bd302dd82eec09ee62a0b6d0c3b94c3420f95052a8780409ee0af72cd0c2eec08f60e370f7a946867cde0aeeb0d0c3e2415ca0ad31d99812fcb38234233920846b4761e15c907b4891bc9a42) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4550d108161c170e0a0505dd811ec854205bb071b95784147e054d15af5578657a61ef5139594682f3c30ae505ff949840aea0a0521509398495c20a452d708d08ce4821e011987813dc15ee0b432cd056b8615ca05110a2552b8615ca5b6105d08144457a605cf02dd829ec1ed20bbb073d813dc0a6e1e01139594384097e0b4d15195438617fe) (ReplayFast.packedGroup 1 0x117c175e0b0f05278453c0b5e050f220882b7c61bd441182279a0441cbe34deb408c2b7c239a09ff052f82bfc0afe0dff076f83bfc15ca0ee505ff9e784172a)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| pos 22 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 60 ||| pos 72 ||| neg 84 ||| pos 90 ||| pos 103 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 22 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 60 ||| pos 72 ||| neg 84 ||| pos 90 ||| pos 103 ||| pos 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 22 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 60 ||| pos 72 ||| neg 84 ||| pos 90 ||| pos 103 ||| pos 124)) (b8 : f 8 = true) (b22 : f 22 = false) (b39 : f 39 = true) (b42 : f 42 = false) (b45 : f 45 = false) (b60 : f 60 = false) (b72 : f 72 = false) (b84 : f 84 = true) (b90 : f 90 = false) (b103 : f 103 = false) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 44, 79, 84, 90, 120, 144, 169, 180, 206, 248] := by
    by_contra hno
    have : (neg 8 ||| pos 22 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 60 ||| pos 72 ||| neg 84 ||| pos 90 ||| pos 103 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 44 ||| 2 ^ 79 ||| 2 ^ 84 ||| 2 ^ 90 ||| 2 ^ 120 ||| 2 ^ 144 ||| 2 ^ 169 ||| 2 ^ 180 ||| 2 ^ 206 ||| 2 ^ 248).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h180 : (2 ^ 180 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h248 : (2 ^ 248 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h44, h79, h84, h90, h120, h144, h169, h180, h206, h248]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 180/2=90 by decide, show 180%2=0 by decide] at ek; simp [b90] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 248/2=124 by decide, show 248%2=0 by decide] at ek; simp [b124] at ek

end Packed33Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L1Proof : Packed33Bank.R0.H2 := by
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
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u0.mpr trivial
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := Packed33Bank.L1Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L1Data.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b90 : CertH5.Sinz.extAssign p w 90 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, false, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b22 b39 b42 b45 b60 b72 b84 b90 b103 b124


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 :=
  (Packed33Bank.R0.main Packed33Bank.L0Proof Packed33Bank.L1Proof)

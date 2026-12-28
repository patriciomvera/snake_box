import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
  (∀ z ∈ ([(11,true,true),(41,false,true),(3,false,false),(37,false,true),(35,true,false),(47,true,true),(38,true,true),(37,true,false),(7,true,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(11,true,false),(41,false,true),(3,false,false),(37,false,true),(35,true,false),(47,true,true),(38,true,true),(37,true,false),(7,true,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ (s i == s 0) = true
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (leaf 1275109379) (.fork (leaf 4496334851) (leaf 1275158531)))) (.fork (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))) (.fork (leaf 4496449539) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))))) (.fork (.fork (.fork (leaf 9866092675) (.fork (leaf 13087318147) (leaf 9329238147))) (.fork (leaf 9866109059) (.fork (leaf 13087334531) (leaf 10939883651)))) (.fork (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 11545744547843)))))) (.fork (.fork (.fork (.fork (leaf 20341837570051) (.fork (leaf 20342374440963) (leaf 37934560485379))) (.fork (leaf 20342374506501) (.fork (leaf 78582687194285503361908741) (leaf 81923079708803)))) (.fork (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517))))) (.fork (.fork (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547))) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 21442020368391))) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811))))))) (.fork (.fork (.fork (.fork (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 13745036271623))) (.fork (leaf 22541129293831) (.fork (leaf 22541666164743) (leaf 13745036271621)))) (.fork (.fork (leaf 22541129293829) (.fork (leaf 22541666164741) (leaf 22541666230281))) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))))) (.fork (.fork (.fork (leaf 23641312026627) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085)))) (.fork (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 24740957921293))) (.fork (leaf 81000834017453136196747268) (.fork (leaf 112711552868493) (leaf 95118293049477)))))) (.fork (.fork (.fork (.fork (leaf 112710479093893) (.fork (leaf 112711552835717) (leaf 112711552966797))) (.fork (leaf 119690002524450360552145028) (.fork (leaf 1171471) (leaf 17043571204103)))) (.fork (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799))) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 43432789794823))))) (.fork (.fork (.fork (leaf 43433863667727) (.fork (leaf 120295719821861886777966726) (leaf 1187857))) (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907356971112272592904) (leaf 82209907429036952849072140)))) (.fork (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 120900256599719085723467912))) (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (leaf 85222151577731)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941)))) (.fork (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))) (.fork (leaf 46732801155093) (.fork (leaf 83418980840616371454885892) (leaf 117108525703317))))) (.fork (.fork (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 117110136283269)))) (.fork (.fork (leaf 122108149311589196837830788) (.fork (leaf 1237015) (leaf 17044108140551))) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863)))))) (.fork (.fork (.fork (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 47832447049751))) (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301511) (leaf 100615582834823)))) (.fork (.fork (leaf 100615985488007) (.fork (leaf 118208171532423) (leaf 118209782210711))) (.fork (leaf 118209782145159) (.fork (leaf 122713866609000723063652486) (leaf 122713866717090412655427718))))) (.fork (.fork (.fork (leaf 1253401) (.fork (leaf 13745439023113) (leaf 48929945346069))) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 123317222723171364021371016))) (.fork (leaf 123318403422878472489566344) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))))))) (.fork (.fork (.fork (.fork (.fork (leaf 26) (.fork (leaf 154) (leaf 1946378259))) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 6107144219)))) (.fork (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 6107127827))) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979))))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 12550643867) (leaf 14698127515))) (.fork (leaf 10671579283) (.fork (leaf 12550660251) (leaf 12550627475)))) (.fork (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))))) (.fork (.fork (.fork (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)))) (.fork (.fork (leaf 88521223397525) (.fork (leaf 88521223397517) (leaf 121506840682651))) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805))))) (.fork (.fork (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))) (.fork (leaf 17044242358287) (.fork (leaf 52228882915351) (leaf 34636696870927)))) (.fork (.fork (leaf 52228882915343) (.fork (leaf 86441664369572614550765582) (leaf 88521357615255))) (.fork (.fork (leaf 122606352326811) (leaf 105014032031895)) (.fork (leaf 125132013540254747425161358) (leaf 1318945))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 106113677910169))) (.fork (leaf 106113677910161) (.fork (leaf 106113677893785) (leaf 106113677893777)))) (.fork (.fork (leaf 125736550106432867944038544) (.fork (leaf 1335331) (leaf 54428308889603))) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))))) (.fork (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853)))) (.fork (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 55528894275589)))))) (.fork (.fork (.fork (.fork (leaf 88255274414894044227608610) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557)))) (.fork (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 99517413499013))) (.fork (leaf 125906229502117) (.fork (leaf 126943852662114104741478532) (leaf 126945623549545180858433668))))) (.fork (.fork (.fork (leaf 126945623585573977877397636) (.fork (leaf 126945623585576176900653188) (leaf 1368103))) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))) (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127005875364007)))) (.fork (.fork (leaf 127005875298439) (.fork (leaf 127550160255335989672951942) (leaf 127550160291368085226799238))) (.fork (leaf 1384489) (.fork (leaf 22542605918217) (leaf 57727112241189))))) (.fork (.fork (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347826474012186542088))) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128154696997159993552978084)))) (.fork (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))))) (.fork (.fork (.fork (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898341))) (.fork (leaf 24741897609229) (.fork (leaf 33538124898317) (leaf 33538124849165)))) (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 130303739076749))))) (.fork (.fork (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 34637770743847)))) (.fork (.fork (leaf 25841409253391) (.fork (leaf 34637770743823) (leaf 34637770711055))) (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122137102) (.fork (leaf 131403384971431) (leaf 129966536164050399005032590))) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 1450033) (.fork (leaf 35737416622125) (leaf 35737416622121))) (.fork (leaf 35737416622097) (.fork (leaf 35737416605737) (leaf 35737416605713))))) (.fork (.fork (.fork (leaf 35737416572945) (.fork (leaf 106114751783081) (leaf 132504104607919))) (.fork (leaf 106114751766697) (.fork (leaf 132504104607917) (leaf 132504104607913)))) (.fork (.fork (leaf 132504104607889) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805)))))) (.fork (.fork (.fork (.fork (leaf 33538661834789) (.fork (leaf 33538661834773) (leaf 29140480991253))) (.fork (leaf 33538661720085) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702322573477) (leaf 134702859460773))))) (.fork (.fork (.fork (leaf 134702322458773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195878797998850196)))) (.fork (.fork (leaf 131781917195880447467618452) (.fork (leaf 34638307680295) (leaf 34638307680279))) (.fork (leaf 30239992635415) (.fork (leaf 34638307581975) (leaf 65424633159703))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 132384387839312852956790934)))) (.fork (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926))) (.fork (leaf 132386453901671256282153110) (.fork (leaf 132386453901670706190794902) (leaf 1515577))))) (.fork (.fork (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 35737953558553))) (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 35737953542169)))) (.fork (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593))) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719529)))))) (.fork (.fork (.fork (.fork (leaf 136902151184567) (.fork (leaf 106115288703145) (leaf 136902151184565))) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537)))) (.fork (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))))) (.fork (.fork (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443))) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629)))) (.fork (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)) (.fork (leaf 106115557138605) (leaf 106115557138589)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))))) (.fork (.fork (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 64)))) (.fork (.fork (leaf 192) (.fork (leaf 4362592317) (leaf 4362592305))) (.fork (leaf 8657575999) (.fork (leaf 4362575921) (leaf 8657575997)))))) (.fork (.fork (.fork (.fork (leaf 4362543153) (.fork (leaf 8657575993) (leaf 8657575985))) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609)))) (.fork (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295))) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953559201))))) (.fork (.fork (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433))) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281)))) (.fork (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 97926681115943860034904130)))) (.fork (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125908377247941))))) (.fork (.fork (.fork (leaf 1630279) (.fork (leaf 56630151012359) (leaf 98531217821732469624815622))) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135)))) (.fork (.fork (leaf 137221566992417901034094726) (.fork (leaf 128107132035269) (leaf 137826103698209809360273604))) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352)))))) (.fork (.fork (.fork (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722))) (.fork (leaf 138430640403999518663131274) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)))) (.fork (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109789777520525452))) (.fork (leaf 139035177109791426989293708) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726))))) (.fork (.fork (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590))) (.fork (leaf 100949364644899552838074382) (.fork (leaf 1712209) (leaf 53331750412305)))) (.fork (.fork (leaf 132505178579145) (.fork (leaf 132505178579089) (leaf 132505178546321))) (.fork (.fork (leaf 102158438020455122562727954) (leaf 140848787191138354948751506)) (.fork (leaf 1744981) (leaf 64327672045589)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 102762089264516544363790356) (.fork (leaf 117112149942421) (leaf 134705007239381))) (.fork (leaf 121510599237781) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)))) (.fork (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896928613806145684) (leaf 141453323896930263274913940))) (.fork (leaf 1761367) (.fork (leaf 52232641372183) (leaf 65427317907479))))) (.fork (.fork (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070))) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 142057860602721072089546950)))) (.fork (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 1777753))) (.fork (leaf 53332287348761) (.fork (leaf 53332287332377) (leaf 66526963769369)))))) (.fork (.fork (.fork (.fork (leaf 119311441764553) (.fork (leaf 136903762043093) (leaf 136903762043081))) (.fork (leaf 119311441666201) (.fork (leaf 136903762026697) (leaf 119311307448473)))) (.fork (.fork (leaf 136903761928345) (.fork (leaf 1794139) (leaf 67626206978075))) (.fork (leaf 67626341195803) (.fork (leaf 67626072629275) (leaf 138003542139035))))) (.fork (.fork (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235))) (.fork (leaf 1810525) (.fork (leaf 68725987057749) (leaf 53332555767837)))) (.fork (.fork (leaf 68725987057693) (.fork (leaf 105181121517887267174711324) (leaf 139103053717709))) (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 1826911))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332690001999) (.fork (leaf 69825498701911) (leaf 53332690001951))) (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855)))) (.fork (.fork (leaf 140202699579551) (.fork (leaf 144476007398866557538582734) (leaf 1843297))) (.fork (leaf 53332690051161) (.fork (leaf 53332690051153) (leaf 70925010280529))))) (.fork (.fork (.fork (leaf 106389051217826615441096736) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98)))) (.fork (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939))) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307)))))) (.fork (.fork (.fork (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067))) (.fork (leaf 6913024035) (.fork (leaf 7718396003) (leaf 7181459523)))) (.fork (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403))) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))))) (.fork (.fork (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 16309346531))) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))) (.fork (.fork (leaf 64328477483107) (leaf 57731139264549)) (.fork (leaf 59930162520101) (leaf 64328209031205))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 107598678076773038304034852) (.fork (leaf 128108474425509) (leaf 134706081079523))) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197)))) (.fork (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 146289027247455171178430628))) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267))))) (.fork (.fork (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451))) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711)))) (.fork (.fork (leaf 56631493189671) (.fork (leaf 135805726941411) (leaf 131407143526599))) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671)))))) (.fork (.fork (.fork (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841))) (.fork (leaf 66527500754985) (.fork (leaf 66527500738601) (leaf 108807751488355205487820872)))) (.fork (.fork (leaf 108807456308923179341512744) (.fork (leaf 136905372803303) (leaf 132506789404873))) (.fork (leaf 132506789404841) (.fork (leaf 136904835915977) (leaf 136904835915945))))) (.fork (.fork (.fork (leaf 128108608430249) (.fork (leaf 136905372803301) (leaf 132506789388489))) (.fork (leaf 132506789388457) (.fork (leaf 136904835899593) (leaf 136904835899561)))) (.fork (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 136905372803241))) (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 1925227))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755))) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731)))) (.fork (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613))) (.fork (leaf 110016824881924623630630988) (.fork (leaf 110016382146554406048989228) (leaf 139104396091621))))) (.fork (.fork (.fork (leaf 132507057823949) (.fork (leaf 132507057823917) (leaf 139104396091597))) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 139104127590573)))) (.fork (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 1957999))) (.fork (leaf 61029808201775) (.fork (leaf 69826438094895) (leaf 110621361578709332567834670)))))) (.fork (.fork (.fork (.fork (leaf 140203907735783) (.fork (leaf 132507192058031) (leaf 140203907735727))) (.fork (leaf 140203773452463) (.fork (leaf 149311710744885116767158446) (leaf 141303419363565)))) (.fork (.fork (leaf 132507192107217) (.fork (leaf 141303419363561) (leaf 132507192074449))) (.fork (leaf 141303419347177) (.fork (leaf 132507057856721) (leaf 141303419314385))))) (.fork (.fork (.fork (leaf 132506789224625) (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720))) (.fork (leaf 149915694034844014924660912) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)))) (.fork (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491))) (.fork (.fork (leaf 67627952005219) (leaf 67627683438643)) (.fork (leaf 138005152948451) (leaf 138005287166179)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157))) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061)))) (.fork (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))) (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434528969722038816768052) (leaf 112434676543674628493180980))))) (.fork (.fork (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869)))) (.fork (.fork (leaf 139104664461525) (.fork (leaf 139104664330421) (leaf 134705544077493))) (.fork (leaf 151125025727869210456785076) (.fork (leaf 2023543) (leaf 69827109511271)))))) (.fork (.fork (.fork (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127))) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 113039213253971786519593046)))) (.fork (.fork (leaf 113038991888536552793096246) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231))) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))))) (.fork (.fork (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323415))) (.fork (leaf 140204310323383) (.fork (leaf 140204310192311) (leaf 135805189939383)))) (.fork (.fork (leaf 151729562424653919393988822) (.fork (leaf 151729562420147570182111414) (leaf 2039929))) (.fork (.fork (leaf 66528440393833) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905641238713))) (.fork (leaf 152334099125940578825339096) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)))) (.fork (.fork (leaf 152333840858011647692439736) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))))) (.fork (.fork (.fork (leaf 8389615723) (.fork (leaf 8389615675) (leaf 8523833451))) (.fork (leaf 8523833403) (.fork (leaf 8255266907) (leaf 935920755438411884356153589818)))) (.fork (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 17114816755))) (.fork (leaf 17114816731) (.fork (leaf 17114816699) (leaf 16846315707)))))) (.fork (.fork (.fork (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938))) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829)))) (.fork (.fork (leaf 68727732019293) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460))) (.fork (leaf 139105067245805) (.fork (leaf 153543024963568506460930236) (leaf 2089087))))) (.fork (.fork (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959))) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)))) (.fork (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 154147487882384119948886206))) (.fork (.fork (leaf 2105473) (leaf 70927023611969)) (.fork (leaf 70926889394241) (leaf 70926620958785))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304358969537) (.fork (leaf 141304358904001) (leaf 141304224751809))) (.fork (leaf 141304224686273) (.fork (leaf 141303956250817) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4243717))) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4227345)))) (.fork (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265))) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4276501)))))) (.fork (.fork (.fork (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353))) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))) (.fork (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739))) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))))) (.fork (.fork (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4260127))) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983)))) (.fork (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137))) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373))) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4210991)))) (.fork (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4210995))) (.fork (leaf 4276531) (.fork (leaf 4227381) (leaf 4243765))))) (.fork (.fork (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4260151))) (.fork (leaf 4227389) (.fork (leaf 4211007) (leaf 4227393)))) (.fork (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))) (.fork (leaf 4358465) (.fork (leaf 4227397) (leaf 4243781)))))) (.fork (.fork (.fork (.fork (leaf 4211015) (.fork (leaf 4211019) (leaf 4292939))) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4292943)))) (.fork (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4243797))) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4276567))))) (.fork (.fork (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4292957))) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961)))) (.fork (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4211043))) (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4358499) (leaf 4243813)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227433) (.fork (leaf 4260201) (leaf 4276585))) (.fork (leaf 4309353) (.fork (leaf 4227437) (leaf 4243821)))) (.fork (.fork (leaf 4211055) (.fork (leaf 4227445) (leaf 4243829))) (.fork (leaf 4276597) (.fork (leaf 4211063) (leaf 4260215))))) (.fork (.fork (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067)))) (.fork (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755))) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))))) (.fork (.fork (.fork (.fork (leaf 4292989) (.fork (leaf 4211071) (leaf 4407683))) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))) (.fork (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4530727))) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069))))) (.fork (.fork (.fork (leaf 4440461) (.fork (leaf 4407695) (leaf 4456847))) (.fork (leaf 4424081) (.fork (leaf 4440469) (leaf 4407703)))) (.fork (.fork (leaf 4456855) (.fork (leaf 4424089) (leaf 4473241))) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4538779))) (.fork (leaf 4440477) (.fork (leaf 4407711) (leaf 4456863)))) (.fork (.fork (leaf 4424097) (.fork (leaf 4489633) (leaf 4522401))) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719))))) (.fork (.fork (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4456873))) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177)))) (.fork (.fork (leaf 4407723) (.fork (leaf 4440491) (leaf 4489643))) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))))) (.fork (.fork (.fork (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4407731))) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4555189))) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4424129))))) (.fork (.fork (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))) (.fork (leaf 4407751) (.fork (leaf 4424137) (leaf 4456905)))) (.fork (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))) (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4506059) (leaf 4424141))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4407763))) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4538837)))) (.fork (.fork (leaf 4407767) (.fork (leaf 4407775) (leaf 4456927))) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))))) (.fork (.fork (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4424165))) (.fork (leaf 4440549) (.fork (leaf 4407783) (leaf 4407791)))) (.fork (.fork (leaf 4456943) (.fork (leaf 4424177) (leaf 4456945))) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4440565)))))) (.fork (.fork (.fork (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4456951))) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))) (.fork (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))))) (.fork (.fork (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 1204235)))) (.fork (.fork (leaf 1138707) (.fork (leaf 286731) (leaf 1335307))) (.fork (leaf 1138723) (.fork (leaf 11274616843) (leaf 11275427880))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179))) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260)))) (.fork (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 483339))) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043))))) (.fork (.fork (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560)))) (.fork (.fork (leaf 14362001419) (.fork (leaf 14362435670) (leaf 745483))) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187)))))) (.fork (.fork (.fork (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795))) (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 16107266160)))) (.fork (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))) (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080))))) (.fork (.fork (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 11274616851))) (.fork (leaf 11275493416) (.fork (leaf 11677319187) (leaf 11678146606)))) (.fork (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635))) (.fork (.fork (leaf 12215017526) (leaf 483347)) (.fork (leaf 1531923) (leaf 1204283)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459))) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643)))) (.fork (.fork (leaf 13422977096) (.fork (leaf 14362001427) (leaf 14362501206))) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315))))) (.fork (.fork (.fork (leaf 1794195) (.fork (leaf 876563) (leaf 1925139))) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883)))) (.fork (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675))) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331)))))) (.fork (.fork (.fork (.fork (leaf 16644202616) (.fork (leaf 11274616867) (leaf 11275624488))) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11678277678)))) (.fork (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))))) (.fork (.fork (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168)))) (.fork (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 745507))) (.fork (.fork (leaf 1794083) (leaf 1335387)) (.fork (leaf 1794211) (leaf 876579))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 942115)))) (.fork (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819))) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 94569274638376))))) (.fork (.fork (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176))) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056)))) (.fork (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 117659019165736))) (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 11275165736)))))) (.fork (.fork (.fork (.fork (leaf 15771959336) (.fork (leaf 131952670539816) (leaf 11275231272))) (.fork (leaf 16308830248) (.fork (leaf 136350717116456) (leaf 95669054717996)))) (.fork (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 13087637548))) (.fork (leaf 109962706092076) (.fork (leaf 117659287601196) (leaf 11543470124))))) (.fork (.fork (.fork (leaf 14698250284) (.fork (leaf 11543601196) (leaf 15771992108))) (.fork (leaf 131952938975276) (.fork (leaf 11543666732) (leaf 16308863020)))) (.fork (.fork (leaf 136350985551916) (.fork (leaf 11677425710) (leaf 12550783022))) (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 109962840309806) (leaf 14698266670)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 131953073193006))) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 136351119769646)))) (.fork (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180))) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996))))) (.fork (.fork (.fork (leaf 117659824472116) (.fork (leaf 12080341044) (leaf 14698315828))) (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 131953475846196)))) (.fork (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836))) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166)))))) (.fork (.fork (.fork (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 12214558774))) (.fork (leaf 14698332214) (.fork (leaf 12214689846) (leaf 15772074038)))) (.fork (.fork (leaf 131953610063926) (.fork (leaf 12214755382) (leaf 16308944950))) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499))))) (.fork (.fork (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683))) (.fork (leaf 13423304776) (.fork (leaf 14362001467) (leaf 14362828886)))) (.fork (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 876603))) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139))) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843)))) (.fork (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691))) (.fork (leaf 13423370312) (.fork (leaf 14362001475) (leaf 14362894422))))) (.fork (.fork (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))) (.fork (leaf 1794243) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931))) (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723)))))) (.fork (.fork (.fork (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379))) (.fork (leaf 16644595832) (.fork (leaf 117661166649416) (leaf 13422518344)))) (.fork (.fork (leaf 14698479688) (.fork (leaf 13422649416) (leaf 15772221512))) (.fork (leaf 131954818023496) (.fork (leaf 13422714952) (leaf 16309092424))))) (.fork (.fork (.fork (leaf 136352864600136) (.fork (leaf 14362042454) (leaf 14698594390))) (.fork (leaf 14362173526) (.fork (leaf 15772336214) (leaf 131955757547606)))) (.fork (.fork (leaf 16309207126) (.fork (leaf 136353804124246) (leaf 1925211))) (.fork (.fork (leaf 1794155) (leaf 16107044955)) (.fork (leaf 16107921520) (leaf 942171)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 16107044971)))) (.fork (.fork (leaf 16108052592) (.fork (leaf 1990763) (leaf 1925235))) (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16107069552))))) (.fork (.fork (.fork (leaf 16309420144) (.fork (leaf 136355548954736) (leaf 16643981427))) (.fork (leaf 16644989048) (.fork (leaf 113) (leaf 9329221763)))) (.fork (.fork (leaf 10939850883) (.fork (leaf 7147429601283) (leaf 11545476112387))) (.fork (leaf 20341569134595) (.fork (leaf 21441080778755) (leaf 39033266823171)))))) (.fork (.fork (.fork (.fork (leaf 79187223900077411688054791) (.fork (leaf 83022725570691) (leaf 117877573070759544562450567))) (.fork (leaf 79791760605869319544422404) (.fork (leaf 86321394720901) (leaf 112709673787525)))) (.fork (.fork (leaf 112710479126669) (.fork (leaf 43433863536647) (leaf 87420906365063))) (.fork (leaf 96216999387271) (.fork (leaf 96217938911367) (leaf 120295719893919480815894662))))) (.fork (.fork (.fork (leaf 120295719893927177464438922) (.fork (leaf 9346855575561) (leaf 44531361882121))) (.fork (leaf 120900256599719085723451528) (.fork (leaf 29139004465157) (leaf 46731190509573)))) (.fork (.fork (leaf 83418980732527781374738436) (.fork (leaf 83418980840616371656237074) (leaf 83418980840614172431630340))) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 47832446984199))))))) (.fork (.fork (.fork (.fork (.fork (leaf 84023517438318590189256710) (.fork (leaf 84023517546408279848181778) (leaf 84023517546404981246148614))) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 118207768879239)))) (.fork (.fork (leaf 118209782161559) (.fork (leaf 88520954929301) (leaf 101715094462613))) (.fork (leaf 119307280507029) (.fork (leaf 119307817394325) (leaf 123318403314792081432674440))))) (.fork (.fork (.fork (leaf 123318403422882320981606548) (.fork (leaf 2080612379) (leaf 10537361547))) (.fork (leaf 10671579275) (.fork (leaf 103914386186381) (leaf 34636696870935)))) (.fork (.fork (leaf 52231030431771) (.fork (leaf 88521357615247) (leaf 87421577519247))) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 53330676293663)))))) (.fork (.fork (.fork (.fork (leaf 53330676293661) (.fork (leaf 106113677861009) (leaf 55528357404677))) (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 126945623585576177102004386)))) (.fork (.fork (leaf 127005338427527) (.fork (leaf 127548389367904913555996806) (leaf 127550160291364786691915910))) (.fork (leaf 97318121824421) (.fork (leaf 128152926073696271925018760) (leaf 128154696997156145060937864))))) (.fork (.fork (.fork (leaf 95119232770189) (.fork (leaf 130304812884139) (leaf 97318390243469))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 105015105904807) (leaf 131404458746027)))) (.fork (.fork (leaf 131404458746023) (.fork (leaf 106114751783085) (leaf 130572843752768134553338000))) (.fork (.fork (leaf 64325524299827) (leaf 64324987412517)) (.fork (leaf 64325524299813) (leaf 103915996995749))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103915996881045) (.fork (leaf 134702859460757) (leaf 65425170161715))) (.fork (leaf 65424633258023) (.fork (leaf 65425170161703) (leaf 135802505322675)))) (.fork (.fork (leaf 106115288719513) (.fork (leaf 106115288703129) (leaf 139101174472861))) (.fork (leaf 134200063987519584241811612) (.fork (leaf 134804600693310393056346270) (leaf 4362592313))))) (.fork (.fork (.fork (leaf 4362575929) (.fork (leaf 4362543137) (leaf 97926681079912863791333380))) (.fork (leaf 117111747289221) (.fork (leaf 125908377182341) (leaf 56630687948871)))) (.fork (.fork (leaf 47834057990151) (.fork (leaf 127008023044231) (leaf 137221566956385805480247430))) (.fork (leaf 128107668906183) (.fork (leaf 130306155323589) (leaf 114912724033677)))))) (.fork (.fork (.fork (.fork (leaf 130306960662733) (.fork (leaf 121510062301325) (leaf 130306155323533))) (.fork (leaf 130306960629901) (.fork (leaf 64327403610133) (leaf 102762974726248130400632900)))) (.fork (.fork (leaf 102762974726248130400632852) (.fork (leaf 134705007206611) (leaf 134704470319301))) (.fork (leaf 134704470319253) (.fork (leaf 121510330671253) (leaf 134705007206549))))) (.fork (.fork (.fork (leaf 134704470204565) (.fork (leaf 141453323896930263275028628) (leaf 65427317907539))) (.fork (leaf 135804653068499) (.fork (leaf 122609976631447) (leaf 118211661586583)))) (.fork (.fork (leaf 122609976533143) (.fork (leaf 135804116066455) (leaf 142056975131983386175389846))) (.fork (leaf 142057860602721072089546902) (.fork (leaf 53332287348821) (leaf 66526963769431))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526963769429) (.fork (leaf 103972048106303450790821912) (leaf 119311441764505))) (.fork (leaf 136903762043033) (.fork (leaf 136903762026649) (leaf 139103053652125)))) (.fork (.fork (leaf 144474900589715786290544798) (.fork (leaf 144476007398866557538517150) (leaf 15772475619))) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 15772442819))))) (.fork (.fork (.fork (leaf 57731139264581) (.fork (leaf 64328745918563) (leaf 59930162520133))) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 61029808365639)))) (.fork (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643239))) (.fork (leaf 147498100627510491568734376) (.fork (leaf 68726792429613) (leaf 69826438291535)))))) (.fork (.fork (.fork (.fork (leaf 132507192107241) (.fork (leaf 132507192107185) (leaf 132507057856689))) (.fork (leaf 132507057660081) (.fork (leaf 69826975031351) (leaf 113039213253971786519593014)))) (.fork (.fork (leaf 113039213253971786519461942) (.fork (leaf 151729562424653919393988790) (leaf 66528440393817))) (.fork (leaf 66528440295513) (.fork (leaf 8255332459) (leaf 8255332443))))) (.fork (.fork (.fork (leaf 17114833147) (.fork (leaf 16846315739) (leaf 16846250203))) (.fork (leaf 68727732084797) (.fork (leaf 141304224768245) (leaf 141304224768221)))) (.fork (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149))) (.fork (.fork (leaf 69827243663423) (leaf 141304358985975)) (.fork (leaf 141304358985951) (leaf 140204578889919)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578693311) (.fork (leaf 4309251) (leaf 4210951))) (.fork (leaf 4227337) (.fork (leaf 4292877) (leaf 4227357)))) (.fork (.fork (leaf 4325661) (.fork (leaf 4292895) (leaf 4358447))) (.fork (leaf 4243763) (.fork (leaf 4325683) (leaf 4260159))))) (.fork (.fork (.fork (leaf 4292927) (.fork (leaf 4260167) (leaf 4309323))) (.fork (leaf 4342095) (.fork (leaf 4227413) (leaf 4227417)))) (.fork (.fork (leaf 4276569) (.fork (leaf 4309347) (leaf 4292973))) (.fork (leaf 4325757) (.fork (leaf 4260223) (leaf 4292991)))))) (.fork (.fork (.fork (.fork (leaf 4505987) (.fork (leaf 4440453) (leaf 4456839))) (.fork (leaf 4473223) (.fork (leaf 4424077) (leaf 4489617)))) (.fork (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4456857))) (.fork (leaf 4522395) (.fork (leaf 4424093) (leaf 4538781))))) (.fork (.fork (.fork (leaf 4473253) (.fork (leaf 4506027) (leaf 4506029))) (.fork (leaf 4489647) (.fork (leaf 4489649) (leaf 4473271)))) (.fork (.fork (leaf 4555191) (.fork (leaf 4440509) (leaf 4456895))) (.fork (.fork (leaf 4456903) (leaf 4506061)) (.fork (leaf 4440531) (leaf 4522451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424149) (.fork (leaf 4456919) (leaf 4473303))) (.fork (leaf 4538839) (.fork (leaf 4473317) (leaf 4456935)))) (.fork (.fork (leaf 4424169) (.fork (leaf 4555249) (leaf 4424181))) (.fork (leaf 4489725) (.fork (leaf 4522493) (leaf 4555261))))) (.fork (.fork (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 1335435))) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 1335443)))) (.fork (.fork (leaf 11543928876) (.fork (leaf 10200834072) (leaf 10939990040))) (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 95667712540696)))))) (.fork (.fork (.fork (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680))) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (leaf 109961363914776) (.fork (leaf 117657945423896) (leaf 10201292824))) (.fork (leaf 14698086424) (.fork (leaf 10201423896) (leaf 15771828248))))) (.fork (.fork (.fork (leaf 131951596797976) (.fork (leaf 10201489432) (leaf 16308699160))) (.fork (leaf 136349643374616) (.fork (leaf 100067101294636) (leaf 11543273516)))) (.fork (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 117659421818926))) (.fork (.fork (leaf 11677687854) (leaf 117659958689846)) (.fork (leaf 876635) (leaf 1925339))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [5, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [6, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 15 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 1 2 (by decide))), (sz.lift (by decide) (m.bitC 15 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨extraU0, (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 0 [5, 3, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 15] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 15, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [23, 17, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 23] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [53, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 23 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 1 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 2 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), (sz.lift (by decide) (m.bitC 61 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed32Bank.Shared0


namespace Packed32Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x34b014b4325a092c012d878b038b40c5a1a2c0a2dc0458385a0c2d02160c16c1058005a1fcd07e60be6f03e60de682f3407983b9b06e602e6867341398039b87b303b340d9a1acc0acd80b307334199a04cc18cdf0466006687d341e980e9b0da605a680d343a981a9b815306534129a014c1e4d839301934349a0a4c024de1c4c0c4d0226861302136004c1f8d07c681e306e3705c601c6876341b180b1b0cc604c6806343d181d1bf03460d4682a340518391b06460246862341118011b87c303c340e1a1b0c0b0d80c3074341a1a050c190de090c010d0f068383018361a0c0a0d010687030303702060c068203400183feb07fa0bfa81fd437e817ebe03f41df506fa817d067d609f401f50f7a83bd01bd70d7a057a80bd439e819eb027a0c7a823d401e83eebc1ee80eea1b7505ba01bac3ae81aea05750cba04bae01741e75073a819d069d60a7402750e3a831d011d7f0c3a043a801d43f681f6b0bda03da86ed41768076b876d036d40b6a19b409b5806d07ad41d6a06b41ab5e0ab402b50e5a832d012d618b408b5005a87cd03cd7039a0d9a82cd406683a6b069a029a864d41268026be1e340e35031a868d028d602341c35061a810d060d7041a001a87f541fa82fab03ea0dea82f5407a83babc1ba80baa19d504ea00eac3da81daa06d50d6a056ae02d41cd5066a81350635608d400d50faa83d501d57e1b540b5501aa8755035560554195504aa805507957072a032a8695414a804ab0e2a062a8115430a810abc00a83f2a0f9503ca0dcac1728072a1d9506ca02cae1994099500ca87a503a5606941a95054a80a507257c1928092a1895044a004ac3e281e2a07150d8a058ae03141d15068a814506456091401150f0a838501857868502854042a1c140c15810506054102a00141fe5c1fc82fca07e50df205f2c07c83bca0de502f20cf2ff04f200f287b941dc80dcb0d72057280b9439c819cb81390639411ca00e41f6583d901d9436ca0b640365e1d640d6502b286590259601641e650732819906997053201328719418c808cb0c320432801943f481f4be07a41ba505d280e9076960da405a50cd28269006970f52075281a943548154b01520e52832940948314bc1148014a1f2507920392c3648164a03250e920692e0524192504928049078960e2406250d12828900897e1c240c25021286090209600241fc507e285f101f170de205e280f143b881b8b02e20ce28271403883d8bc1d880d8a1ac505620162c3988198a04c50c620462e00c41f4507a281d106d160b4403450ea2835101517c3288128a01450f220722c0c88348a0a4501220e22e0c4404450c228211001161f840f8503c286e102e1780e1076141b0a058419858261006143d0a0e840685c3508150a02850e420642c0908310a088500420f82fe0f0407050d8282c100c161d040d05028286410241700820f02838140c08340b05020102870141808080bc3008100a00050ffc07fcc2ff00ff21bf905fc01fce1df80df902fc867e027e601f81ef9077c81be06be7c15f005f21cf9067c027cc31f011f200f90fbc07bce07781b7905bc80de075e60d7805790cbc825e005e7879e039e40cf21a780a79809e071e418f204781879c10f000f21fb907dc0bdcc0f7037720bb901dc0edcfc1b700b7219b904dc00dcc3d701d7206b90d5c055ce02b81cb9065c812e062e608b800b90f9c83ce01ce786ce02ce406721d380d39814e064e4127201381e39c1c700c721a39051c011cc3870187204390c1c041cf800e07f641fb217d807d986f602f6407b21dd80dd9c0bb033b209d900ec0f6cc1db00db21ad9056c016cf0e6c066c8136431b011b3006c0fac83d640eb036b382d600d643ab20d58055986560256402b21e580e59ff032c0d2c8296404b038b3062c022c8616410b000b387e603e640f321b980b9980e6076641b3205981999e099801990f4c83a601a661a980a99014c872603267024c0c4c8226401303e33078c038c86c6416300633e1d180d19028c86460246601181e19070c818606867050c010c87064183008330c0c040c800643fd01fd3c2fd00fd21be905f401f4c3bd01bd205e90cf404f4e01e81ee9077481ba06ba60ae802e90e74833a013a7e18e808e9007487da03da607681b6905b480da075a706b402b4865a412d002d30f340734819a434d014d3c04d038d20c6902340c34c10d000d21fa907d403d4e1ba80ba901d4876a036a605a819a904d4806a07aa7c1d500d521aa905540154c3950195204a90c540454e00a81f29079481ca06ca60b2803290e94834a014a7864a024a402521e280e29818a068a4145202281c29c18500852182904140014c3f901f9217c903e40de4fe0bc803c90ee483720172619c809c900e487b203b2703640d6482b2405903993066402648632411900193c3e901e9207490da405a4c06903a920d4902a40ca4e094801490f248392019261a480a490124871203127c08903092084900240fc4c1f100f121b8905c401c4e1d880d8902c486620262601881e89074481a206a2782a200a2439120c88048986220222401121f080f09c0e1036120b0901840e84c1a100a12190904840084fc3c101c1206090d040504c041038120c0902040c04e080800090ff883fc05fc607f01bf105f880fc077c7837c017c433e209f001f187bc03bc40de21af00af1c05e039e20cf102780c78c11e001e21f7107b803b8f86dc02dc406e21d700d71815c065c412e201701e71c1ce00ce21a7105380138c38e018e204710c380438f00380fd883ec40f60376305d801d8876c41b600b63866c026c403621eb00eb181ac06ac4156202b01cb1fe0cb004b10c58822c002c61f300f31039886cc02cc701980e98834c40a60326304980098878c41c600c63c3460146202310e180618c08603062083100180fe8e0fd017d103e886f402f4603d01dd106e8817406747c13a003a21ed107680368c35a015a202d10e680668e04d018d10468803407d460f5007510da882d400d478754035440aa2195009518054079441ca206501a51c14a004a21c5106280228c30a010a200510fc807c8fc0f2037220b9101c80ec8c1b200b22199104c800c8e1e900e91034886a402a4602901c9106488124062478224002443e220f10071186c402c4406221d100d11c0a203222091100880f08c1c200c221a1105080108f870403044082218100811800407f841fc217e007e1c37c017c203e10ef006f0c0bc033c209e100f00f70f0770037086b8415c005c30e7006708138431c011c3803807d841ec207601b6182d800d843ac20d600561fc32c012c201610f300730c0cc034c20a6101300e30e0c6004610c308218001861fa00fa103d086e802e8780e8076841b4205a019a18268006843d420ea006a1c3540154202a10e500650c0940314208a100500f90f83c801c8436420b2003218748034840a4219200921c02403c420e2103100d10c144004421c2106100210f0c100410800843f801f830be003e086f04178007838770037040b8219c009c1807007b041d8206c01ac1f82b000b0439820cc004c186300230401821f400f41c0e8036820b4101a00ea0c1a800a82194104a000a0f0f200720819043480148301200e2083104088030838210001043f020f80078186e002e0407021d800d81f02c00cc08260403003d030740034086a0415000503872003204090218800881802007c041e0207001b01e0b0003010e8083400140619000901008087800380703000d008280404003803060002008600410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2c1105894d2a612e20b930496834b47a520bf112e485c2c126616730b058346c10e21e0d05894f4a612e20b9304a485eb43f6209531b508582a4253080104b8879ac1ad60b6b0b3982dcc2ee60a730b858242c17e61fb104388252417e20c510f848ebc25f93162705638a2024f931fff06f585c6c5b9133c98fff87bac1a362dc9855e8244a6b93175d04ce4972612e2214905c94a7262cb61e7a98e4cb38443933389052c4fb2610020915044087f842e220891053c87d8245930cb504ce4f32650920ac69664c2f8c3d060ab29264c7994106538c9860085ed41aea1f210460831025e93092d19a44dd263e9a0c75060087d347891334984b882e4c1a5a2d4985f882a2c1b5a08f304cd8254a62931e35062048526125a0d2d11484b92611e60a8a9b24c281c3c0e3a49862d8256c2c4e32409124c31d478932a111624c34d4188134498b398582a48930c3104404e12612b61e069424c256c177530498fa688126146a0c749fc4c267412d20c409bc4c245417261eb304d98254a67130c010676829a418d2358984ce82464188139898f7982fcc2ce61773064d82dac49a21f6c9344c300459c20a590b0c859a418813c8986b8834542f260c6d0f52826942fe20c090414833525e1316cd13c84dc2610020c910448859043f8208809184c7bcc2c1621509684c23b417260bed0bf68254a521309150b9e8bec465e22a091d04836cc49e13a099038890225413091504be82df440e2094f06d9890264fe2170b0545859cc11e61e6b068d8266c72e127f18400825c451e232d1043887ec43eda09490f3582dac17e216730bb9831443e120a7305f98ebc611021fc10b884cbc6122a08251278825f416fa094e9278c363c1afa08be9478c24542c16090b0585859cc16e608f3064d837cc1ad6089b1cb882a542d2a2b910fb64e5c6122a0b931d388363c127e173f06be891c4117d3a71848a82e4c12fa0b7d04a78213c2c9e247186d987c4c2e2626110fb6481c62d6e0b7d0bbb4bec610020915047685f142cf23d311998859cc14e622b104858342c16e6177306f98592c11220c9105cc85e6410421e411a1848ac6100209710476821c43f6236d104a4837cc17e20b7306288292c1732162906108220266631ef30b058db427a630801047685c2c1116167305b987bcc2c16084b06b982244192208710fd882e642f321e2105a08d0c62c5208809218c25c4122a0b930be2859e410e208910648832241b5a0a1104a9879643fa617d3049687d842db20ca905a84c746122a0bb1043885b143c6136d1848a85f142cf221509568ccc84121532d184b8821c43f620c891a68c252417e124d184b882e4c175a0dad1068c2fc4165a095297a8c245417261eb304d985a543d2a09531ea8c326c13361673047987bcc2c160a8b10a8c21c43f622e5184b88224419221e490f8482fc264a31fbd0b5e8267278a3200106204b1461022176105f849146175a0bf09c28c59cc16e6170b1028c37cc1ad62f918fb68ae442ed9279185ad894047b212b9184b88224463220c909ec8c216c3cb60c5b04ad85f1c124e232098c8c2d2415120bf09f48c291c4022095b0b1d8f08275230c5b1548c5f1c1325329185b18313245230bf104a982a2c11e6099a9248c2724122938918b5687e3251232b110b388d04412620c3b18608316c2f8e23209588c2f6c10760c5b0bad8589c144e23209288cac843f693911868a833b42ef22ce1052c8330c12d23ce09308c2f4c126609529508c33b410ea0c750b5a8ac8258230bd30b964d0461ae216710f38824c4568130118b3985eaa40230c0106b88211c148e1e47062d8256c2eb60bdb0b1d82d6c2ce21e710ba8823441612093106204fb8619da09bb046382b0c19862ce1052c8357479c3163d04ce4b3861a2a1779062c4938610ea0c75066182b0c147a095d04ce4bd86180208c705638316c12b6085b061d85f6c3c0e2a609ab0c30042c4e092705938316c12b6175b05ed8281c3cb61e3b1530c31d418823c2114304f18618760c5b04634d1862d5a35a11cc085db250c316c10f384c186180217db0f03859c42e42087493d0c231c158e0c5b04ad8211c2c4e08271c104d6862d5a08f492d0c34b4125a29a185f885eb412a521a1922085db27d430dad04a94ba862fea0ac29b50c59cc193526a184b982eaa75430b7306b54aa8619da20a10bc948a8618b616269e50c34543c2a1fad05644928619da0d9304c987a8c718120a186c98264c15c61ee30f698328c13392b21849a8267266430b7306f948c8619da179306c98264c15461ea31490ca9043da53121941085e4a42430ced06c98264c3d4629409310c888418813a2184ca8279417e1322184ad8796a444308d10f384f0861ae20d1506e485f241611382199a085e4a504308c705638316c12b61627041389f061b26099305518d3026783179304238291c18b6095b046385f1c124e174306c98264c15463d409b60c5e4c118e0ac7062d8256c108e162704138c50269830ae30f69493063dc60b3c9c60c7b8c133928c18bfa8297a61830d710b1382c9c18b6175b05ed878ec58812b418ba882c226683099316a08f5063e661ed296a0c33b41b26099306518a506187a099c98a0c364c5c823e41861987b4a5c830ced06c98264c3cba2a4186718267264830ac71120c2b0c57020cc29620c2c242ea21e709220c59cc3cd53841848a8284410f20891057a8a6043de537818b3987bca4f030a0304ce4ee0612e609f295c0c33b42f260a030f0189c025b030b2d0fb64d6061586268106614e6063cd629818b3982aaa63030d5b0483486063c061ed29f40c245415ca16e9065c49a0619da179304c18360c133a0c030f694b2061306099c9a40c33b410fa1ebd04ce4a20619da179305618330c2c0609031380c26743d061ed29580c200412e21fff0f4f87b7c10fe39009280c5d6c3c8d3901844082fc41ae6210185b98222a7c030d150bc985ecc10e61ed29d00c300419da0a59062c831a414d20c19050c8267418821e471000c5d6c16b5) (ReplayFast.packedGroup 6 0xc0104be8d20449f2084705238791c146a0c5b04ad85d6c140e08870b8382d6c176a0ab5114a4e156654a0ac2942ac316c108d305591508f80240ab0a7306b98be562ce60b730f358222c2d3633959bc48dc543ed93d95848a85a547aa2378892cac200412e21e6b05b5859cc2ee60a730b8582fcc11020bf106b083242452b0c410b3a85b841ae934958fba892561586389586438596c198d3095855a836d2412b176d05d88bc5658320d6a9b8ac93442ed92715915085f1a762b0c5b05034ac562ce60c9b1bc448c5617e627a90bb982dac2ed925158481828ca722b084f0654831ba622b164f0654879ba7c2b0d71068a87d2419920cd49d0ac7db4542b3aa105254c8566f0208ca910ac91043ed93c15867685e4c3d460aa313804e0561ae20d151bf285a343f120989066a4df961ae20d1505c48312419a933e58b918301247cb179306c98264c42420aa30f998291c3da621e584ad8249a7dcb0915053c821e41a9d26e58bc9822cc3e661e4c9972c35c4191a3af90f864b3962f8e0c27062d8356c10b6084717d248396122a08ed05c987b0c13860dc30f9782fbc3cde0bcf0572833143f4a0845060285f2c2ce609ca9f32c2dac3ed92e658b8582fc26ccb0971048a82e4c1ae60b73044585a6c17e20953043287b944b49286586b885e4c105a0a2d0f864be962f7631c89bd2c25c42e161e8b184282fc2674b0bf312e285dcc1366092b04ca49696122a0a7306b9859cc16e60a2b0b4d8fd126d4b08471352c2eec63913aa58bfa8247a554b0d030bec4ca965bd222a59c2482b1a794b0c0104dc824843d7124a584dc8596c16f528a58488826e2614b0de90f4c4829610960c4b0b39825cc2d960dcb1592c33e4180933258b39828aa464b167305394f4962c2a09b89692c364c13260aa30b7187b4a524b0df305b98292a424b096b04b982e6a5c4b0d830f4187c624c4b162704938316c12b617c7052389fe2584b0ced06c98264c46421ea30b138267418b6093d04dd8b3824f8b0d830f4182262578b36a10f354cf16122a16e905728cb125b8b0aa30f018c7624b8b091505c987bcc17e616730bb98326c1256378904a987b94132932c5848a87e9419521e991a62c212c1496167305b98326c3c563f459bc4826525e8b1fff04ff85c5c133e1f7f1afc8d514408a34451e104d51618020d150bc98235417661fb30f698589c124e0b27062d8256c2eb60bdb0f2d878ec53d134458b1d878ec12b6175b05238cde2408b20111c344fe163ffe3b850527825f41b1d3b858fff835f42efa0b3e91c2c58643c323f8896c2cf8041585358584ad8291a4b0b0c7706f1833da530b300504134c61618b60b8690c2c23b4150617330f7a832e4171a3c849542c2b1415ca09949142c25cc13d53c858bc2820f43ec5348585bc85de42e1d388584dd82d6c4d11308585d685d22410b1e4b046589be25e0b080105508268411013b05928283452560b09150b7482b943f093d05868a87f8c182a20049282c240c11ca08389482c36843f622ad104484f81611021ee9059c4d8162f26084705238cf0418b6095b0be38249c13260d9305718f902500b08bd119c4c01612b60ac69002cb3243c9a1745055a87c624ff30ced04c98f7e41b2533f98f518267247f3212106614f7e63d4609e304ce4d7e6180217c705138316c2eb6085b061d820ec784229e8937cc596416713af984248274255f308c705638316c12b61627041388c8249f30d4d0ba682efa51f3364916f44c3e618761e3b062d85d6c2f8e0b2715504ede62fea36491fec4cde6164e232091bcc33b418ea0875049a88b224af31e2d05b64e5e612e2091505c98c06416d93e7986b885e4c185a0a2d05264e9e61ae21e09048485fd444813c7986b8834541772097905bc85de43ef21f5504aa88ee43c12090916f48bba42e9a1e9691dcc35c42f2634b90416828b42c5a1ff10bfa83004146a2de90b038596c11b60c870f43825d4111a1f4104f04d2e65ad22b390ba68353418be0b1f16f4891a44941373986ad8309a4e731fc71d9cc596c15f52b3999f48bfa4407123398f9e82c727a730971048a82e4c14ca166511484a4e62f460a32989cc29941329213984b985d2a7c730971048a82e4c114a0ca504ca4a8e610020a730f45822ac155608810ba4829d414420cf4981cc5aa4163920399248897627fb317f50676831d410ea163511644af66140e0907062d8356c2c4e0c2715504976663d23d589cecc7b4c174631d98f96828ca43b30c0106b8833b42f262b8105018780c133a1ed3065a82f8c59920b3d0fd682c24115a09750bc482b842d1a0c410fb48218c2e3216f90b824f566122a08ed067685e4c2e9a17c5065787f3c2d2e085f041f835fc1a1e0aff05ff8368417ea0a11044887bcc1be60bf30b3982dcc2ee608cb045587dac19360a4b05b58de2414ea17f5051a8b7a4140e16070f038316c2cb6095b061d82c1c170e0b470b138321c158e1675198c8ae0414061e0304ce87b4c19ba0cb505f182c74167a16a91a0c4cc661ae217930f3a82d0c3c5a08ad0f968220c16da0b090f698fa0470820aad0f9987fbc2e6a1f310f264f066195a0a32960cc2dcc12153419857487a6248330aa904404e06614ca176104ec4c06645d20b2d0fe98e8825fd3174d18f482ada4fd30d5b04838b7a257d30d4d06eb4cfa62e9a0d4d18f482efa5bd317f510244d7a617261fd30be98376253d3341113104c7a62fea0a35063a8bba6140e0907062d8356c2c4e0c27119048ba6172608ab05558326c14ea0953054185bd261d30c83058e483a61002170b0445859cc16e61ef306b98224446d30ca10f50822025ad3168f0bcb85fd474d1396985c985e4c155a0dad04a98274c3da62669857182aca74d3174d04a783534171e3d9112508dd2448d3318106134e1a618023d9115888a2444c413fa98b3a8231c18b60b0693d4c7bcc1be6167305b985c2c121632d096d4c25c417261ead1f54859cc2e160c9b10684faa612e20b930b05831ac1a361fb10438836341912)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8ed05c987ffc140a1e0506e182ea449a2283d0fbe82a7c3f7e177f0427824fc3d9e16bf057f8a4242fea0d030666831cc164a312105614e9f611da0b930f6185c8c2dda24d0963ec25c41ac22450923ec23346c09387d86b082fc250fb080104388a6f42c82171097dec2004677a097093dec5ab42ed93bbd8b7687bb449a133bd8448832442c820d6105f8879241692209494dec25c410e21fb106288792417e136bd94e48331a4d7b080104b8821c43f62271d0fe08f7d2597b1f6d105e85db2497b08ed05c987b0c13860b12905ec34b4125a2cec979ec322416a1373d860882fc24e7b0a7306b9859cc16e6088b11844f4f619120bf0969ec94f41339353d86b4830e24a7b084705238316c12b608c704938f8041185363d868a85dec13f617450fa28309415f13c3d86b485b841871343d847682b7c2fbe0b1c941ec23b42d8608ff058e4ff761a2a0ced04638331c18b6165b0bbd8211c15f6099d05b487e8c53e939dd8539835cc2ce60b7304458f3725dbb2fb11b688bc542ed93add86b88345418763f35126e4f3762c161e6b19f687db249bb0c01042d821ec1af60c4104ac8f2925ebb087b06bd8256413713b5d86b88345417921fc905844f5761ab2083896aec314417e1355d84b88245417320a4b0b2582dcc2ee61e2b06858265411120870952ec314464bb083104404897618b6087b06bd8dd5268bb2f9d182e491762ef609fb057c8251260bb0915063c832a44ea92f9d84258592c2ce6177305398ce762e160d0b138e4f6761ae20d150bc9822a4195208cf061c836543eca08e51b4ec2c243da60ae30fd682aca653b0801108e82452793b16bb04fd87c642e89249d867c82012713b0d1b044d859cc11e60a730b8582c2c4e3b0871188687ec2563b0825048a4cc761a2a0b650b6885a125a3b0801048a8582c1b16084b04388847617320d9904a08afb26c3b0801048a8326c2d36099b0b3982dcc11e6160b06c58212c1ae60a8b043887ec417320d9904a08c43457db0c790fd44cfb665a2176c91f6c211c3c8e0c5b0bad8e2124bdb0ced0bc987bf413fa1f4290f6c216c3cb60b5b062d8256c2eb608c704938791c51013ced8f1985a0a59db097105c985c2c193629a09476c20cc12a530ed8539859cc1a353f6d8539835cc6edb167305b987bcc3cd6088b17c848db62e9a08be9eb6c34542c4a3e6d1b028928415f217c7062d85dea7cdb0d150b12825146c0a24a11536c9f3413f5326d92668245244db1679048a4f1b650aa099c9636c7ffc10961eeb0f4c82e6413520cbc9036c222c17e13fad867685e4c3cba0c031a608324a575b0d150b928364a475b091506d987a5410be0bff057f8f652535b0ced0b138249c18b6095b04638291c59020cc29556c87947c0132ad8f8a832543d2a378912d28326c1336167304798582c7e5b0a8b1e964bcb63cd60d6b0b3982dcc14e6170b04858f4b610020971043887ec42ca209511b064c4b618223d749096c211c148e0c5b04ad85f1c124e36d49516c79741339322d8fb685db4175a2f489616c2fcc462a17731f324e0b610021fff0ba683534197a08b50b1082e624f9b0c5b0be34ef362c220bd11bd24cf36699a0c0491e6c212c3dd62755065e85e624b9b0c2105cc4e7363f5a0d8313344c736163a0cbd1f66c7dac2ce61eea9b66c245410ca0a5104ca836c4100a0985067c4b3363c1634cd84b98372a499b1fa50b6c4e336192228cd847687bcc13e60df30b39825cc16e6178b0fb58372c12160a4b06d889d543d321799058e87fa4429b179d06c2858125c9b0ac905844d936122a08ed0ff08224441d21ef304f9837cc17e6167304b982dcc2ee61e8b0b65822ac15561f6b064d8372c1496092b053a8de246d1a0995164682c742fd21f3505cc82b7415e9368d84b882454162a086505f882f8417a230849646c26a4511a1e990f42833e2511b08ed04d4830142f3a17989786c200412e20b9304a9896941936099b0440859cc11e61ef305458ef541121310d8400825c43ca20a511b06c220417a20bf09d06c23b47baa17989906c200412e2088105a88308411121f0904ec893d2601b08711b8487ec27feb1ef304f9859cc12e61e4b0ba5879642db123f58ba685a5a7beb17110f8482d426beb17c5048a497d63fca0a151b7a4a7d6150a1685061285be27deb174d04a74bbd62e9a1fce9b7ac2c244deb16f90b688221255eb16f90bf182aca45eb1fe104404f3d6100208ed0b148edd249eb08ed05cc87a643f3a1fa8907ac2d4410e13f75848a859e42f1d37758bb5823cc1a553b758400823b414521e990b5b4f5d63fc2259496bac316c110d357585bd8596c3c4d39758f698267462eb35850493485d619da08c705638316c12b608470f0382674196a0db49e3ac92541ae92c75862d8216a68eb095b04c3491d61a2a0d830b0a85d0c19aa16c706ad8201a6f6b16750bba49ed62e5a0b6c9ddace6d459012bb58f39835cc12e60b730b55832ac14ea08f49cdac5e4c1406174306c18e7627d6b0a07062d8211c2c4e3e011dbc4aad618b608471b2448ad619da17930f7e827f45bd217f50f038c0143e8520b584ac87ae27e6b0a1505844bcd65bd2373585038316c108e16271f008d922466b165b0f934f4d612a60a3306d6895e24a6b1fff063f87e3c16fa1e3e909ac5d0c157217d8971ac5d0c6c6b09030f69498d61b0617429d1ac8b243f692a35868a85e4c108e0c4705238316c2cb6095b0b3d82dec124e3b050f698360c7a4927d5850c8267277ab0be105f84af563cc6095299eac316c13f523d58b3985c2a7bab27551cea4b756464a32d49aeac3244524a17989ceac22f4163929d58b278f35459a921d58ba68343a7dab174d06bf4bb562e9a083e9b6ac5e4c1b2609930b518d30265ab2369040048b562df208849e6acc454179d2cd58f97883942dd20bee9c6ac200419421e990410822427eab33550bc94bd561b061ed29baac25642d712755847685e6413ba1e9899aac7ccc11660a4c9eaacf8042c4e35559d8a8b7a24aab) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8a7057d8321c3e4e1e07045d8f80442861ed315f582c245bd21e151b698232456e52beb8600835c4122a0c6d0b488364417221791055382d5c3fae16370f9b820242e0a088504e4821a41b461797055b859e41b66174d1fb5820a43d9a0a709fb5c91d410ae0bf505088948a76d70c0106b88345419da2a430fa1823547c02162704938349c18b6095b06ad833ec140e0887052387c1c2cea1e751bd5836442f2220a3044282da4161a3fab84ce828f41b6937ab9b698b7a24f570d710bc9820b42c5a1e7506438596c2c0e0cc716f48a90c129a16b313c94faae1ae20d150bc98c2ac105a08370faf825fc7b0627830b5982d542e9a35131ff94c2ae6f962a2b045b88caa5e57167b0f3d8316c2cb6162706638af8a46572e2b062d8221c118e0d7515218f8041a4e167506ad87c1a5c570b070b138f8042cea3c749515c30041a2a234b16e582d54548608c706638316c2cb6085b0f3d8d4f4188137cb8600833b43faa1fdf1f518f1d460aa088696e5c300475960c3906b48310410b61e5b062d8256c110e170718e94eb2e18020ced0bc9859ec3cf6097b062d8596c12b6085b0b138331c2df60c41152187b441ad23e0105e185a1246970c0106c08c52c52963c4b1e698f5525297224b068a4c52e1a2a0ced0bc982f0c2f861fc3041185d4c6896224b85aa8f12e54863fa91e3a4d12e1a2a204b15218215411aa238a9025c331c158e165b04ad82bec190e1e071e45822124717208b044285b446916290b19458316c1a760b070bc38d74c63a60c870b2d8581c2f69328b85038221c79172de90b8687dd269170d71158582c245bd23b15061d4822e19f616fb062d8256c160e0a8718e94ac2e1ae216d10b8682c243eea2d75061d4942e12c2260a9c85cd02c10e1290b8fa682ad42e622de90b268c614140d260b99058793c10d235229905c24542cf229a29e05c33ec67aa0b449a05c582c1a1616730bb987dac2c963a0c9ff9c34544f262a730b64823543f2a2a4310f68231c198e0ac7062d8596c12b60c3b0bbd82c1c108e1627045382bec190e1f2705dd8781c63920d710bc9828d463a61ee105848b7a41192257310a187b4c56e72ed30b8682c347fba08850f418abd24ae709150b338315c18de1e6f0b5787ebc111e16791cd14e9ce12c231a29539c30041a2a21d3051a894cc548621ed04638331c158e16c7062d8596c12b60d5b061d821ec2d0e08470b1387b6c15761e7b0f4382eec3c0e0807066a8c724796616e11c5983104141a1f4d184a4f2ce2f2623831e3187cb43da538b386b8834542f2616e10f708274416121e15050a87b4c1ab21f2d0bec82a34174608e89299c30041ae20d15042a85ecc7c0216270f138249c1a4e0b27062d8596c12b60d5b0bad8281c110e0b3b0fc38796c3e0e1e3b16f487d3463a616e10f708310416122dd38bda8d74e18020c6d0b9083484514531d38b3a835d243a736d31eaa8a38a5da716750f3a4db4e1ae20d150bc9828d479a63d6315214f34e18020d71068a833b410aa3e010b138789c124e0d2705938316c2cb6095b06ad85d6c19f608870463837ec3cb61f7b052387c1c3c761f430b3a879d41aea08ad058685c342dc20b090b428221418820b690b7c8267416621719061e85d124f27080106b8824542f260dcd0416858b4102e17d70b7b85c7c16be1fbf051a87b243cea0c870b2d8581c198e1f43044182fd45bd21f4d055f85ab42eda1e6b0b39829cc2e1608ab0555829d42dea1fe1044085a846b05351386b885e4c782622131909820b4145a162d0437828d419a21ecd19f14c84e682630129109c7b3445693c1384b787b346bc53413868a8235478423c6115214c04e3d9a2de29009c2f6c2fb62fe3862d8256c2c4e0ac715f1cf804548533e38f3a8223468ea0a8696f1ccb8c55c535e3867685e4c17861fc30411828d419a20c8d04428361c2eb61efa9571cf80459c532e384938256c60c235609671ca90c158e095b18308bd8251c732a515214c38e42020cea9071c2da43f4608dc97b1cd1242f9537639482828443f2d3b63841c8daf4158533639e988bb7246c70b690bec4f58e118e0cc70b638316c2cb60d5b061d8589c3e4e080710a1833543da61e151e3187b8416113c63923a8ce8c2cb60c7b0f3d8f57250c708791831c28441121206385b985c6c3e252fa384b882e4c1be21f7106298ea8a67470d150bc985fec198e0cd5065985d0a7347096114d1c368463470bf51091832427d470c01067682f543faa0d749d51cf8e42c560d2b04b9823cc14d6176b0b9687db271470961061c4a28e10da0ac89851c8a842cf520a38600835c41b2217910b04822dc14ae3e010b828589c18b60cfa9a91cf90c3e092523909187c427247212304484a48e1a06322305d74848e3de60bf30b3985dcc2e160b6b1cc485db264470c0106b8834542f260d6504348b70c2cb60c7b0f3d830e42fb20c6105d28356413060a190ba18f3243f312dc38676836ec198e1f990b1e85d0a63870d15067685e4c17860823054b825bc1aca08690f82833ec15f616fb062d8596c12b6087b06dd8331c12f61f990bec884d41ab12b439ea18316c13760a589ea1c33b4108e099d059a87e8c11ba2e4306a34850e3e5a29389f21c2bec5c87165b06dd829624c871ed30b01898d254870d0317504c90e2f2608c7056385b1c18b6095b06ad8589c104e08bb04038264c791234c093c1c34542d9e0b7f063988e0e2fea3d83851a8340c692935839c4187bcc1be60bf30b3982dcc2ee60c0b048582dac7906176c9541c25c41762094918e84f20e12e216ad05d68b57463a1388384b8824543ffe2fbd05dc82254152a1679053c8f37450fa16730f058242c16161f6b064d825cc16e608f3067982e2c1b96172b050d835ac11361f6d0bb68b1f42e220b4905f8831441a5a0b2d0b56836b45a1222fd141e8d0f479fa32fd125e893443efa17f7054f87efc2efe093f0b5f8a4242fea1f4d051a8fad418e932fd9d3e8d3f245fb3bbd04764f3f6186a17a90ba04d3f61a2a) (ReplayFast.packedGroup 6 0x2c8f0bd8820c4791f16a104404b23e100209710f588794414a2088105f882f0461092f0f86b883454641e0a090b0482a9c1b2e1f37055b8de244b4a16cd064d8266c2ce608f30b0582a2c43ee0925138e8295a641f08ed05c98aedc123a1ec304e18370c3e2e0c970bcf879fc3dda17ed05ff85b3451ee160b0f05859cc12e60a730b8585f2c1b9632f710fbc869c198623e50be38316c108e162711204cbde1a2a1625049282fbc3cde0c4518868281251ef0d150fd8821c466ee0b2504928593c3cde3c77173b4cdde5e1221a7066188f942f8e0c27062d8356c180e084704838c25a5cef0971068a8589417de2a778fd8829442fa20bf09e3bc20043ffe170b0445859cc16e6084b0f758c5ec1ae60cbd04a08973411012bb786b88de24488e25a5064d82a6c2d36099b0b39825cc16e608f30f798582c19961fab06d582a2c181a3a3705d08782412120da70f4b85b34466e21a7066188f942f8e0c5b04238589c74f12337868a824944e3a1e669a9bc33b42f8e0c27062d8356c180e08470483821d446f23a169d1bc200412e221d70bd087e8416212c3784638316c10b62dd69c1bc5e4c19860ac3044185ff411722727063387e9c1b0609030b018f75e535a1ed296ebc231c158e0c5b04ad8211c3c0e399690ebc34546aae2ad70b7b82dfc124a3e16956bc9d5c1a1e080104b8834544e3a1fb10438835bc184a1fef041885f445aba088093abc3454164a09250b668f3d470ae2d579b538a3e26aaf2097144b8ce5c108e1e47062d85d6c140e08c70be382d6c198628570b6688f941b26167706d18e15e4e3a1eae942bc30045b2e0c75043a834d418821fb1055a87f44177d339794cb8317c51f22d978fa682efc4b2f1fd10fd84e65e44920c0094cbc5b34492e0ac710d38256c104e099313fc8928418c6176f058f858c4135a084c924bc330c4bce0ac2944bc9c5c2f253097970b833b2412f09710bc982fc4642e27178b7b87d4c16fe16cd150b8330c158625e704238316c2f8e0d9306d18f85e4e3a086e970bc21d4542237491d0bc28f43d692a17920b833b2642f0ced13738db9c2d9a3de7120bc231c158e0c5b04ad8211c1b8e1e070413892844ff209930509878f410e93de7866182b0c6d4e25e790908309c1ab609070676828d414063faa9b73c343c4d4d26e78bc98234c574e3267068788d9c118e0ac7062d8256c10b6084705dd8316414b231a713b3c300419da16690f348d62246cf0cc304418360c195e21670b138316c7cce3ee090b3cfc1c7ccf0847062d826ec18b20ae90508832e264cf0ced0b668869c19860ac30f4188f942f8e0c27062d8356c108e090704ce8257418e92ba79e7a89a9a674f16cd10d38330c47ca17c7062d8211c2c4e3f0698d3c9c741add21a79b608abe44f42253c9b53cd554108d26a78400825c43f620871062887c2411021fc105884929e19da162704938316c12b608c7052389e04158527278400825c42f42086104ec48c9e11da0c9b0b4d859cc16e6084b067588b1c173217990633827a46071262785b38f8e4458e0b730f154889e10020971068d8226c2ce608f3053985c2c16160bf1043887ec44f8f0c5112244ef1e17ea392295e3c2e4c12a60c9b0b398306c1a3625c7845187c4a738f17990b548fb1a638f1fad0f988f4127d8f0801047685e6417320aa904f487ba4588d22c786b98292c19d617990b548e11a718f16cd11904a31e2f2627470f698fc1c1b0624a5062349d1e124e095b05238d20415860a0314d64b51e10020c01045482aa4190a08810f688f91e1b820c409723c200411da179905cc82aa42d520be906f48b11e400e0b1c9a23c360c3d7124479a6282452708f08ed1b0382c72608f08ed0f358e7ec1ad52f8784b8824543cd6176b0b39823cc2e160d2b16c3cc4e417e1358785fa85db24b0f0aa905b085e643db2213906254fa1e122a0d1504bc834bc46f60a650bb0827642e96097304f98312c2c560b1105cc834e413293f079a40889025e0f087b06bd882d24e0f085b05ad8316c2eb608c70f238d2041585350784768212c2c9616730bb987dac3e3624bd058e4d81e6ff608009303c200411da160b04258b47475f61fb1043885e64163a0c2104a08801e15d60881047987dca6ff7179905cc82aa42fd2088099fdc23b4113e0d9f1f1c828ac3c5639fb8b3982dcc3ed60a4b0b8d82c7445f60b98937dc818c1ad53afb84768346c5a3a22fb8fee85c4a79f708ed0fff8c73269f70ccb0f9c493ee12e209150f39835cc12e60b7306658222c17e2081104f2832e266f72d3d067648dee12e209150b858232c17e209e50408822e262f71fff11e6485ee3c721ed89f3dc2c1c3e0e0c5b06ad8231c1a4e2d84993dc30543da5227b9afa8ac74129d2c7b9f50835b268f70c01068a833b416b20b7906b289aec1a52172904fb87fdc121e2f2b0bec48eee19da179305e18208c110925bb86008231c198e0c5b0b2d8216c3cf63c3d062049aee122a0ced0bc98d8ec3efa0bfd0f0b828dc193e17bf067f897b4198e0ac70b2d8256c3d921e7b0f03820e42fb2096104348313c5bd2167906d0825342d9a16ff06d98c68a6c770c0106768faac12c208e10b7087b844f563fdb0bea87f7c2f6a0a0717f18781a7fb70c0106b88345419da17931a2d8355416aa0b950f12824945486249104638331c158e0c5b0b2d8256c10b60c3b069d85e1c108e0d470f038838c6eb617c30fe1822dc18820b0914858a96a6eb709150676826746cb61691055382d5c3fae16370f9b85e5c156e167906d0836cc2e9a31a29b2dc3004188216b50bda4a96e2f26175316e94896e135617ab06068213268b70d15067685e4c563616c305e185f0c104608970b9b8583c173e0bdf0b3f823fc4922219b0b59831cc2ffe174d12854866e122a2a4318e18331c158e1e4f0b2d8256c2cf217c506d082bec3c0e0827044287c1415262de90428822a42ffe094d1c854ac6e1ae20d150bc98804c76d608c7066382b1c2d8e0c5b0b2d8256c1ab60c3b0bbd82c1c2c4e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xac31f3d878b4198e16750b2d8321c16e970a1868a823342c4a21f6a050c25c41922089106b08dcf29e43097112d082e4aae43097105c982f342f9a096cad90c7bcc562a2122a590c25c4122a0b9306f887c94114a0ca5055285a943ece095705ab829dc103e171f044f8327c1b3e0b9f0fb88314c2ca617c5068a823b4d5827ec1042f831cceb82097905bc820bc169e78210539879cc2ce60973042582d2c199676011e7d827749c01782185fa96f02b04308010476828ac2c561e2b0b39825cc16e608cb0ba58292cb402760104408f3ec3dd24e00ade0c2004fb8208812d0082d842e963b8106485f7063dd217e104488c854167175c18f0f85fd4ad8259c104a68b7a2b3833b1f19d35a706199a66c10b138929c18b61ee315485fb06122a0db32a8082654664a1f6aab60caad4140d66c186668fdfc554229851f835ab06122a0d1504769e604b702085f06398787c2fea5a4137a0829cc3ee6167304798212c14560aeb05cc82654163a09e90417825e477bd6f41848a92504d282179905cc92d043ed6167305159c102968308010476833b4163a3847066e85fa4169e088106818a90c3d527a010463858d478d96941ac208245292830801068a825e416f2082f05a788b1c16e61f4b05659680411021ee90bf082ce2b4830bf53b809910414e61673057987bcc10960b4b0bcc9d8041b5254418fb083242c8830915282085e64b0830a4b05b9878ace0833bdf04ca5410610020d1504d4836a42d5216af044082d3c1aca0dc10681896ec54855b81848a836cc132a0a2b0f15859cc16e61f6b052585c6cca023a0cbac0c7ec410e20c2104a082202f303094d2740834542e9a0d4d05a68217c3c3e0c733d4085fd443ed4e81868a82de4ee020b4f0f368989af5030d15047685894124a0b6f0b578807c64de084b0625859cc12e617cb0fb58786c1b960a1b204082bb4135217630402826c418894081847682c742e460be9348082812ee030801068a825e416f2082f05a788b1c738e0b730425837cc3e96167304489680414e675018bf082202aa03280504765940611da33fb062e87c4ab2032c1f04765a40613621f84a480c2454132a37750fb6584067efe21a706618a2044e2a23e4a700c2b742e717601847685aa42f320b9d0b6c5e80668f616aead00c2aa416c20ad8a500c7ba411017201842d8796c16b60c5b04ad85d6c118e09270f2388902a8030801043887ec412a22448ac00c8fb4c0016801851883112900324f50b5487a62a0030b6106ec580066e5e3ee1062d8589c44820ac704ad82eec67ff2ce113b3829627bff0c010b1a825a4537e17b49cffc3004470a0cec98ffc85bc464a160a9f7fca90c18020ced046382b1c18b6095b042d8211c3c0e0c75043a858d43c6a099d0b5a831027eff3ebf0bc94bdfe3c063d409bbfce1f41101277f9abf8324276ff0d1515218340c1aca0cc714e4820e26aff0b610bb08bc3272ff080104b8826446ec60b969f3fcb33414092e7f95df833b26cff0ced042d82d6c4e0e0c5b0bad8231c2f8e1e4706618364c477e0992983fc33b41b2609931c9f8781c12b60ac715dfc330c158623bf861e8a8b27b7f1f510b824b6fe18022ce1052c859a4537f1f2106204c6fe2f2638bf1f5fc211c148e0c5b04ad8231c2f8e0927115fc330c15860d9304c9830cc7a8138bf8676898fc18b61627119f8209c184e095b06ad82b1c120e24e0919fc364c132638211c9f88a941985393f8676831d4687e0874909fc33b42f260d931c1f8264a4c7f0ced050385f1c18ea087506c98264c687f0b5d0f1e82672707f09a30b518a482607f08ed06548cf1462f61e5905ce8c9b277bf0d150fff858345cbe1eff058b85c5c126e0d37040787a7c133e1edf063f85dfc1bfe378912d285b341936099b0b39823cc2c160a8b16578bd7c124a271d0b374bd7e5e121fff138e859bc1b460d930be38309c18b60d5b12afc211c120e399694afc92bc18b6084717748e65a5cbf3e9f067385b9c3eae0cd7040f8287c16be08df06ef820fc6f1216cd064d8266c2ce608f30b0582a2c633e1e8f06d0825c41a2a33770b12824943ede316f04d74c67e1a2a0b2519bb4fa7e12e20d1505c989bbc3e4a0aa505b387d9c12ae0b57053b85c7c113e0d9f042f85b3443de21f7059282a3c763f0d15047685894124a0b6f0b578807c483e160b0f058342c2ce609730bb985f2c3ed60dcb0b258a23464de0b1d160fc5b7413ba0844920fc200410e21fb10f288c972403f08ed0539879cc3ee6167304b9823cc109609cb0fe582bac511a0b1d05f482e642dba084490f7c345466ee0b2506d082a3a4ddf0d15047682e4c5b5e161d047e85bf42c2e0917061b858dc153e1fbf0b7682fb415fe16cd19bb8b0dc164a09250427831bc1b422f9d1bd78a90c3d9d316f953b821c242df1fff1937832f43dd60beb0b3985dcc6739326f840082e642f320de91a37c7aa41101246f85a585d2c2ce60973053985c2c3c16271c9bd7c7ffc722a17990b6c832f4450a174a9ed7c59cc11952daf8400825c44d5e1e9104c882cdc6f120c9b0b398582c2f6126af978788cbc2d2e0d0f05ff8f2be4b4a2caf840082284791d24af8600826ec140e0c59063a821d43e422c489b97c216c16b60c5b0bad8791c7dc1232f8b668d0bc102e0a17041b85bdc3cfe2c3712d28330c445e35551317c216c108e212112348e65a445f0d1505928bc143f1d342f8400825c44b9e0ba10fd082184154e17670f8b8b0dc6f120c9b054d859cc12e60b4b06658e0da4b9f0d1519678239c2eae16770bcf89694586e3de705928bc142d1d32cf86008c33c434e0cc311f28d4dc3d02098119bb4c33e1a2a08ed05c985894164a09251527824743d8609c306e18593c3cde0bef1782829cc3ce6167304b98272c3f960c05054c82112549f080104768de244b4a0c9b054d8266c2ce6097304798582c13960c1b04c582a2c5d1e0a290494837b467ca17b696c7c30042db60a070548831d410ea0d350690831025d1f080117828323c111e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16cb06e58342c954236cd05f885b9417ca20a506e98254aac1309150f17957c415ca0ceead04c33b41b26099304d18e302a413167b0f3d8316c2cb616270fe38aa8298130801048a87e941952244712d29b3c471aa088105b083242a0135f71046758026488e25a519375ffc63de60bf30b3985dcc1936092b1fa259fc664a20ceca3f8c5e4c2f8e1fc7062d8596c2c4e1e7b1d8287b4a87e30d150bc9830541bc61ed3055185a4aabe30de32f88597c62f260da30b4982b8ca4221ed2a4f8c24542dca5ef0a8f8c7dcc17d208f3057582c72bde3084b0525859cc16e60df30448832443fc257b0ad78c5d8411220d4905f85cbc6100225a5122385e6417321ea925005b3c6674a0914a678c24543f4a24471723593c61ae20d150bc997dc41b2a1615050a87b4c16120aa304818f062bee30d71068a85e4c19aa1f65047282c24739a1ed2adb8c34542f260da33eb8833549ae2176517aa5f5c61ae20d1506ca897d29ae30d71068a85e4c19aa0b650bb28da72b2e30c010f9887934793a0d211e50585c618020d15067685e4cf8e208431e0a981c413060d8304ce87b4c166a17650f96823746f6a08c10bb45f1c61a2a0ced0bc985d0c14061e0304ce87b4c3dc6161505598bd74794a1fad0488581c6776a0ceca038c300419da0c59052c8286418323f88abd8c200412e20a730b858ddfab7630d9304c9824f46b9173b185c987db42eda092d1f505f6c63e5a2f54aed8c340c2e856db1868a82e4c13a608e51e9a596c61a2a24dd1d6e836543fca26f4a4d8d28c4836171b18b9d82fec791161b1855a8310283635eb12d98887dabd6317930b6987d4cf5621e3eab58c33b43cba095d14325eac618020d1506768b0dc1986262f062d8281c2f8e263f063a821d41b26099306238591c1a6a0a3d06d18596c1ab60c4106fd87d1c178e08fb0f9085c84156a1783050982be43fca1e44ad98c35c42f2609a506d28234c18020ced048f968c4492e0cc304238311c18b6165b050385f1c1bf60bc7063a821d413260d35051e83104156a1f210b909b0c2ac630d0304708ed8a8c631ecb05e58ac92b46321a716eb8247a9463085b05ad8316c2eb608c70be38791c47f16c318f228284a98631e6b3c88835aaa86309150f8a832546f1225a5064d8266c2ce608f30b0582a2c4e397fd18f2882202bfa30de304a25bf4618020ced05ea85f541b5e0db506d18241c6e720d92a5e8c345419da179305e18208c3e3a096f2ce88364cbca20d650fe387da42cb60abaace8c33b42f260bc304b788eec4e720d92a0e8c33b42f261efd0f5f827bc16860de305639fe8413257ad184b89854486a274d10b3985c2c3d160bf1051f87f44135a1e110ba45d346100209150b05820ac14561e6b347087ec4132a0a013fa88965c147d7f5184b882fc43e1609730505878c496a209151e9c859943d5a5710a5a8c2e4c12ca1fd30b56835b286a3080104b88245413ca0bf10b85859cc3de6084b3470825042c8249518f4c834e416215151ba8882452c2a309150b7482b948ca15e5186d18364c4e720c84bb28c200410e22a5d0fd851946100209153a28859cc2fe6160b0425828ac10e21e9904ca85fe412820b50ba28c25c42e1616cb0be582fc42fa22b05047c8be74842209f90f4c5014619d6171b2a8087c4adf231e5b1556887b2ef230c01067682f542faa17b4bdc8c5ce42eb21658b5c8c5e6417320da9250054e468b220d1b0f8d8226c2ce617730479829cc2c960b0b3970516461a2a08ed0f8985c4c18460c5d06918318c2f32340b0fdb9af8410e21fb1063b821441ba20c251e0583212d52333d5067d52a4611da0b930fb58326ce0214291868a879547c0230a30bec5324619d655011163552461a2a08551f008d5d43d7158918fb5859cc4c0d48918bb082c442fc209392d0082202fe230bd32a3057c461802094506a282c843e31571184b88be1c17e20d6d0b858222c2ce60b730b05831ac1ae654010b965744612e208711e969d682ea23099512d2828ac3c5679118b3982dcc2e16090b138e5c446122a17b921085844611da0b9305768298c12a62bc7064d85a6c1336167305b9823cc2c160d731f965c8463c464810a908c34543c0666e0a108c245415ca4fe0ae08c34542eca16a304425d04611364411047982c2a8823259711135e0461a2a0c7306be82a4a90230d233808c254c14c60b1cb008c5fbc4d12096ebff0c7b0419d15fe186b885e2413c14fe184ca896943c562c19120f51f8619da09bd063e82672d7c30b9304258592c2ce61773064d87c6c3e2617130f318358c12a60a231a83517861a2a5ce10bc9567863fba0b1cb4f0c5c642e8949e184b885c2c3d16174905f85078648de4aa0bf70c5d2c3e96097305b982c6c2c3625c6b370c5d94428546e18fd282652f5c30c230b4956b863e062142b570c582c109672e185cc9c1842f3162e18fd185c0c16d208dcae70c7ecc17661ed2a670c582c10960d1b3470821c42f321ff90f895a3862fe6160b107a5c38612e20b9311638e71ccac20b7304258312c414a1f4b0b39825cc1ba60dd90b658372c3e12249ca9b0c7dac19d60aeb0b3982dcc11e6160b044587dcc4e39656184b882454172622c7119382dcc12a6088b0f15837945b0d7e6184b88245417261fff06b68252417e216510528822243e121f2304ca82b641666080314765f18612e20871138e8f4b45e797461926482452a8c30971048a82e4c12a6172d069985a2413297061bac082002a0c31fdd05cc58186542a176ca030c29449b417fa184ad8209abf43080104b892e842ce60a730b858220417e21fe105d68a8e297430971057987bcc7d92089106b98304416e6206ca6d0cf9fc10e175a1864485cb2ab4326a10f055968612e61e72a2d0c364c5cfe0992acd0c29cc1ae6167305b9879ac2d361f6d279085db2bd430c9b3750c35ac9d431f6d0bb6825c417261ead04d688342b5433a911b1e5aa862cb61e86a550c32a464d972a184b8829cc1ae6167305b987bcc11160c91162882242a943) (ReplayFast.packedGroup 6 0x91505c982c543e2a1ee50b7282b943c5e4d392e3c82fc414a2427904388f3741216167305b98326c1ad62d8104a9509e6129a0b4d35dc571e6100208ed0b8587c2c1116167304b982dcc2c16084b04e587f2c1ae61ecb296c8b23479f6317b04ee85b743d5208810418836c417f20a44b5dcc35c42f261709052882c248b727eb904238311c18b6165b0b938329cc37145b98bc98231c198e0c5b0b2d8229c3e4e61b99ce68b7143da57eb98476833b4172617933f9c859cc3ed60c9b04a98274c165a1ed305718360c3f5a1743055985ff4114e0c5b0be38324c7f5a0c2304ce820cc19ba179b058e82dcc13520bcb0f025fce619da17930b058212c13960c1b06d882e14130a1e9916368a234140a0ca9066e85c8c119e099d04e98990a9a73080104b8830ec1476163b062d8596c12b608c70be38329c148e403905f882944119a7c39064d85a6c2ce60b730b058272c14560d730f65836c46d9a08311a375f0e61726179304a98274c165a1ed305718360c192617431cb48308c2ffa0b6d10929d18280730ced05c985e4c2e16088b0545859cc16e608f30b058212c13960d730f658266c483e52d916468254c129a3cfb04e9833743da6099d057187a8c192569d98b9e99fc411260847062d85c9ca5b2084b0b398326c6f120bf524f88245499e2600904678219418ca6cd8a96cc23b42f320b991937826a4a3e16cd985c985e4c10960a4b0b3982dcc19362ced06b58254c16da16330f16894543da57f5984b88245417260ae50b748cf14c0120b99043283194109616730b858792c119617cb064d82fc42cb209530be885ce43c661644a2acc24542f8a5959868a889b4b0320ce506ca87e54d63267f1300c82fd4f4b21ffb04ad8209c119a2aa0bd2cc23b4bb320d9d27cc878bc119a5209155085f1c18b6087b06ac8c18c3de60df32ac4859cc16e61e4b046587dac14960b1d3f4c89d5413d20add3dc853e661ae20d150bc9828542c2a0b090f698300c194673998466832b455424399851988cd43f8d5d9986768267419ba5598baccd6c8460c5559984668aa842f8e1fc7062d8596c2ef608a7055d82bec3e4e4a98bf4cc34542f26179905cc8e71c115216e90467833bc2fb20c151b1a52a66100208ed244c878bc60c61ef306f9859cc16e60a730fb58292c163a6b91047687e74fe314899868a87f94c9e20cef0b7c97062fe330d150bc98c18c1be60b73052587a642dd22dc5193d833bad633084706238291c2c8e0c5b0b2d8256c1ab60cbb067d82fec2f8e17270653858ec11f60bf5123e85cf43f7a08cd21f8833bc2df25c1905ac993c43c5e16e905cc8212c1496167305b9882141be617e1040895ec419215c19846793024175e0da30442990663e0a1ed10fb45e0666c0a24a0ac0cdffa42c76095b052399fc4c03308cd187c500661bea2240bff4d05a42e7a1fbd0b5e99fc4108e0c4705238591c18b6165b04ad8356c1976167b05fd85f1c2e4e0adb0f5d82dec1bf60ca7053d823ec49220da10466824541a2a17c53774833542f4a6988b774c34542caa3b5d05fa997c41ae2179305d782be49ed20a430f218b7143da60ae30559823241612170906c48f6742f32084b06258292c2ce6097305b9829cc2e1616f306f9902847d914f69a6b4975a41ae2179316e287b4c15c60d8319bd82acc1a0608c904ac8f29451495d698f1795824e5e14d69848a82c543f4a0865046797e841a060a410f54823a4714635d4b0b4cb0b466c54169848a834542c1a08cd13c88c4846c0a24a124d8948242f8e1fc70413837d418b6165b04ad8336c1a7616bb043d835ec2ef609fb058382e1c114e0abb057d8321c1a8e1f270ffd958a4175e0af904e2892441b424aa9066a9d6a4147260710ba1976c42ffa08cf17ae832a43f4a0de11ffa82242eb53097106b88245417261e2f06ac90124c25208cf183187bccab1216730432831942e160c9b05f88254c2c9216330584836248fe14aa9868a85e942caa08010600835c41a2a0ced0bc983684ba525f710fb2823943c5e0d59202482c243da672f11223896943f5a0ae3166482acc133a08431e0a8367479f62755045487aa411ba1fd90440833047c8d5d29846782564c252584906768911c658a5889182e82ba479f61eb906ce8b202c2531e2f20248cf14658a0cef05748378c7ad9562986d18d7d4122a1ec906d0824541a2a7ec90f8a9f0a42caa7a48be14c345419da1793066a920a4a42252c90f6983564e19248c904ce520a61802097106b882454172617930467907243c5e72a105728379413ca6589067787bcc17e60de30b3985dcc2e160c9b05b582fc412a6170905968274c16120b6d0f6987d2472d226e50ba287c845c4941c9b364833b2fd930d15067694d242caa5cc9296499b26f59239b504ce5eb26130665b1178387b44163222d4a964c5e4ca4221ed306c1976c2b9930ced0bc9878bc1ab250c904679c324133a52110f69923263d065db0b864c580c46c550c9848a9ca84cb121ef304f982fccab12167304b985dcc192a16650532829ac16d67349967689ed2a6930d71068a833b42f260cd52db8935c42f4a0b6506b285d943c5e244712d282c24119e1ed31ce387eb415c61e8304ce965c41b3a16f91e7d8b51c4ea97a4986b8824541a2a17932c2496dc416ca176526b8878bc16121ed3057287eb415c61e832cb8833bab0930baf057c90124bee209590ffa985c28093097106b8824543c5e560905728279419ba1ee306778f5b41a8a0ae90f988b1b4161216730b848b992bb1325a52ac49962480e21e2eaac4dffc41229658984008324411220b613a805a626122a173d06be8fe142d7a67f10be28211c188e0a470b238316c2cb6095b06ad82fec2f8e17270f5d837ec194e163b0493823eccbe20baf2044962243f720c792804878bab11372f11223878bc2f325f7106548233a811309150b8a87c5412e2091505c982ebc15f25609051c97dc4119e0ca9116385e6416e6084b06258592c1116094b0fa5878ac2d36167304b985dcc3cb2))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8c520aa5a356dcaa48d5840096c846346089104b087f841822088112ca82d843eda174f23aac78b447057b55847682e4c3d8609c30f7685fb4aaaa4d5505ff975562fea6d558b66926c29aab33c91c2889f22aaab0d15046282c943c4a0bff0f378e2741625715585618e25416e9615585729b3c282ab2c2d18065f9562c16385104855b956100208ed2e2a828a43c5217773d2ad3e54136e17f539009c956548608c705638316c12b636a4ae2ad6c8410020891064887f84182208812bd8896545f7a16410b3985db43e16160b0b56825cc141631d0a7cac25c4b64231a3044885d846e7a097105c985c2c151653150b39823cc16920b4b0f358266c3eda0dad04a98f4e42fa616d8accac2244ec4a0c90a4cadb3c4cb1171958fb58ddb419d561958f679ba541a5d7e959c0c82452bd2b40a1117a5ba56122a72a132c487bcc13e6167304b988dec2e963818a54ac212c70a20a4aa94ac29644ece0c58a14ac24541b8a16c530085b256483e160b0b39952562e160c9b19ca512562f2608cd13e05625611160d6b0b4d93a82e12b0d73108096682c12b179304238291c18b6095b04638249c43020ac2b38ac582c1216167305b98326c1ad63789165e54c562e160a8b0b39823cc3cd6099b1bc485db2ea2b1f6d1cee930c2ca2b091506e285b14155d591584dd8e92417754915995682452e22b0c9b04cd859cc11e60a8b1e6e578562f260b870b138fd543da556158fe38ece42d0946158b3982dcc2e160c9b3c62528562f8217b0b90aca15413755215868d85c6c1136167305b9823cc2e160d6b05859cf9465a26be4bc0ac245414f208ceb40ac200412e2084b05258592c2ce60b730bb985c2c1ad60d0b2b909cf94d7ca08710f488cb42d7cb091531f285db2e7cb09150fb698f96ae420db3065b88eb2bbcb08ed0b8982c4c497a179d0451597962d9a17f518df5e796122a1eb304d987c54192a16952ac489dfa83cb287d135e82202bdcb7ce5048a5bb96122a1777052f8279c3c3e173f049f858fc2dae1ec9395282534119a60e5051f5f3963e2a0c950b4a87a546f1225a5064d8266c2ce608f30b0592396151670e58fd89491410e160e5b9b28216c18b609bb046390064ceca5765902a8b2bacecb2f5139329d694954a08cf1d00878bae6cb646505fa9f592c6cb1fa5388850d9615ca25a4beb2d6594595e0a7306b9859cc16e61e6b044585a6c9e095965848a834545ea2498524d2833bc98ca08cf053c8fdb4e4ca65890448878bc1bc23581040c87f9444ba08c6b932c7bcc17e616730bb985c2c19360b6b27505319651020ac704ad89a92c8cb0801048a837d4b642205516578bd44954a49850f17901c413760dbb05dd8316c2cb6095b06bd87c9c158e75a50467986941bc208910b8882a543f620871061895892eb4b0915053c820045ea20c9104488fdb4ec4949a5848a85b1414621fb0b0d2c34542f2666a52392833b42e860db90b0189f52cd4b0d150bc9836542c2a6071171a52a9650c60914b952c9e449362232106fa8309c1ab617bb2a5292c94147d54a5848a83534f64a5b2116728296418b233ff20388233c73fe0baf0f17833bc3f4a0dc5183199c9615ca3caea392d3894c0e17b25848a829e459ca08cea592c91f449420c2706ad85eec59ca6d24ae92c5b4414916d25852c8316467fe40711cff8fb94122a1777052f8233c3c5e0baf067782b94198a1fa51e57976229c4b08e517aa5d89616c222f4ab12c59041101662584b8835c4122a0d150bc983264b18a17550bca8255412f20b790f178233ce54265890f79837cc17e6167305b985dcc2e1608cb05558786c19361f9b264882dac6f1208bf37628274c2cca1ed32ac48279415ca0bf1067785c24165a16e305b687db4155a094d04c985f1c18b60c3b069d82e1c114e0b09055987a0c2d5a5971051f5bb1612e2091505c98254c1bca5589053282fc459da081110c292782a58b40a1044058b161bd21ee90bf25f3162c721e58ae62c23b4aa023a0d202885c4c173244c5862e96782f18b0d6b19ca56316122a0b933622822fc46da0db31cee909142ce60c0b0b8587dac193655010b06995143c16090b0585825cc16e608f30535878ac1ad6089b0fb685c4cfe221f12b2a2c20043f6208712922905141102094133229af84741941458400825c417a20c2105f882e6419123a14b322c200412e20a0104a0878c4741a094930305491610024b8504b850916d5c23cdd187195402d88b080104b8824541a2a16132242833bc2c4a64850f4683534f50a53850f8a832546f1225a5064d8266c2ce608f30b0582a2c3f62087125c2c965c4f8e0bf0a9c2c200412e239dd24c287ec410e2540112cb830c411020c5104a082fc4f5a27e84a4c2c582c1216167305b985c2cbd417e858b8587c2c2ce60973042587e2c3d3227550ff45ea16100254311cee972142ce6160b0fd8821c418627fd0ae42c5c2c1936271d048582dccdd416485acac828fa890b7705051f8353414621fb10b058242c2ce60b730b858326c1ad64f059bc493a82ee0b080104b8824541a2a0b930bc991564172a0c55049282ebcb2f27af9064a8219418ca1fa504679a0142ce60a730b858326c3f362ced05f88254c2fa216330f698240ce40a0d6b05b98242c14960db10f2885fe4614a0880b902c2db42eda1e2d04a682a8c14661f270b2d8331c3f8e174306498220c18c61732b402c200411da160b04258272c3cd652d935fc836c4106217d11b32822043d521e9910a68c5ead7f3080105c985e4c3ca217f906fc87a64119a0de90440879cc1ae639dd1b32825cc16e609b10fe585a6c188a09530631858cc2f5a1ed305b682a8c12061e2d21cc8324af5f30801048a98024488e25a5307c859cc2c1609cb05159b5e4132a1e511bc48220415360de904b987a6458da1fcb05fc96402c1f30801048a85f2c1936378928a8826542c561e2b04b982dcc1b96090b36bc879441362088106f487a6417f21f84b6bcc20041b620831044087aa43d320d850402565e612e2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6aed86d0824542cf2480ca976c33b42f7a1e7d04ce5f3b611625e6cae76c2e4c3eda26110bb65d3b610fa094306218590c3d7a337aac76cf8042c4e0927062d8256c13760a4719ff5fdb619da45e106d18589c124e0c5b04ad833ec2f8e1f7b052385a14110a16f906f187a4c2cba0dbd04ce5b5b6122a0a8f0b3c92c82aadb160b068582c2c681616730bb9823cc3ed6164b044d9540498597e6d8ba692032bcdb081334f05b9b610021f6b067582bac2ce60b73047987bcc11161f733936d7a541121526d848a8212c18960a4b24f8859cc12e60b731223829ac1ad6086506329cd22d0db0971048a87e94458e0ca905b985e646baa0df3044596bc4488d57ad868a85894124a0cef3d7c82ebad75b742d3a08972b43ed61f130b398212ce5595dadb87082fc2db5b0d4d3872536b6aa025cacbad6c25c41a36089b0b39823cc14e6170b058596ab43f6151ad8fd28d17419525151058e87a642dca1e852e3c85e7480c20bf0bd56c2fd4fb995aad8be89d94417e14aad85fa985a2e55b08ed0bcc82e6418ba58913ae6572b611da0b931c4e94d842e261f1306918788c163a1fdd05318d87412a550ad848a83454c65a08c50592828943c4a08bf067782ebc1b660bf52d908e774cc5a6c94b996c7e8c3cd208dcb196c25c417ea2f512d909f0b473ba68753c0a998b4a92a176d0fb6859cc15e6160b0681821c419123ec90f2882ebc10d2290914918ad0acc5b080104b5835ac42522f2d04b982dcca62a1ff3048590792f85b0915054a9b0b67eda5c54a616dd7341731742d847682e4ce8221f130b898258c2cc60b1d05118254c1936169b04cd859cc16e608f30b05835cc91c967cd847687e74ec027cc50f4c5af36119a0a3ea5e6c37d4a79973cd8bfa8597aa79b43cd0bfa85dda879b3f6d343a5f7367eda7e553eda5b7363ed62f9506755d73611da1f13226285c4a8b9b091916705e736100208ed056a85b541baa0d1d0b738335c16ee0a1f06af82d7c11be0cdf06ef82f7c3c0209ed0ff683454c19a083f06398a30414be097d22665b336122a1ef305158c5ec9faa0b10a266c5b341a2a728d05178b0dc12f2274732ba58336122a0db33b26825c417261fff05fa8c68c585a7e5525da97f5410e21fb105b987c245ca2080b06f582d442e160c8b054594c542ce617730479836b415e60b4b0f358352c133609530fb6890c43c460abd0f895d936cf1a464d06088ef1a8c9b097105f885c2c2ce61e6b2a265c93617261f130b898588c57a97c4d8fe88965c135a160b180887e32a89b0bf519165913611da0b930539835cc3ee6167305b9823cc1a36169b0575954043e26171304918588ce021678d8b28834b410e255a104865ae363d320b390fac85d64ab120b10a1c6c7d349d197d8d8400825c4122a0d01058085e843f4216170f8b85a5c174e0db306d082c443de60df30b3982dcc3ed64cd4a746d4a34a91a1f57040f8237c1bbe1e8f051783684e51b0bf53acc54a36100208ed0b14829dc2d6e0da11dba82fd4d029548db046832dc15fe0bff042f8253c1b420bf52846c9cf4d0e9608d848a836cc9e1a0a8f06d092c829e1b670d05cb83684a019670d8600835c42f260a3528068b7a4140e1607062d8596c10b60c3b0b5d85dec13f60b0705c38211c168e162704538236c15760afb064387a1c3d8e167510ec879d41aea08ad0f968278411821f41058487b4c2c9231c70b1985be42e0a29d506d0824543e1e084f0b878323c595e3d3921b25a03617ea480d9fb69f954e769500d85fa8e5fc801b3f6d3f2a94b52bfeb0d1504a6887547daa2ed511fa9f7d487ea2f3505dc87d542ef25df51f7a58fd6dbea1792a1fac5d3418bd7df58ba682dfabbeb35f526fa5b7d61b063dd6a6fad17d42e9a0c5f05bf8b55a8beb080104b88345411da097905bc892445dea174d0657832dc15fe0bff042f8368417ea0a112fda9ca8441d208910f79827cc1be60bf30b39825cc16e617730f9585a2c17160a4b06f588b1c12560b6b1cbc829b41b5a0bad1e9c82fc42ec21e8906288294482ea08810f6e8e0b43dd24800a5bacb7a41a2a56c104aa9c1d286eb16e52e3c82fc414a217611c665d5d6b2ea2d56aabadb1d4180165759f838330c1b066094acbac345412aa607516f45c5d6425a5a0906d19585282eb08010440823b42fc21ee9044887bcc1be6167305b9822ac3ed60a4b053a87a6417321f9d058e82b7470816c75843a831d4156a3148aa3adc654952a5fd525da82dccc769687597a89f95482a9707585038a1545dd1607585038a15457b17fb5a7da83452bf6b0bff3cf287f3a9f6b097905bc823b4172608fd067e85bf4c3296bb58f668b7a2976b088b10285ced6122a082520aa58ed6122a1fc52e625f6d69b6a179f246a8247a9b6b56b50bfa85cfcb64231a30448820043fc20c11044089654814216410bb687c2c2d5a097305058aa0aad6b74b50b6187cfcb64231a323ea8224412c217cf0ff0830444b2a47550fb65b2d62c0e6aa10f865d2d618020ced279a834a42e521e0f0fbb96c84634647d504b0836dcfe6b0d030fec8daf454854f358600833b4866a0bd50faf85f7cb64231a323ea825843e9e0d031be550cd6c86a5a350b9f924d4b64231a3044891f5412c21fe106089df54119d49358600835c418c21e612d90822448faa1fe106088219c4b2a0d030fb6878b4e2a95a358600835c4122a7bd5063085984192e5b2120aa837148faa1e671dbf8219ac86b0d710bc9820b42c5a1e7f2d908c68c8faa09610b678340ce2a95fd5868d8e1442e354fd5866c82652efab25950681952843ed947d5acca82002f7ab09153f6a9b7542c6e415506e285b14118a0c6f2c0087bbadbab0915326a87cdc82aa5b2104628209411220ab70ff083044d382259513de8375afdab09152e6a98b5482aa08c50be2889ecd3820b8f2d9085ab41122312d0bb654b5644f64154b16ac2454a9aa084ebe6ac208411015cd5848a953542c9d4cd5852585c6cb98954d58be290552c9ab0c99226aded54d1aa) (ReplayFast.packedGroup 6 0xa730b85837ccb0454223848a834543ffe1fa5065490ef41bde20a50b128378cf5c15823840082fd46c9a52c4b811c34543ffe52d905cc837bc15d2162521f897f42ef870bf521e655f0e5a4a1792b3e1c3454ad061f550bca8255412f20b792f61837d41a8617f5069f8597c117e1e3f0f9f8247c1bce1f770f6b878bc119e662525e68cf14129a2625067757b0e18020ced21c19010c99866f4305ea85f54187e1f4f0b179c4f4678a094d06a6823bc1b6a769d04af5330e12e209150b9e825f4195e1fcf1ce39fd643f4a0ca911638911c16e609e50445976b2de870ced0bc998d0cbc8609fd0b7f8273c165e33c52741825341a9a41d0b1a1c33b42f260bc30be18208c193a17ff0be7822bc152633c5274185f1c2fde0d4d062d836fc2d7609fb2af85790eec865ff5274187f3aec87464327419990ee51a0d4ea321c25341a9a7443061785d3c163e33c50bb78378c132617c7062d8211c78f17443a5ba82afc125e16cf16f48cf14120e16ef06ad8378cc0870c2704c95010e18020ced059487ca4161e0db705db825f4678a4e83063b825341a9a258504a28a9b413254383869f8597c3eee08bf0f1f87cfc123e0de70f6b878bc119e33c5067793a0c129a5e830b9e82fd4d0d95e8393129ba0e17ea6624a741cbe7448de467cab41c3454ee0608e70bab825dc2c3e169f0fcf8317c18e6091f04be85fd4122a0d150b66926c4146a16250bb793c0cbe060b1f10ba8a90c2e9e1fa5065490ef2be070d4d05fa9ea129e070a031c2a5dc0e1a2a0ced0bc99340c3dfa09fd0b7f831cc1a7e097d0ba182b1c12b61e070b668b7a29a070d15067685e4cfc060bc30be185ffc18e61f3f04be9440e2d9a0c932081c9fa4184d7e0386b8834542f265efd0416828b42c5a0a17041b827dc3ebe0b7f0639878fc12fa17f532018be7448de467d0b6785b3451c56403860083454129a0d4d055f926c41aaa73fd051a8b7a42c0e1e070b2d8256c11b60c870f4382b1c12ea088d152187d04bfc173fd86768b0dc15860cc338fe97274140e1607062d8596c170e1e872b5882674147a1ee31f3c5c7f6108e1e47062d85d6c16b62d8eaf7ec3454f5fa0c730587830fccdfb08bf3a7692172f5fb0ced3cbe85cf48efa097d043e87af4161e0c3f0f4b82674108e0a47062d8256c110e1707049385fd4146a179305fa859d46c9a686d3f2e87f3c195e0d0319bd9f6c43ce9477d868a8597c1bce1f77045f87b5ccfe20a4704ad8249c955a0d4d051f9656418aa162534ec833baf2fb0c0106769e174f57a0d29059485ca43e521f773e3e8be7448de467d06db8e9ccfe69467d848a823b43f4a0ca9182e94544877a1799216e8f3eaf8fb094d06a6833dc1a2a17f5283e836dc54860cc718908596c18aa1e7b1552541f6122a0d150bc987e94195243bd063b896142c4a312104c982b0c2f8e1e03062d827ec2c4e469d0f6950ef612e209153d7c971e42dca0bf105289daf43d32084b06258292c2c96167304b982dcc2ee616cb06e5878ac1a1636ccbb5ec7a14170a08051666836c2f57b0c0106b89fcf42f020c612e5e825341bce7cbd8bfa92dd2b97b536117ce8379cc97a0df521e6592f617ea7a853a8a85f9c3c5a70a11ec18359c10ce6b3d296c5fcf61802553d042087b5cf67a094d15f491cf62fea7574bd9ec5fd417ea533cb59ec25c4122a51ad047654cf61a2a7a851cee8375c986269c10b129b2543cad553d8600833b4e7ba0bd50bea820d42d02413cb89ec24543f4a0ca9221e504f6122a165f0bfa9ef743e9e1fa50654910f4129a0d4d06da8257c140e16070f038316c2cb6095b0f6d87a1c158e32e5066182a8cbc29443d847694d845f3a246f1a2e94544687a17990bce99f343c96094b0b3982dcc2c160d73120f918c2f7bb2a4305638256c3c0e7790b9eed3374a5ba7aad04b8824541a2a094d06a68233c147e1fa506549db741bea6c450b138d93418b67e5d0be39e0642c4a57ad21ba833baedbb0ced3850833bc678a1e2f05fa9b114494e171d14d654b762fea44dd3d5650b762f3a463133e682dcc12954cddb06e9e374a9bb0bf521e691376129a4b74bc6ec2fd4d88a1627062d8231c1a060ac2b06ec345411da0ced06fa92f34129a0b4d06a685fd4147e6c450b138249c18b6095b04a38231c2f8e0a4712508589419de0d031b269f974a4da17433736878bc1306099d06ce82cd43d46605cbf2ec200412e20a111074822443de609f306f982fcc2ce6097305b985dcc14e616cb06e58242c12560b6b04408e5e43d520bad1b6682fc2f0bb0b0f061f822fc90bb17f52ffa82fd4e7d9605d846e82c7411522754afcec5d3497d96f9d8400825c4122a0b93058a82194cc3a0b6d0f35835ac2ce60b73053985c2c2f1608cb05558786c19361f9b04858292c17e209531de6822043ca21ea906d889d543d3217d10f24886143fd1769d86f18241c6e720992a34ec24542f26312106618360c19660bb704a2831dc15ca7af8ae4ec203446f16c9d8400825c41536169b04cd825cc16e608f304c5835cc15160bf10be8836c4610a1e510b08822029e3b091505c982eb41b5a661d1b328254c14a20865064d859cc2c16084b04e59b5e2ba3b0d1506d1824941b25751d96728e804e42a2c24a28ed269416c62f6334005a47616e60d7316575c4762eda1e6b0b398896a823b49851cee8b0b4cc5a751512cb8b6a42ed9661d84b882e4c175a2d48ad0ecb2bc14e60d730b3982dcc3cd6088b3e0ec5a6cb83b0bf519ca5b076586e0cc305618580c120663f4a20ec368487d9781d847682e4c2cc60963380ec254c14460b1cb00edaeb4aa020ceb057582dcc11e6088b0fb99b6b2cfdb091511fa96bb2f7db45ed0f4756fb611da721105c952fb6a6c24dacb9f6c24542cf27d8d200650fb610020971048a87a44166e0cb70438859e4aad945ed848a8339c3eae2ed524f6c36842cf279cca8f6c24541b4216790f4c5fbb617b25d24af76c585c186e084f057f85d34d5d966ed85b382a3c1b426d6cad76c59e4fb19))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17c528b9878fc10de097d0b668368cba3a1fc70b2d87a1c146a1f0cbf45c30041ae209150fff9a22c3f020d910bc887e441a6e0a810be2945cc3dae0a5704be85b341b465e512e8e87f1c2cb60abb0f4387da4126a0c8cb445c24543ffe547337399402c13fe0c0f04ef87dfc2f8a0d4d059f826fca216173d053e92b4c458e084705238591c16e60c5b04ad8356c2d360cbb067d85f1c124e08fb1bc49842c2cde0da325b95442e17ea410ab085c7be4cea5410b8476828d4dcda660b390582c741b3a7b12b305c224419220c110ff082d842ec22b00b905c7bcc1be6167305b9829cc11560aab052588b1c14ea0801047689d543dba0add055488bd415e9500b848a833b42f2663f3367987bf413fa17c528b9834fc14de097d2e8e8209c12b60ac70bfa82d0ac7e70c0106b88245419da1793054e85a74178617c30fe182a5c2d2617c506a6945cc2f8e1fc70f9f836fc12de0c5b0b2d825f410b60c3b05c387a1cf9e61ed10b688310416120ab50b9885932f9e70c8d069a92f42d9e70ced39b9825f42d7a1fbd0fbb8d7d42cbe0d4d28b982674147e0baf04238291c2c8e0da3062d8256c1ab60cbb067d85f1c124e08fb25b9d99cc2d257373848a935cc2f8a51730fbb87edc82065d1ca6b9da5cc122a165f06f385f14a2e666d305d75a5ce6bea7cbd3759945ce122a1ef90fd299f0cbce70ca921695b9ce122a17c53be1950c4b0e56673868a85e4c1bc60ae30b7c87b4c2eca64192e08589ce1096164b0b3985dcc14e6170b06859b6b2a8e7094d2239591cebdca7872a239c2fd48b6578738b669af32b0e709150fff826cc3e2a0c95248a8de244b4a2447064d82a6c3d36167304b985dcc2fe6160b06c582d2c2fd66ae106658352c10e21fb1241987964b40276010ffe8c8328b6779e51fb69f954a9aa0914a4d9c7ffc167d71b3848a85a54ed6561b3868a87ffc181e0c7305875bace2fea6fd0a759c5fd4e40176b3848a87c54192a6532a359c245413661f15064a8ef7a956762b3058a82794d96562b3848a9f8cc14ca50b2ae59c2fd4f3c96cb38400825c4e166084b0625859cc12e6170b0ba59224417e170b3bd198e71aa1675f330b398212cd66639c6af99c200412e2170b046582fc410220b1105b0823647c096b338400823b416966dd304f487ba42d323cfb044082e7416c2217b0588594ce6f12244712d28326c153623270b39825cc16960ccb24195f8ce122a0995122389694145639c70b398232cefa57a338400825c411da5833044085f843dd20b110f4c85d842d521f5905f88f3ec3e160add04b98d3eab0670aa905b09254290670801047698f4c13d21ee90b4c8f3ec11020b9d28005df4e1002091504ca98f4cab1258210f74878e411020b61058858f4e10026b8d0f4c85f8448316dd3b2e987a642fc216a936665974e1002091504768212c145639c70f4c826542d520aa905328f3ec11020add127d5db4e108e1627109f59b4edd061627062d85f1cba396ad386fa9e79295a70ced06de829f4133962d384be87dda85a709150f8a8de24488e0c9b0b4d87a6c60ba17990b3982dcc2ee63cfb05a58272c3d960d4b14468c0fc19f16f538bcc82e6411221ea93e6a59d4e1a2a08ed05c987ffcdca616c304e18783c2f3e17df0f3f833fc3dfe715334a982ffc18e6173f0b669f2f2b2a731ff24d25a54e2e9a389d125e5c54e2e7a173f04be82ffc2e9a389d0b895b94e19da1fff2fce99f0c13fe1717069b8303c133e09df063f87dfc1bfe0b3f3be182534169a0d4d04df9be8c1bea5e130b9e836f414fa09b504ce8211c188e0a470b238791c18b6165b04ad8356c2eb61f5b0be385c9c1bf6163b0493823ec16b645e1057c9c08c10960c4b05258592c8446167304b982dcc2ee60dcf0b658326c1b960d6b06859aa4c2f2646930f6982a8c3e066db0a349c58ccb22649f13d7c5aa4e18020d71048a83454172617930fff837bc19f2162506f190fc42d260d45061182a8c1ba208b10f9887b4c1b620c410584858cc10a20ce104a98270418ca08a906025ec4e19da6d133691917842c4e0927062d8256c140e0a471d1a5b44e19da17c706138316c1ab6084704838e8d2b227091505c982c5410ca0c6504a98326c68926c9caf09c345419da1fff37368d934fcba0a350b9792f8ca7c6085505aa917842c4e1e2704938316c2cb6095b04a3837ec3ef60a47057c9ff8cfec60def06f1825143d260b1919fc5ff8e11da0ced0fff822a413520ca9058e8373c19ba099d0f519258a97c717c7163a97d8aa7c7080106b88345411da17930fff9b48c1aaa0b950b12837bca4da52d93fb1826a419521ea9058e822043dba0add05398aed42ce60aad053693c743de6160b0bf58366c974209d304488200c2e120a513a30837841b620c2306e88324c15c61ed30f1382c9c2cb6175b059d878ec5c997f63a23190ef2bec708ed067687ffc2f8e1fc7062d8596c1876177b04fd8211c3d0e0d47057c9a98c133a0d9d0f5182c74e2c60def293689d5460ba08a906e79258e2e0608dcb8b1c30041ae20d150b128378c3fca245d06a2834643e620c41058482b44115a168cb531c345411da1fff066e87b8c163a09a9223190ef41bde16250ff282c6448b94463848a82c5410ca0c652fd09be743ca2172d1466831ac47aa40a0b7d1dd48ce74645e10b138249c18b6095b05038796c148e3996b9d1db68c2f8e0c27062d8356c10b6255eb6d1c34543ffe6d230b12837bcc346085b05ad8316c2eb60a070f2388de2c3471fff05fa9b9b46c9a526d3f2e828d4a5b2172f25518211c18b60a07063a52a8e85461627062d8281c732d42a3867685e4cde46099d066e832d43dc63cfb06da8324c13520a07055187a6418b61ed3057482d1c170624c0b791c200411da179306ce87a8c163a0c9313aa82b743dba0ae30f5487b4c110209d3278e8aed2da4724a118ba91252ea470ced0b9e836f414fa099d04238311c148e1647062d8596c12b60d5b0be3837ec124e08fb22f082be4e046084b0525859cc16e6) (ReplayFast.packedGroup 6 0x5b7b848f87cfc3c7e757b06f38363c1afa0d4d051f939ec6c0a6ee4babdc32641bce09150b9f8297c2eee093f0f0f858fc13ce0d4d0be2828fc9cf60da13242539ee2c4e0927062d8256c2f8e0a4733f89b48ad4f70d150bbc85b5c2e7e163f052f85ddc127e1e1f04f3972ec1b1d547bb25585d3ac8f769bb37dd85b5c2e7e163f05fa8297c13ce407ab03dc5a6cb675407b8f0f85ddc127e5764b7ddc3454e7760ce70fab8357c11be0ddf05ef87a3c2ef26b3ab9ddc34543e7e1777049f8787c2c7e09e70b6b85cfc1b1e17792856516ee122a0a793cf29f732d377093f0f0f85ddc17ea0a5f0b1f8279c2dae173f06d0824542cf209150be296c8419220891060887f84af6216730b0589cf460195cbb868a82ee416f208cf06d0992aac9772a85048a512ee122a09c52370562ee13760bbb062d8256c108e2fc8b05ddc9b4100140bba2e682672fe770915294a8b38414b21eaf1cff837143f4a43650bb756cee6f125894b59dc297c2eee1e1f285654cee122a0a79043c85d3c74020c2eb69dc26ec177617bb062d8256c1ab6084705638309c8b41493b85dd8209c59c20a59209dd6ec419d97e3b8fff9e96c1bea663b351d85fd43efd663b8fff8fe14129e0b7d06ff5a8ee3ffe6c3b0bfa827fc181e0c7f3a1d5f0ee2cd20c1906205b0ee3ffe17f504ef5d0ee122a0d150fff9d76c16aa1f550bfa85c5c1a6e099f06ff8293c8bc2162704938316c12b609bb0f2d8291c80e25295052c831642e5e166f1cff87e941bde0ae5066289694932975db8fff9996cf3b617f504cf5e76e1a2a1fff3c6d825542d9a44db068a87ffc2ef21e790b979ca84cb121ef30b39822ac15561f6b39469c1d41a9a09bf316dc23b414ea0a353d8987ed414220d9d0b9a8c3a415e944db8bfa8293af1b70d150fff85fd42e2e0d37052782c942d9a775b2d909982adeb77e5b28ad94a52eeb709150fff89e441a9a09bf369185f1c184e0c5b06ad8211c2f764071294a8296418b2172f0b378e7fc3f4a0dc506f782b944b4a6cf123ea5456e137617bb062d9ea6afcb7085b0f2d8316c12b617c70493884faccb71fff0bfa837faf4b70d150fff94e6c161e0c3f05bf87a5c129e0dff062f85bfc156e17ff05be85de4e0b608c505aa97fd490b7505b3be15c16e9f36405aa82dc24542d2a46b2a02dd7fd417ea79e51fb69a3529f373e010b138249c18b6095b04dd8796c148e40712865832baa7370d150fff8fe14b63609ff0b8b834dc181e099f04ef831fc3efe0a4f05929fc6c2d661f5522f08589c124e0c5b04ad826ec3cb60a47125782534d5357a9b9b9c9db4ab537707510245aa6e122a1fff052c83164a52a40711cff859bc1bde651531b285cbaa9370c0104dd8281c4c7e0a59062c831d410ea1e470f6087c8478a17f1b8fff85b3417ea660b2d9083534137e60751784955d2b6370c01068a833b42f260c73310d834a41652172904bb827dc3fee090f0f5b85de4164a1f9904dd82eec2f760c5b04ad8356c1af6162705638309c15860cc30f0187b4c3e660cb31a238264c176e094d39465886e18020d150676913ac3dce0ad70b0f87d7c2dbe1fdf0b4083604113a098f0bbc82c94b7d5601b8bc9836d4140e1e0704838316c12b60d5b0b1382b1c184e22beadf5dde44140e16070f038241c1a0e0c5b0b2d8256c1ab6175b04ed830ec2d7609fb0b1382aec3ff60ac70fed8309c3f760cc316708296419d27aeb04e68f0843ce20b0515d65ebae2f2654eb0f6987ccc196627c504c982a4c199a09050682835147c2a0cb0aa75c5a8c2d9a0d92a275c345419da17932ab587bf413fa0dfd068b878dc189e0b430bbc82c94118e0cc705638316c2cb6095b042d8321c17761e0716709d5ac14b17d6b8600821d418ea2dbf3ff05d5ae146a38c8aab5c345419da17932a3582f0c2f860a97045b87c743c9e177905929e0442f8e1fc706138316c2cb60d5b042d82aec2f760907052c90a54b8d6094d32399df0ab8d70875063a8b6fc3c6a0ce8aa35c35c4122a0d150b58966ac118a16953ad595eacd7561e090bd385de4d38217e706a69eab2af570d71068a828242f2e177919d35aeae1a2a5dab0bbc825e42d1e1f0f226e9ca32bb574dab04a6926c29b570bf536165d6ae1a2a0a17041b87e3c2ef26d54acd5c3454fd560a17041b87e3c2ef20b2536aa5faae1ae20d152355828242f2e177905928ce9a8d575cb3255595372b5570d1505928c6fa95570d15047385a3c2ef20b2506889c6c418b6085b3be182534b66164ab86b8824541a2a1fff064c85ac4f2560d09047385d5c12ee161f0b4f8267c3f3e0c5f063985f14a2e6091f0f57825f4124a17f53e95961ccef857d2b868a82534ba3a49b10be3825e418b608471a5c5e4ae18020915068a833b43ffe59cb0b598795416aa1f5530d99b72c13fe1717069b8277c18fe1f7f06ff85f14c21645e1059f859bc2c4e0927062d8256c140e17c70f2d8291c95a67bcb06fa85b341b461e9321e683534137e7f6d0f7187b44133a0c41049a82ad43f697bcbbbe1830043ffe094d06a6826fc146a7f6d06da87b44c3616dcb868a831cc187e0b7f0b7f85ffc6bea66fcace5c24543ffe7a4b0587830fc16fe1e9706ff85bfc2ffe35f528b9822fc1ade64cb04d987c54192a37890b4d82dcc458e173d26659ab4cbfea3bdea665c345412f271b306575932e1a2a674b04bc832bc2fea60cb0b9e9432ebfea728cb065c2454458e39c705b98212c1be61673053992acace97485d0b9e8d204458e0847052382dcc18b6095b06f9878ac2d3608c70b93829ec124e0959048a82e4c2f2617f5290887b4c2c6609530b328265419ca0bf523ea82244e5420de11463832baf4970d1539c582314124a16252dc59612c2d9a704b0fff9012c2cde0a6f0fdb836bc12de097d239e5612e3ffe0b3f28b982ebae0971fff20259be2c2cdd404b848a87e94bce66752b7c5d45cc2f5e0aaf06a697b94934a0bf524c256e2e3ffe0c7f28b9821bae7170d71048a85e4c3ffe7e8b0416828b418fe)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7af8a36bc24542cf270d7040082454a9ae47970f8a832543cda558912d28911cdea574d786e282452a9af091523cb8fe14770a5f56ac6bc872418b168d7bd8b8245291af5d9706765c35e3ffe2f451f489565a81af725705fa9bd5abeaf167933a95bd5e936667573dab9f55c7f09675785dc9f55cf72d7b57868a87ffc5ea27d57052782c945e124d5720ab5f55e122a17c50b3c942329aaf1fff04238291c18b6095b0be38249cda4657c304df837bc930a49a4a0abc24543ffe6f5b26cb859bc18b60dc50b1394234718e087906139885c2e5d7257a22b95d941a2a1fff06fa83684149e0b25059f85df45e12295ea22bc345412aa2caf0539835cc2ce60b730f358222c2d360da10fff82cfccc765a9b06fa8ce528f2f0da11fc25ee5e1a2a1fff0527835e41b9e7e3b24d958e5e122a0d5106e2821c2bb2f0bbd0b3e826729b2f09bb0be39c85aab2f4ad3059f5965e18020d150676831ccb62e0ad505ea85f5415ce08d706bb8307c2c3e175f0faf82b7c2dbe17df0fef90a5c17720b790bbc87d3cd7ce098ea14bdcf34992d7c97848a85a543d2a55faa64bc3454b12e098f06be82c94ae2d7897853c91f52b12f47170b2f85b341b6a1e0704ad82b1c158609150b3c9af9c1a061f4eab8bc597c2d9a601aa38bc25f42cbd7b17863c92d1ab62f61170fbe8785c146e0bf7064f8337c2f7e0cff3a8b825f41a7d7517b28b85b341a7d6517868a9445c17720b790bbc8273cd7ce0c4ea88bc8ad41a7d6117a8fd825f4afce0dcd040b8285c2fae08370b7b85c7c16be1fbf0f3f825fcf82d7217852c904ec18b1621786ad85eec80e17c178b589605cbaaa0d1505dc82de42ef216cf35f387e3ab02f0915068a82314164a1625049287e3c2dde086f0b3c83684bbf6610aabf3c33b42f2673e705e185f0ca2056be786d092d1a97cf0a9533165cf9e1002097122c39f59c2e0216910f488264419e20af10b7885a9c1aae0c37059b8580416e209d706a685fd4e9ce0bf535738582c1216167305b98326c1ad6378913de5ab9e122a0d150bd885f142d8a0dc505cb8595c18ae17792c005d39e122a0d15046282c942c4a092505cb8595c18ae17b10b058782c1216167304b982dcc3c960c9b0b7985d2c1b960df30f158de24e1f60da10b3c82fd4a8817d678400825c41a2a7c670bd087e843de209f10bb38585c3e2e0be706a69d99cbf0e0ba6a0b3c245414f208790fd39711c18cd766786d0824542cf20b110f7982fcc2ce61773064d82dac6f120bf513de5f19ecb4e0af70f8f8357c197e0d4d24338b2bc17ea0a73122095c8290cf0bf50400824541a2a57210f35835ac16d6167305b985dcc14e6090b05f99269415de16252ad385e3c2f8a1fb10438830c4110216411fba83242ab4f6f87068a5969ed34e1f25068a97e1ccdd969a78400823b4ca4e0a290b14878a41b4e0d970b3b837dc141e0ded047b92a9c1b420d152fc385ada954f0d152c5385adc164a1779048a835342fea7201392a826dc14f20bf5282d9e952b14f09150be28353412e2091528f6859e410960c4b05258592c2ce6097305b985dcc2e160c9b0ba587fac14360b9b0f15835ac1a1637890fd88965c10e23d3d3f305949ee70e16b13893825341a9a0b1f3e5e5c49e10020d1504769309c3daa09d506ea85b9c19ae08df06ef87fb43cbe6c470f4785b34164a17792143837d42d5a4f8717a888682984f0c0106b8824541a2a79c705dc829e410f2167921e396f1c18c20a610b30878242f4e086705338a8d42d9a0b25157c8a90ab78f17f531e39a91c2eae784736aa58f1e2f3e4a46a1e3c3454122e1637054f87b3c1a5e084f0b6682c94ea3979c7868a823b4b98e09170b1b82a7c2dda0bed0b5f85b342fea66c7042785de4633d66c7848a85f14c4e672c724d882fd4ff6972c7868a85894124a1eef2ca9831bab98f091521a3832642f8a73473ba387cdc2f3e16cd0bfa83454818e0955383a8b7a2818f0d152359926c4c21609250f375dd1e968e508d06fa8345490b60b7904bc9990a968f0b5932555cd1e192e17e72f729df0a868f0d71068a9251c3c120c970bd385b34164a17790bfa98404f4b60866a4a3c34548c8e17570bcf82c7cf08e168f2f7285b342ef2424706fa926c28c8f17f525239511cd48f16cd179a5291e1a2a164f0b6685de4b5554247bf2a8fdb489a95c47ac5d8e802d88f09150b3c85f14f3995447868a82de4a7366586bc23c24541a2a08c5059285a3c2cf267fab023c28c42f61404784dd8a154b2295f8785929be1e2ef265e4a7c3c2e4c3ffe0aab0bd58206c19ea35a10bc68284479d9738786d085fd42d9a0d1525ba85d5c2d1e0b250bbc8239cc50d65879a42834528b0f0d71068a85e4c199a7cbd0f9287a94174a176704738355c2eae1677050f87c7c153e179f05a99fc1ca10e0da10b4785de4c50f17f52143c33b4da76367f3f03829643f8e0c2716728596c1ab60abb04839f5ac3eba0c74a843c3454164a0da10b475fc1e122a0d1506769b81c2e4a690705dc821e42cf20a79061785a3c2e9e3a011672826ec1b760993062d8596c3dc608470f3d826742c060a690bec5a41ea20e174f2a3d9f8eaa20f0d1505bc85fd47dfd7e07aa4d8a15460fd6e07868a9c01c2d1e0b250bbc9b01cb80e640738d88316c108e493b04ad87cec3ff63c88ae03df8ec2e9d6c07848a9501c14f2174eaa03d4fecc80f080d2a4d9b4ec6cfe0c5b04238c722e00f0915064c85f142cf20d152a3d82de4cff653fb0406958c2cff70915068a85894124a176f0f57977ecdca553fb99218a90ac7f70da139c550fee3dd6461506f5577ee3e2a0c953d7c537ee3da20d6938ba557ee122a1f15064a8de244b4a558904cd8b924c17551fbb23d82534d4f616d70f6b83454b6f608c5059285c94124a173f052f8279c1b1e091f2e7d54bee19da17930f7182b8c72e95cfb848a859e42eee093f0f0f858fc175e0da13b8187c54192a57acb87dc245418f2091505c987e9489760ca9325d878143dca1e5904a98374c9541) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x82516579485449796bef8b9f92fbe2eee5765285654fbebdee1f12b1f7c346c8c2a171abef7c346c5baa5fd4b6f7d965c18bd4defb2cb832daebdf0c410b348f6facbdf1fff28f7517becb2e083ebcf7c7ffc1852080f32cb8343ae3df1fa530aa547be3cee1e9f32cb8217afddf0c010fff82e04dcde1716bb77de074578a176cb377d965c1afd46efb2cb82ffaf5df6597057f56bbe13ee0c7f2577d965c16fd72ef868a9965c2ef2094ea177c5834aaed7cefa9b7826ec17760c5b04ad8216c2c4e0ac72c768d602b1df086934b75a3be3e9a2378a477c249c644258eca877c281c1a0e0c5b0bad8216c108e1fbb28b75ddbe1a2a0d250566879c28edf1e0706838256c2eb60ac70fdd8e442a6df0ced052c831643cd227d4aeb7c3004108e1e47062d85d6c13760b5b062c9f0ec14b1696fb7c882964b1da58baa8b7d4bb4a529616f859189bec64597e6f9ed7828aabcdf65970b7f5b9becb2e1e96a737ccb54c769766fb2cb85ffaacdf0b0f30d99cddcc5a64ef6ad37de1bc122a0d150b59836cc2d2a0b0f0fbb825f42d9a4ef70b128249418ee5ed70fdb5e1be122a0d152257821543caa0b5530d98f8043f8a16270f138316c2cb60cfb06fd9f2bc11da45af06318251418ee1e6306b19f8bcd25e682f058e8288ca7221f1318768bc128b5f09712b0795c3cee1e0b730445832ac3d56166b0bcd8ce54951e0a7535c7835b42d5a0bad05f89093c2ce60d1b05898308c3c461f050fdb5f2be122a0c790fdc836dc176e42910fc195242895f09150be2922bc861e1f76a457c2e4cff9e7c2f0fc99023c122a1679068a9f8bcd25e6d2f1782829cc1ae6167305b98346c2d361f132df69243c3f6e0c25063b5b4be1a2a08ed2fce94e443f6e0b1d06128358c18ed692f8fb582bac2ce608f30fb98bc14d5c17e2faa8087cf43ed608eb0575859cc12e608f30b058246c3ee62f05300e87ec411c617d120a75f0be1726642f2b0795c3c12a60dad1ac3590be122a66cf2a80859e4d05f65cf29e7823b4cd9e2f052a809af3aff9f08ed20478318cf99e66cf2a809573c44da53cf17829af3ebf3a611129c882c72a79f0a7306b9991342ce60b730515831ac2d365460aae7c89b4cb9f49cf0b39829cc95222f0529c85273e1726084b0f358346c1ada093304a985a6c16e60d73178298ed2cd9f0b930fb5833ac2ce60b730635879ac1116169b3c478b1eaf99f0b930fc99d33c17a64b0eba67c23b4d29e1673053985c2c3ed61e1b064d8bc14aa025f9d3a1687edcb69e1f130f8d9d6b42ee608e30b25889b4a0c15b4f84b8823b418460a23248782c7418ee1fdd1136955b4608e454f0fd88d3441ad9454faab68d574e29e0870b4a7c79ac17ea1f6cb8a7c339410a2624f04a25053e12e255010f9e823ac19d60aeb04b982dcc11e6091b044587dcc11c60bf117829d942c49f6a9106425093e100208ed05398302c3ed62f052a8097e742e260b1b0f8d8226ceb5a09730bb9823cc1716164b0585821c43f621e31061083664653a0a23042e9d182d71f0801047682e4c2cda0bd30be982c4c1a360b1b0f8d8226c2ce609730bb9823cc14e61f6b0ff985bac2c960b0b178295404f8c2087104a08a6f41a820a5d06cc82c7417ba083d04fa52a3e1726095306d6835b4f11e55010b898346c113616730479829cc1616608ebc47c7dac15d6167304798582c3ee6608f978297442811f560f2b879dc3c16e6088b2e0e5dc3e19d66a0eab87c326c2d36167305b98346c19d64a0ea587d014416e6088b06b59f072861f09150587825f42f8a550f0b6693bdaaa1f0d150b9282494d4ee1fb6ac87c7ffcdc1e0b3ea487c23b49c1e0b92a887c7ffcdbee0b16a087c24542cf232d52a3a5b83ecb2e08bea707c358c3cc6701cab07c79ac1ad6167305b987dacd41f171b2507d54042e25720f8400825c4122a0d01058085e843f42177136fb836cc17ea43f705d39bbdc3de609f305f9859cc12e61773064d85d2c14d60b6b0fb68279ce4024047392a87e9c82ce0a5904549cec46bd2172ca1fbc24543f8a5df7a6fb82452dbef65970b4b537de2cf21f110f79837cc17e6167305b985dcc3ed60c9b0b8d9014416d655012f7bd73b42e256ef7a0b387c429def09150b099eddcf5ee09a735bb5ebde122a6b7706008245419da0c29069482ca4132e1e7705bb87bdc2fee1e0f0f6487ddcc1ee1f990f5b83684d1ae28e306db583de177617bb04ad8356cc086179305638249c19862f7f05615edde96ee5b778bfa87ddad6ef09c932cb52dde49226596b9bbc3454118a0b250b1285c94124a1eb7063b969dc3f6d5577868a87ffccb2e0b17049b8203c3dbe09df206b83534137e5277046282c942c4a172504928293c1bde166f2d3bd7b5cd4ef09150b3c83684dca55277bfeb89e44da4670750be387f1c104e0c27062d8596c12b60d5b061d85dec13f60b8704238589c12760afb0f438351c3ff617bb0fff82cfca56e166f3a6b996dc122a1fff11bc837d4eb6e0a4f0b3c83684f92e5e12badbc34541af258d6b2dbc24543ffe0dcf053c9af9c149e7e3b165788de43ce60d730fb9837d412e60b73047985aac19560aeb255b98b6c2e5d4ab7868a879e480e152b7848a834543ffe0da3339b8373c14f26be705279f8ecdeb62caf11bc879e43ce60d730fb9837d42e5e097305b9823cc2d560cab057598b6ace6f0c0106b8834541aca4dfb062082ad4a46e51372c9b85be43e0a088505b485b44161217310b2683434f62559378676822c4a86e17191288544de1ae20d15067687e542eaa6a37058482624702a0885049a85be4f9da099cb51bc35c42e6208c90f26548de19da17930f7182b8c133a1ed30581824d441c5543786b8834542f265aa1040a8305416121ed306569ce64fdda331cbfebc5cf47f0a0915068a87ffcf3ae166f04928368c2cf20d150fff9af9c167e0dcf2569829f41aca0847062d85f1c2e4e16932d7094beaf3af0d150fff87be4e9ae46d70b1285c941bde54d72f6bc24543e2a0c950f4a896945e0a) (ReplayFast.packedGroup 6 0xaa704d385d9c15ce08172efb82e9c1a2a0c9904f3b95042fea0a251b9a8259c2c1a304905f3828c416c616ad388e79506100209716320b16042f421fa104f382df42fead64139078f804122a1627049398d7c18b6095b0633826ec3cb60a47043c8296418b231c90f888e7fc3f4e71ef04b3759062cce9781390785fd413cdc64184b882454172608a5065282a942d4a1e1f05be85fd4d53ecc410b57963b4b1de549f2023820bc7dca0c5905088265415d27e6f059c73106122ac04172208f80414f2725505a779106122a08ed0fff826545f46162b0f1582c8c12e60b7306e5837ac2e360c05058987c4c3f3a16dd055e70106122a162731af8316c105e09bb043c82964132a2fa30454858ac164633cccbc0d23bc7c01e7818f79837cc17e6167305b985dcc1936d580cdc0c200412e21fff0f48826441aae17d7051b824dc2e6e09150b6b820942f620b7d0bfa8242c6e6a0b7306b585db42d5a304904eb756062e360b6b29f7796063e7e1ed762c0c35c4122a17933edf834243d4a09a506d282e942cee0a1f054f85e7c2fe20c0904699b7bc2c260db321fa8584c754ab481042d8296c16b60c5b0b2d85d6c140e08c706ed82dec1bf61f4705e38791c8fc2091f068a833b42c1a0a3535da9a3bc2f6a0b1f0b9a957fcc0f60cb105b9836ac181a65df0bb7828941a8a1e3d06096d20618020915068a833b4123e0b7d64808231416aa1e25051287abc2edec301062d82c1c108e7a9f051aacc042c0e1e0706838596c12b6175b055d8321c158e1fbb05618330c54860a030ba7826743f4a163d04c1821642cea0c2f067482b942f7208c12480878b412e9b3019824ae004163e1e5124c29811b86030c01065d826ec140e08c705618a90c140695010620833a410b21f213c1f6540614821e35600085ed42e6a3049058f981eccbbe0b7306d58303392030c01048a833b481fe08253bff8320414821e3549008211c188e0c5b0b2d826ec140e0ddb06fd82f1c14b20c590bda859a41a7a17350f57b000460920b1f06588304cc0f60d4505b985dbc1b560c0d32ef6480738021eaf294a859a41b76165b057d87b442e099c01848ab000570020d070bad87eec14b20c593adb92adc73fe174f061792bfc2eddb801840085ed460921735058f981ec16e60d7306d5821ac11020c0d06188e24380030801384a99c541aa26397250a82202efff0c0106209f3fc3d5e61ff04dd82eec3f760c5b04ad85d6c1af608470ba382b1c1a0e783f2affc300419da0d210f9085ad42d72099d0bc18280c3e8561ff86008245418b21f21060c85864185e176f217f8316c108e75b70ba792bfe3f4a17b93f9d8b2bce22142ff85039e0faf9ff50ef267f8b6fcf07d4cff8676826ec1b760c5b0b2d8211c1a8e0a350bda85ad4133a0a033996503fe80fe0c01068a83444c0fe1eaf34bf83204d76a0a0704838341c18b60d5b0bad8276c108e1fdb0fdd91dbc14b20c59046a82b0473fe776f0558831c2d2ff0c0106209f9fc3f76175b06839aed2fcff091506768296418b2533b22e6830642c320c2f0bb782b94a0fe0c5b05838211ceb6e099d0ba78280c2c6a3dff0fd28581c9202165b0f168236c190e09e11bda541fe140e6bb4b03fd43bcd769407f860082454178a1ec50f5785dbc47da516f04dd836ec18b6165b04fd82becebde1619069887912fb7f0d71048a85e4c8fbe082d0516858b42dee0b5f0fdf879fc1aa64aef0b09836cccfbe2535068a833b43c7e17f52c5f82d54146a74bf04438321c18b6165b04238581c198e17b5066182b0c147a2780ba5fc79d41a0616cf102a8b2bc8b7558bf8f1f96c8440aa6a3f369f826ec1b761fbb062d8596c2eb6084706438341c146a0ced0f3a85ed41406099d065a82afc2d5a53153baf85db2da7f0c01052c83164146a6e3f0620825a411820ac10b34825d4150e095b04c38271c10c60a8cb71fc300419021f210bda8581ce07e165b0643960fad47f0ced042d82d6c18b6175b04dd8281c110e1e47052c83164b07e099d069e9e0fe146a17b4ac1fc33b414061f5d0f3a5c0fe18020ced05038341c18b6175b042d8211c3f7640bb062059f7e2c267df4a3efc2004122a08ed2f6f87b5413aa0dd5046f87fb48bde161306d98297c16fa2ed534ef5977ec0f60a3105b9821ac652169df8bfa8dcd460921e5f0b5685db448824f86af6fd6b7cedbe174d2c875db7e16fa174d32cb9643c2fea5ff4ad6fc2454f03e68df06d987c54192a16950f4a9ebbcf3de558912d28de24133608f305458b2bcc17568dfaaaf9ebbcf3de65972c8782df42fea37352d9088154cebd775f848a8b2bca6bd675f848a8c124177e16ad165785db4a62a535fa5f3982eac6bf162704938316c12b609bb0f2d8291c956d555f84769017c1bee0ded040e85ddc40e217f51b9a9aa7c122a0825312f8c124146a08f70bda962542e6a0b7306d5830342d5a176d310f879aac4bf0d150fff90fec645a0abd0f35835acc2de167305b985edc1936171b0f129c934b1da5801043b5017e11da0b9329cf833f415fa093f05be85fd46e6a3049051a85afc2f6a17351a3054e7e1a2a5c9f314f8231416aa1e2525f785fd46e6a205516578b0b4cc5a176d28cf87db2e33f09ad16d45467e12e254950b56859cc15e6160b0438832247d921e51182485ebaf53f7095338a9707ad53f1e5b04ad8249c7c024eb2b14fc2454b93e0825324f5727e16fa47e135f78aab4148d549faeb79f3bac93f0915398f9afbc7c02162704938316c12b609bb0f2d8291c14b20c59294a8c724956e39ff05d78233c7dca1e2f320f833bae63f17f51b9a9e47ac63f72652c4a9261416e60d731657998b44b2e176d16d487db2f23f0971048a96c8440aa2caf2846998b414f254950bb687db42ce616ad05798582c10e20c891f648794460920ccf2c7785ebac43f16730455829d49f0d5c1f96578f4b45e5a53151a5487db2c83f1fa5339290f32f03f0915047682e4c123a1ec304e187bb42fda46ef0b09836cc67921673053999fbe122a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xda110b09836cdd4c2c0e0d248c23b417268b110f618270c122ada1106d985fd41392e7110b9e82df42c9e1fc50b3c8344c1a361f1b044d859cc2ee608f305398592c161632d50bcc82e65b422174d383079c46122ada110b09836ccbfea0825125e8346c2ce60a7305fa99fbb162317f5728882455b4221613668897fd57a221ec905fab1d837a2309156d088584c1b66249140b073446122ada1105be87b242e9a168f5308794464922b911648871446122ada1106d9aa983722309156d088584c1b6643f5553072446122ada110b09836cc2e9a9a60c888c24542f260dcd0b698205c2fae16f704fb85c7c16be1f5f0fdf879fc12fe09c96d0885d343c7ea611848ab68442c260db35d08c5fd534c1da11848a87ffc2d621ec932f79fbbcf3deef612d77824541a2a1fff4cf0832642f8a97e10f7f827fc126e0d3706078267c3dbe09df043f85dfc3efe0dff2c8785b3485de16b305aa917843f66162704938316c12b609470be38291c95a60da10b3c9af9cc2160dcf0b378368c3d260a3505faa29841a9a09bf317094beb2fc30d1567d0b0f84132e097705bb87bdc2fee1ff70f0782c3cc3661f770b66959bc1772095505bc98fec1b6dc3e1848ab83849bde66ef57d091bbc8bde7aef32cb830fc1b42167935f387f3cb21e0d030bfab6784129a25552ffa7678617ea7d56ccf0c7ffd13c2aee157d0834db13c30d150fff825dc3fee0c0f048782c3cc3661eb706be85de4164a4ef70b6687ddb5dc30d150fffb838511c21eff04ff824dc133e1edf04ef821fc2efe0dff052782c94122a0d150fffaa38485de1f5522f08589c124e0c5b04ad826ec3cb60a47246b9643ca2de24af052c8316480e275b70b37837d473fe3ee50b978373c1b8a0def351d82b943f4a3caed470c7ffc2d9a0b3ec470d965d9f424def3377830fd7ec1e0e18fff979bc3efdc0e18bc78fdd49cddff618bbcbb5837ec30bf53977b1604129def6184d39443b5ec3167311bd73d861a2a1fff05bb8287c19be1edf3df685de5e6c1c7618fff8239c2eae09770b0f85a7d6842099ed5b0c587ce79af360c5b0c2fd54f41f36184008245411daa9610514858a41b4e0d9706bbbb5843f8ac1610b5b7b586122ae6610b9e881c42cf2099904258292c2c96167305b985dcc19360d6b0f8d82fd4a7dde96185fabbb0352c38161056a85b9c19ae916165309efb322c309150fe287a3d82c30bf53edf6058618020ced4d3082f542faa1f5f0b2fbd98417eabd20fb30c2df554c2098eeb30c34543c4a5294f330c2fd5b141a66185fa8b0b473ba711531f7998b4a7dd9a6185faace83d4c30bf56f506a98617ea91a0e530c2fd560418a6186d09f55be4c3097105c982294194a0aa505b382d5c14ee1e77060f8327c173e65ef048a82094122a0d15403082a3c17ea2fa36320821e414f21e1f05aa82894105e0b4f05be82dbcd83a1f4d068f82d8cd002451d0fe599684595d8061848a859e47c727ec12dc08b7541455afa1b2cb82adb9f430ced0b4e9d9bbef430d031a3d6de8611da1fff058e8fb341579a7a1fdd09b7bd2342168efdd0f2e84cb2e72ef0fe79a35c40aa32d4e5d0c584d23421e4f7f506ce86122a0d1566d08345dfb42177970d085e9bfb4309150412b2c841bce0b7d4b6085e9b9b4309157f50aa684104a0d3f4b608313c16fa25ed05638256c3c0e7a9f182498c7c3d7da9a1848a834542ef2a1a1062787f15704191a1848ab86863f8a96c0d0d0c34542ef2410f06277fa86563aaea14b5077a861a2a177905beb2c835d430d154b6085e5c2ef2cb2105be87b5b2d430d155d5082ee42ef209797d50d5d94a019baa18400830059642b0210b9eb9e052d826dcd102a98fbc1b1e1f130b898d205714208470f2382e3c18b6175b051a87d34140e0b5b05da82ad418820a410440822847412662d0bb66e2862d5a76eeec50c300419dac7416590830a41a520b290b9487ca4132e097705bb87bdc13eedf212dbba7c83be435a6f0f5b67c86122a1793042c826ec17760c5b04ad8589c158e20551f0082b0c19860d030f01836dc3da60d83649082edb96430c010676bc48415aa0bd50bea8235c1aee161f0baf87d7d7a4309150bc99cf342cbe17b505038781c18b6095b0b1382b1c7c020ac306618a90c3c061f4f102a87b4c1b06162f6490c5ee4595e728cf890c35c54c421e09048485a9c1b4e16e7060bb78842fea0de6ef10cdcd41bceb6213d4f8c1242fce2caf65106d8861ae60b732c4a8c1242fcda62186b8a70842d220a090b048365c19ae1fd74b60a2883944349854910628862f2ee5810bfa8dcd5f8419221b6d68965c2e16531516d488853f8437a9f182498c7c1bad9c21ea108355c2cee0a1f0f8fa5b056843c5810b4775087a0420dcd0beb85bdc16beb0214b6087e3b70430a7306b987dcc2ce60b730479879ac1a36cac0d810c3264fb7dd021c2e0bff042c7e0a5f64e0a008619329740ffe0c345597820c9973a0a5d0417ae0af72b9087ebc3cd60b6b0f12859cc2ee60a7305f9a5e04122a6a9f392a82b3c595e7896e5e0f6705db820af70bc795c843cd60d6b0b3982dcc3ed60a4b0b8d836847eea5cc4f6e0c20051b82170150e0637062c1ac5c10b5b85fd46e6a3049318f82e3b8b83eec14b60617078982b2c154e0b67063eae1e8f24f6824535383b1c164e0c5b5c2eee96c106c76c7062fea37357760b07054383441d05cb707072d827a9f182482e3cc0f6691d208e7bb06100208ed0514858a42d6e0da1340a947b32d8309150b3c9f7bc821e0a7306b987dcc2ce60b730479879ad9583169b057595404a7ddb2c184b8823b4172617cd0fe682bdc1abe178f2b909583c3cd60d6b0b3982dcc15561f6b20288348c163a17dd06ee823d389830971064cb9d052e820bd7057b823c4ae421e6b04b5835ac16d6167304b982dcc2ee60a730b798242c17e6df41840082454595e300d0fd8821c414f21e510fb08ebc32e839b8123ef79d063eae0d5f3edf71d061002097104808340416020ba10bd087e8413e2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x979158eb68442e9a09156d088584c1b660bf57d50624c618020d150676b68441a520b290b9487ca43fee090f0ba6ab8c42ef2a2310f5b6b8c7be421f770bfa82df417ea9f20eb18c33b43ffe0ad50f4e82b9c11ae0d77060f85d7c15be16df04ef85f7c3fbe2491068aaf0c42ef2098f5118c2455b4220db30ba6aa983786309156d088584c1b66174d55b0730c612e2091505c9a7f44114a0ca505b38255c14ee081f044f8367dd06209c964187a0c6122a08256d08720c762a20d157fe882a3c2ef209150b06b68441b6617f579307ff46122ada1106d9a01833fa30915068a823b41726da110b09a8744183a0a1d0b0e823f419fa16fd0f298585c186e16ed04298294dbca21ec90ba68209417721f550bca8295412aa17790fbc82de412f217f5051a8213c3d9e0d2f06d090785d3a2173d21c685afce822ff913139b49452ca27e9557b07a746122a160d6d08836cc7d0e25873f70859ccfd2a4ce0d0e8c25c4122a0d1505c9b68442c260db3796882f342f9a1fe705eb82bdc1abe0a7f1f6aa7a443d92082505dc85de416f20d6d0bc782b3c1ad60da156a87cb46122a0d150476b68441b6694d10f0e824743e2e0b374f4887b242e9a082505dc85de4497a164f05fa9f7bb29a30801048ab6845b6a2e8d14fa887c043d92082566a87a346122a0d156d088584c1b6623f50f6482095fea20ba70bbc82df5ccc1ff51ed088584c193267eccfa8c3455b42216134f4885de416f22b1d12489efb5b422174d048ab68441b6617f545b076d46100209150476b68442c260a290b1487a9c43aa1ec90412824541a2ada110b09836cdfec2da110b09ba5835aa30b7326487354612e21fff0b48833c42d4e099706ab8235c2fae0a37049b85cdda2a20b9758a882455b422161306d99107362a3174d6d08745461a2ada110bbc85d34122ada1106d982fd50041de51848a823b417269e91050e8794c153e09c905faace432ca309150b06b68441b66160b0635879ac18361fb1043882e34131a5de506b6829442e59d251848a85835b4220db34228859cc2c160b2b0635879ac18361fb1061aa3e4418de5de57bd0836343d9e0d6d3f4a85cb308a309710b06829cc2e1609ab36d6830343c167c4d04b982fc42e567e95061a87b3d1f22f7a106377fe461696174b0b39825cc14e6170b0f059b6b31f2308010b06a2e4414021e510f54821c42c161e0b0b39825cc13560cf3060685d04f89a57b0c5c8c200587220970d9c8c2455b422161306d9ac084bdd9c391e6c8859cc2c161fb104388965c18620a511c807364610020971048a85835b4220db3053985c2c2d960c2b04d585eac11026dad0606830c412167c4d06268ca4416e60bf1067c878ac10ca406104ca8784cc58a0b98cf48c2455b422161306d9a6a44143e0d5f06ef892445daa08257d48837d59ec1fa91ed088584d60427beccd48c25c4122a0b936d08836cd49220bcd0be6829fc4922174d0412835b43cd60d6b0b3982dcc14e61f6b052585c6c122a) (ReplayFast.packedGroup 4 0xe271864cac1c344e317934888ab1c415a60d176a98af2c41932dcb0d638f51c4122ada1106d982fd52d81d47186b883455ac62a8710bbcb61c43c12a61106f3761c7ac62dcb145888247b50e3d63106c785e9c2d1ea4b0d838c34543ffecab10b8b834dc3efe0a3557d882ee43cf2172f2d0e9ca335f630915068a823b419da0b930fff85835b4220db36b18b66c41bea63ef2d9088154595e7e6d388aa9984cc5a08790b9e87db42eda54950b979c67c1b5a167304df8254c15e6160b0fa682f4c165a0b136fa085b742cdeb7a10f12975bc1b3a50ef1d1a766c6122a0b930fff85835b4220db36b1882fd4b642205516579c4554cc2662d0b9e87db42eda549538cf836b42ce609bf04a982bcc2c16304905968281c1a0edf41062d85d6c2cde085b042387eedacc1cab186b883455ac6291110bbca8ac43c12a610d158f58c5b96217570b4fb79437963acb15c58772c75a620d3f49987b2c63ffec4b0d658c7ffdac62c511052787e3c2f4e168f0627a92c62f2e9fd0e258c25dc13ee893106076e2c78a220d8eec58c33b42f261fff05e187f0c19a60a9704ff824542c1ada1106d987cfc146a17f562888793c16facb31053c85f3c1a06d33104b782fd440aa5b211657930c4823a75150bb6836fc3c5a519f0fa69b2d396635a1d048ab68441b66680ce998c7be468f59331848ab68442c260db36b18a69854c220df506c787b5cb5bdad31848ab68442c260db36b18ae843aa630d156d0882ee42ef2))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1eff043f85dfddce19571c888ba5c43efa09170b1b85fdc153e08ff7538824fbd2e3e1710b618325c3e6e1e0f0bcf833fdd4e2173ef0b8fb9c4182e1fd70f7b87c7c2f7e167f7538858fbdce309156d0887b24104a1fff66a8aa9c417420aa704d385d9c102e1e17058b8225c13ceea71eb18a7f4354e3d8b1765887ffd44e20b3f7138b1444149d) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1776e3b8c7ffda6e216e7066b82ddc103e0a1f05af8337c3dbe0bdf75388297ba6e31fff66b887c943ece0b570f3b85c7c193e1e9f05cfb58c598621e1ee6b8c7ffd2ae2) (ReplayFast.packedGroup 0 0x368442e9a1fff63b8830a41b4e0d97053b859dc2dee0bf704078583dd4e2))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 12 ||| pos 36 ||| pos 38 ||| neg 39 ||| neg 48 ||| pos 68 ||| neg 102 ||| pos 103 ||| neg 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 12 ||| pos 36 ||| pos 38 ||| neg 39 ||| neg 48 ||| pos 68 ||| neg 102 ||| pos 103 ||| neg 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 12 ||| pos 36 ||| pos 38 ||| neg 39 ||| neg 48 ||| pos 68 ||| neg 102 ||| pos 103 ||| neg 106)) (b8 : f 8 = true) (b12 : f 12 = true) (b36 : f 36 = false) (b38 : f 38 = false) (b39 : f 39 = true) (b48 : f 48 = true) (b68 : f 68 = false) (b102 : f 102 = true) (b103 : f 103 = false) (b106 : f 106 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 25, 72, 76, 79, 97, 136, 205, 206, 213] := by
    by_contra hno
    have : (neg 8 ||| neg 12 ||| pos 36 ||| pos 38 ||| neg 39 ||| neg 48 ||| pos 68 ||| neg 102 ||| pos 103 ||| neg 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 25 ||| 2 ^ 72 ||| 2 ^ 76 ||| 2 ^ 79 ||| 2 ^ 97 ||| 2 ^ 136 ||| 2 ^ 205 ||| 2 ^ 206 ||| 2 ^ 213).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h76 : (2 ^ 76 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h205 : (2 ^ 205 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h25, h72, h76, h79, h97, h136, h205, h206, h213]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 205/2=102 by decide, show 205%2=1 by decide] at ek; simp [b102] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek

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
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b102 : CertH5.Sinz.extAssign p w 102 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed32Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b12 b36 b38 b39 b48 b68 b102 b103 b106


namespace Packed32Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x6960296864b41258025a1e2d838b018b4345a0a2c022dc3858185a042d0c160416800b61fcc0fcd0be687ff01f3786f303ff4179a03cc1dcd06e6c0b98139a01cd0f660766e06cc1acd056680b307334199b02660c668233401983e9be0f4c074d0da682d300d343a9b06a602a6865341298029b8793039340c9a1a4c0a4d0126c3898189a044d0c260426f00260fc683e340f18371a0b8d80e3076341b1a058c198dc1318031a1e8d07460346c3518151a028d0e460646fc31182ffa088d00460f8683c36070c1b0d058680c30743706860c868243402183c1a0e0d818306834141a020c1c0de040c180d0406800301ff437fb07fa0bfa81fd437e817eb82ff00ff407ea0df405f50cfac13e81dea06f50d7a0efef82bd00bd41bfa1cf40cf5027ac31e811ea00f50fba07bae07741b7505ba80dd075d41aeb02ba0cba825d402e83cebc1ce80cea1a75053a013a871d60c7404750c3a821d001d707da0bda81ed43768176b01da0eda836d40b68336bf826d006d43d6a0eb406b5055ac0568396a0cb50c5a045ae05fc19fd04fe807f07bf41dfb037e0d7e82bf405f839fbc19f809fa18fd047e007e87df60f7c077d0dbe82df002d70f9a079a81cd43668166a0335874d034d40a6a19340935f009a0f1a838d40c68346a0a35808d070d4186a04341835c00683faa0fd50bea03ea86f560bd41dd501be817506757875f0275403aa0d7c057d0f6ac1da80daa1ad5056a016ae1cd40cd5026a86350235600d41f5507aa81d506d57e0b5403550eaa83550155432ab04aa0f2a839540ca834ab82950095438aa0c5404550c2ac10a800aa1f9507ca0cbef03ca0dca825f402f8072a1d958365016543cfa0e7c067dc3328132a01950f4a074ac0d28352a0a95014a0e4af832501254312a08941f150d3ec14f81e2a07150d8a058ae03141d15013e871f0345418fb028a0c8a8245402283c2bc1c280c2a1a15050a023e861f6087c02150e0a830501057003e0fde83ef430282f7b040a000a87f941fc82fcbfc0fc837ca0be501f20ef28379607bc05e50cf28279007970f720dde82ef407783b7a0ee581b906b9415ca02e41ce5e0ce404e50c72836f016f411cb00720cde87d941ec80ecb826f06d9416ca03641d6506b2c0ac832ca096500b20f32f806f039940cca1a641c650632c3d7808ca0ebd0c32035ee086400650fd283e901e94374b0d5e05d280e943b481b4bc1578057a1cbd02d20cd28269601a40cbd025e862f022f70f52075281a943548017b05520152872941948094bf0c520f9e83cf411480e7a00a587c903c940e4a1b240b25c06483a4a05250c920492804961e240e250512808906cf7830906094004a0fc40b3d0be2c0f88378a0bc501e20ee2e0dc405c504e2807100cf61d3c1ec5076281b1034f7c1588058a053d0e62066281316193c18c50462824f03d1703a20da282d1406883a8a013d878f03514328a09440145e1e440e45071e8191018f4348b0d1e0522809143888188b811106114108a00441f8583e101e14370a0b840385fc3b080b0a0a3d0cc204c2808f601841c3d0f4283a101a170d420542802141e080e0a1b0582c100c143a0a0c3c0505e043c183d0c828241004143c0b041e0702818143408140b808107014180a040418050402c00083ff20ff90bfc03fcf86fe000f417f203f81fdd0efcc1fb82fba0df903ee0cfce09f801f90f7c83be06f7417bb01ee037c877741bb835f3c15f005f205dd0e7c067c813e618f808f9007c867707de704ee07bc81de436f016f301bc00ee875e41af03dbbf076e04bc839e40cf034f20a79871e031e408f208780079c3f701f7206dd0d6e0ddc82ee60adc03b90edc836e016e7866e026e403721eb80eb9035cc3570157202b9016e0e6ee0cdc0cb9025c862e022e600b81f39079c81ce06ce7c167006721d39069c029c864e6093801390f1c818e068e7051c011c870e4187008721839820e000e43fb20fd817d9e07d81bd905ec80f6077641bb302ec0cec8276403b03db38137063740db21ad80ad9823700b6439b200dc0cd9ff0c6c046c803643eb01eb21f5d86d6035640ab219580959c02b03cb20e59032c07ae869660a5802590e2c83160116786160216400b21f98075d07ccc0f3037320b9901cc06cce0598199904cc806603a640d330d4c054c80a6439301933e04981899044c802607c641e33038c0d8c82c6436b816bb80d700c643a320d181d5d0c8cc123002321e19070c030cf0d0c050c870641830083218198357015743fd20fe8195dc12b82fd2015d03f40df4c17d007d21de902f40f2efc1cb80cba19e90d2e00f487ba60ee81ae9057480ba073a70c740fb482da406d03ad20d69815a065a412d201681e69e0e681a69052e8097029a404d30e340634811a430d010d3801a07ea438ba0fa807a986ea02ea407521da80da9f02d40cd4826a403503d520ea981aa06aa4155202a80c5dc39501952045d02540c2e822a600a8085d002e87e703e7786ca02ca40652079c1b9d0e94c1738073a1d9d06ce02cee0d2805290c94824a004a6199c06290d14828a008a7f04ce0e14830a403383d3a0e9d810a060a40d3a08281a9dc1538053a1c9d064e07e485f2607c81bc905e480f207727837201724339209c801c90f64c1d900d921ac901640e64e0cc8049d0c4e8227002743e3b078e02648632411900193e1f480f4903a486d201c7406930d8e058e875241a900a93865202524063a1d1c0149068ec0a383c920e4903240d24f05240124864741890089218498212001243f120f881b89c171007121d8906c402c4c3310131201890f440744fc0d1035120a8901440e44832260488188904448247002270f84008e81c243c38161203098742038741a1205081909e090801090f04838201824341305040104870241810081381870687430120808000987fc03fc40fe21bf00bf1f01f80ef8837c40be033e209f1807c07bc41de206f01af1c15e005e21cf106780278863c60a1c08f10078808707dc783dc06dc406e20d70057104b8c02e03ce20e7103380d38e0a7002710e388707031c604700871003887ec03077f810706074176203b01db106d8c0b60336209b1040e000ee1fec06b10d5882ac00ac4396307f60bf681fb43e601e63c0e6036620b310df60198874c60d3005310c98824c02fb700980f18838c40c6034620a31808c070c4186204301831f01f60ef6820c41bd800621fd183f405f440fa21bd00bd1c07a03ba20dd102e80ce88274601d005ed0cf6827b007b783b401b4435a20ad002d10e68c19a009a218d104680068e1f500f5103a886d402d461eec03510ea883bb01bb7e0d50055104a88054079441ca303280d2886bb414a015db809400bb418a2045018510428c00a03f220f9103c80dc8f05c801c8876441b200b2219918264006443d221cec0e91c19d809da06910d480548c052039220c9102480c48f8224063b41e2207101b110588c06203a220d1102880c88e091001110f088184068441423010804768704418200823c3020102200ed0fb60ff083f860f6c076d0bf086db01f8705b605f080db407c03bc30eb60cf08278403c01adbf87b803b840dc21ae002e10e70c19c009c200e10fb007b0e07601b6105b080d8075841ac302b602b08658412c032dbc02c03cc20e6106300230825b6086000610fd083e801e8700b60f3686e841cd80cda1a6d829b07a8435420aa002a1f01360e368728418d808da0ca1861b021b400da1fac18a1c164006421d2106900c908248601201e2107d681eb06eb782eb00eb43b5a0dac04210410c00403f8207c102d60de0e0bc003c10ee083700170619ac09ad0ce0806b07ab7e09c00ead035686ab00704155b0760036086b0415800583873003304098218c008c10060c1e80055a1cad065603a0f0da005a080d043a801a8205418250005043c820e400641c0958048204410c560420c00803f020f8103c00456f802b00e041b021f2c0f2d0cc0c130003021e8107400340e1a800a810140872003204310300400f8081cb43658165bc1e000e021b0101800e8083406032c05010c808240074b70f000700818043400140301000e008600410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1eb10b138249c164e081b0f0d85c6c2cb6161b066d89ba240330c010f5885f1c144e081b0b8d87fac16b61d5b13744f7a618021eb10bc38211c148e081b0f0d85c6c2cb61f5b058d89ba619620ab10bc087744441122e98fc68dca44b5224e89a74c206c2c4d24e99e3485d7c189a163f0eaf831d466d20a2717a485c6c75a2294099b4ca5a475a20cb10b2d8206c2f0e162712544a5a67d922e691ce48f02415052e69860085e1c148e081b0b8d8596c16363d489e34c757c18020c7515d489a242cb6155b040d8346c3fd60bfb0bc08eea614aa0c3495d4c5f4419aa0cb112a0820d25b53171b0be88a5024b530965068a8b4a2535309650532826b413113ea98eb68578c13c615c31c584eaa62bc609e304d18768c3d2616c30b0e4d2a618aa161c9254c75b417c615e304f187b0c2b862f2991e887a4a6e530965059985c547c02163f06268bc242ebd2d2984b28e7c454520b330b8a8f8042c7e162706268206c2ebe165b13444a8a618023fc90bc38211c148e081b0f0d85c6c2cb61f5b058d8f8227f933e491f6485a0c7992175f0626858fc739217c717a48d72610360b5b13044e7263ada15e304f18570c60613ec986008231c158e081b0f0d87fac16b6095b1f044f3265a92260905ad8206c118e29489464c206c3c36165b0b0d8f5225e930c010be38289c1036171b0ff58756c7a9336090bc04b5264d12095b0f0d82b1c529330b10ec14c5263dca1ea50fd84f92617c623090b1f831342ebe1d5f067e8a6242c062b8913048bc244d121e930b2d8556c17fa081b068d85bec17f6314095c4c2d6c2eb6081b050d827ec3df60835046a8c5025313308913448982416b6081b04638cc224d130c010f58832c415621dd10b2882544691308f10bc087d6c51131e1b0b0d4c22612b61e1b05638cc225e13162710588206c3ba22b098b2d832c266130c750ac148c2618023c090be38289c1036171b0ff582d6c3ab63e098bc0898246c1309510558498263d6209650fc48312411e122098628823c278130c010eb682f8c2bc609e313e88594c133a1e930b0e8589c124e09dd040d8786c13f6161b0bc08757c14aa1fd49cf8c7ac412ca0be31bd8856243f120c490b8a823c416b6175b0fad8336c10360a1b0f0d85c6c2cb609fb046385f1c1936159b0f4382e1c108e0b271a38880c43cca1d6d0bd6858cc189a35110baf8757c19aa08b10fea8315419ea161d0ac682e343f460bac9a38c79942d061d8317d8858fc2c6635111a984bec646620be29bd8c79942f1228b09dd8c578c13c633b18f61892c247630be30bc38211c10361e1b046385f1c124e16830af18278c3d862d309358c2f8c118e0ac7040d8786c2f0e162704138ff42496309a30f494e2c63b46161c9458cf74461630c750eaf482c63d62162705938206c2e36165b066d8fd4266631651047848cc613c634311698c274c3d2535318f58875b4189a175f0eaf859d419aa1fd5062a858743dba0add0bfe834842f1a168906084d0c63ada15e304f185b0c60630add0b0e480c62c7e3fd18af189f446fa316530f4949f463ada15e304f18267447a31ea30b0e4f74646a23e011d68832c42cb6095b18e8c206c3c3617871768c2b1c6da31d831c508560a75a30c010f58827443c421d5f041a827ec17f6081b068d82d6c2ab63f51847885944156137518ef1830ac2ed60d0d04568284a46a309650b138789c124e0b27040d8286c3c36171b0b2d828ec3ef609fb04638576c12f6177b05c387d1c2f760847066d8fc443b061e830419824cc166617e50f7e858fc10ea0c010f58879943ada351106588e78411e22de104c485d84184217e10ada82464155e080305e58553c3a720add0ed9832143d162a410af74fc4612ca29e10ac1820cc12660b330bf2858fc10ea2a111a88c7d4417a217d10af785d7c2e461f2d062687c343cda25e106154a8463d620cb1059887e342ca208f116f0826242ec22be10f9985cac3cda1f2d0eaf875342ebd2be184e5826d43e5a154d0baf4b7862f5a154d0ad6497863e66172a9cf0c5944166129e18eb687bf414063a61065882cc410ea3e6104b285eb42c123f61055787ff42fc2086504c4856b43a9a1d5e9fb0c5ac43cca1d390f70856d4139615cb0f99832cc14e61f73058887ec43f4216fd0417485863e660a729f30cc6842ffa36618fbe858724cc30cb30b394e98618021f5105e885f443c4215ef0baf8757c3ada0835066685f543f1a163f0ace85c8c2c3a1f0d0bfe858ac155e16b3043a87b843b9615b494d0c206c2cb531a18f58825943ada0be3047885fc414a21f150fdc82f4c10061665056e87b74110938a18eb682f8c3efa0cfd14c04fc8618021eb10b1382c9c1036171b0ecd8336c11220c9104108fb024a430c010f638cb042e3608210fcd822425c430c010f588231c158e1ec7040d8786c2e361feb05ad8256c3f362dc09410c30043d621627049382c9c10361e1b0b8d8766c2cb6161b066d8b70611220c910bc08750418c20b310644823c27d831de1059882fc411e126c1865687ec275831d831e208560a65831eb1046382b1c3d8e081b0f0d85c6c16b6095b0fcd82cc411220c9105f88778411e12b418ae8823c26683172b0f998272a7a831781055882304186925418aad8e5061a360bfa94a0c756c196131418eb6858742b3a0c350bea8753413a93a41867e87a4a54831e650652856a42bb13c418eb682f8c2ffa1ffd0b0e85df43d2530418f3282f142d921f9897c0c5ff42c3937818f32854e443013b818eb685cf43c7a161c91c0c75b417c61d830ac1823f415fa29818b0e82ff43d2521818f32832942b520ad89b40c20042d621fff0fcf82f7c14fe39009e40c20042d6209df0fdf8e40271030c010eb6830a4145238009f80c5c6c148d2f0186008589c124e081b0f0d828ec2c360d19048c830a412d217809c80c5c043f620ab31080c5acc11e53e0184b282f8c12661d330f494e80618021d6d068c8246418520a290b34879a47003161d1400c5e0460030a471000c5c6c1635) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd1b0ff587fec3d3616070aad8309c156209510bc082d845752169f06268557c2bc615f50b1a822d258eb0d1b06134d1d62cde247585e1855442bc61ef9103ac7f1c14360c7a97dac8454462a32351dea4eed62bfa0ad30aec82ed42c461da90faa4d6d63fba1eec92dac5ac43cca1de30412830944a093eb58fe88318c19621fd30b2d8206c2d4d32b58fe18754a456b08250f724f2d63b6a09b50aae87d52496b0b210b804e2d62d621e650ef187d14118a1ee4979ac20042e6615f305658272c2e021709051a85f04136935358ab6859b47aca1db504da89f942aba2e3584e487bb26c6b2ba9181289a24546b29a10ff54c8d618021eb1063a8cf54575209fb05fd8206c1a361feb05ad8556c4dd137d585138b6a440313bd590828975257ab1d7504294cf5618ea1d6d061a820d43f2a262492eac839443a939d58f4985f0c63ab1e2d0ea948756136e08750f70830043d620be3063a85e54702a09fb0afd877ec10360a1b0f0d87fac13360b5b04ed82eec3ff615470b1385a9c3d3617db063d8581c110e15c70563858d44f2a1f350541832d4125a1e2d0f7e8768411e20b610f4982c443e020a73040887ccc53520c8b05188a9043b6d2795860087ac43ada0be31c5087df419fa161d0f49823543f46342505ee826b411e2092d045a82fc412c20a0d0bc082aa418461f69043c82be2712b0d2d0ea94a2563d921700984ac20943f4217989f8acf594145a1f9318a449c562ada1de30bde87ef43b692315860087ac42d221d97128ac2ac4722b155b148ac346c622b0bfb1c0a4845618021eb11e0a85a442bae0c4d0ecb822dc580a0ab09e0acbb94189a0a77120acfb94702b0c751a624a056100208eb19f285acc2f420ab30b8049f963bc61f930bc987e6267cb08010bb5823ac3e6616b3053982acc16221f1104708ae927dcb22e506004bb96180220e50fbb831d42f2a0c351172c27ec17f6081b068d87fac16b6155b1872cc2e47a9120e5863a85e54186a376584fd82fec10360d1b0b138309c49513d658ef182b2c1396176b051a8284c2bfa1db490b2c20042ee608f30f9985acc14e60ab30b888899616422ba49e32c20042e560cab0f99826cc2e660acb04e5825cc146a171104da87704574b17210b804ce96129e0c57063a8d6925b4b09a30fe94d6966d4a15cf18d285ada534b394106134c69618022c8516028b8147a9136a5862685d3c2d6e2ba913448596c2ab6081b068d87fac17f630249452c2d2c3dc930a58b1a8231c10361ffa9792c9824617226889392c75b4744a30249592c589c158e23809192c9b647a4b2545068c4b49610021e650b80833841a2217110b9c821827c4b1775044e8250417292625846a85872744b1dfb0bfd8786c2e360ac70a9d8f762684b1fa305fe87f4a704b0a2504294a096105a37c49812c7934186a0c010f268bb126f8b16b10ef1830b4578b1fb1057982ab43b660aeb05094d71610aa178092e2c27ec3bf629c5840d8786c2c4e2ed09f62c30d45d8b34b91b62c29542f0126c58f0d877ea758b1e650b9c8ca12658b096505248598419212cc58f268d3162f2a0c349262c5874125217809462c79943bc60c3305198284a5e8b1eb1051d824ec10360d1b05ad8556c4c1208f10ee8832c24a8b0c010eb6828a4185221458b0e875a42f012e458539825cc3e6609b30bb5832ac6f0a096c9e22c30044db20d1904b4858a42f0128458ba68ea12608b08f70f5e8283a7f0b16c90abc4be1618ea23809bc2c5ac43bc616ad05568ce163f620a2d05094f616167a163d0b0e4d6164002178092c2c2b84730b1fa10fd84a6163e6616b30bb98fa163ce608ab1b42c25b4650a1e6c9d42c2c6c7e022c849942c5ac42e2220850f884b2163fd6161b040d8786c2f8e09271254482161a1216f10fd84bc1661623ff89b82c211c7a723b058f0d87d6c4c1133058be38278a460b0c0105ad8a3243eb5350584a885e024a0b1fb1050982bcc3b660aea9082c5e243cc93e058f9682c325c0b2c0506588c2e413a20b5b10588206c2f8e24a89602c596c3ab6081b0b8d8589c144e24a89002cd2a43fa93ff984b289be42b120d15130482d6c3eb6081b0f0d827ec118e08470ec18560c3dfa23990eaf85d7c69722b88937cc30043d621e650ef185e247a723eb91fdc8206c2cb617c7065882ac44d121f510b28825442aa2175f0bc0879bc2c361e1b0fad8249c11e224a90ae8858fc2bde0b850b9187c3418560a2b0f99832cc2e56096b0fb5825b43cda1f6304568764c14253fb9860087fac2f02095105588556c1a360bfb1dd48757a5b7309650eb6826e44db20d190ac1824a453b13eb99b9c8206c16b630b90aad8346c17f634b90eaf4f2e63b261f5305094d2e63ada0835061a82b54695130b98f58832c4156209d119984dce61802165b04fd832c43c4208350eaf4f4e618021eb10bc38211c148e081b0f0d85c6c2cb61f5b058d832c41562165104a8888e611e209d10bc04b0e612a61f249a1cc75b4147608c71eec4a0e61802178705238206c2e36165b051d82c6c15620d190fa085e027bb31d830ac189b641a321d9d14ecc7b742c3931d986008596c14760cb10b1089b6612ca09b9048c4ab6610361e1b0b2d827ec3eb60835130487884196128d9841a830d42b061d830b6e856742c39275986008231c158e081b0f0d87fac16b6095b0efd8de6272b30c010bc38211c148e081b0f0d85c6c2cb609fb0fad82c6c6f31225986008589c124e0b27040d8786c2e36165b04fd8586c19b63799861a85e044c123a9895ccc2d6c6733081b046348e663e5a2f1919a0879b26b330c010be38309c144e081b068d85c6c3fd60bfb0ead8f502753308c105584aa661802095b0efd8f26619621e21041a4d266118e0ac7040d8786c2f0e162704138bec25e331f2d0f5a4dc66185a082d1d8cc7ec43d5a0a12998cc5ac43cca1d8905c487ec26a330aad05094946618ea1d829c8cc32c415621dd119984846614263e198f9985daa5c331e8905d64d8663ada3aa905f14e8661802) (ReplayFast.packedGroup 6 0xcb105588554416ce1e851261892a42f8e1fc704138309c10360a1b0f0d8346c18b6083b0b438761c2a8e16a70bed832ec2c0e1e470f93833ec1276163117118584c3d8629a31ed188c8c2c3a1da31dd182ae411d20bdd046a82f9a77470be30b418254c547923a38f9985cca7b47096505f1826e42d060953103e4a68e12ca1d6d05f18a28c13720d19136c8f7b43dba16e90f548f1043fb2179d0f8a8554c156928a38eb685eb44646161d056e85b74175a098d067a87f5417cd232384b285df442461eb9040a822a43aa609f50fce4848e7bda08a91d1e4b88e3cca1de305f187a4c16a609a31ce187bf4757a1ffd136c8559c14ce0ca50f9c85e243dc22a41064582a2c3e660cb30aa587dac518a35c385098970e3f8a1ee49ce1c25943ada2ec304dc891f41a312ec3909e825943ada0ab90ef2823a43fa6168d05ee8801417cd24c38b138d6b4103617c71f544830e17c617870fc38211c10360a1b0f0d8596c2f8e0a5b0493832c42bc609e319d8858c262870be3177e8f10c2f0e081b0be38e90e2bc609e30f618890e2b461e929e21c25943ada0be30bd68dd94580a366d065882ac42f8e1fc7041387f442aa2081b050d8786c10760bbb0f3d8761c2d4e17db065d82dec3c8e1f27067d87ee460060ab90f5c826e43bca081504548b80c6a06170506748777456061f03183e894f43d252b03841a82f9a660717110ef48f40e3ce616b30b054d40e3ada0be30ad182e8c3d26161d0bbe8e80a5c071d6d0f018b9f474071d6d05f18587419d215c30b8287e742b4609f50ea987a4a600709650eb682f8c2f5a22fd0f4987e942b461dad0f8a85c143fa61f250f6e8e2843ffa161d0674828a412b12efd8b138249c10361e1b0be38211c6cd922fd84b2875b43d860cfd0f168578c476217c70fe38b014765a081b050d82ac42d060bbb0f3d8581c3e4e1551055a8754c3f72165504f2858745cfb1edd056e85c124cfb0c0104b2834543f123add058b85a5c150220bc923ec5a0c3b3a16fd0f544c1f63d8631d4903ec2f8c2f8e1fc706138206c14360d1b05dd8589c2fb60cbb049d821e43d260d19123a8f7b42efa1ea8975ec5e2c14d60cc30bbc4eaf63ffa0bfd0b744caf67c32172a915ec79942ef2178b0fc587ccc1966176b0ea58fb72417b3b3d0bc38206c13f6381505f34ecf66eca2c051d968bb742f8e081b0b13884f24a7b1dad0fe94e4f63fa21e3104ba82032427b318d05f34f8f62ffa0ae8971ec79942b520ca519ee4e8f62caa1f9c951ec7b0c19fa31d4911ec79943bc60a7304b987ccc1366176b0ba58a314142616a50f724df763ada16590aac876742d5133dd8f3282f142d921de91aeec302c2c161f330b5985dac16963edd946287b925dbb3ea912548c1b417cd3add8eb682f8c423a32ad130482d6c3eb60cdb040d8786c2e3608c7042382c9c49520c7d053e85a0a56bb1fff0aff87c5c10be08ff19568c574673a305d13044c5761802096505f185c543c6615330f498589c124e0b27040d8786c2e36165b0b0d8336c61c9305d8fad8336c3c36171b04238db324f3b1787141c8206c63b1339d9e9c8c692473b1fff12ce85b3c157a0b4e92cec7ffc2d7a09bd0f9f4c6763d620cb1055882f442ba216511182823c2553b0c010eb68596c2ab6081b068d87fac127626d9068c8827612d2156912624bc76168a1e450b7749c763c3608469d8ec57dc2f46090e998ec95b4104d231d84b282d142a8a15ce9a8ec7ac417c616c504e28d1d2623b081b0b43484763ada0be3062185ddc655a15e29d0ec55b42bfa0ad305da85764121a201c9a0ec27cc2bd62bd504f84a076130a0ca50f7248076180a175d05514bfb614760b1b1e2249fb62d5a17089df6c25942e2a2f091f0048fb63fa232ec9ef6cebb412c92ded8f32856a4194a0a049cf6c259418c61fa514b6487b63cca0aad04d28eed26ddb09fb1ae48fb9275db0afd05928556265db0965063187e943e0a1f150b1287ee271db17010ed482b6261db0be30bc38211c4762081b0f0d85f1c124e09e30af18268c6fa12d6d841e8d6d26adb0a1b0f2d495b63c360ac69cb6c7f441909296d9a1285e34190a0cd506744b9b63e521df89b36c75b413c63aad0af14a9b619661f6a9936c300415620cb106288d1b617a217809236ce7242b05386d8ff383134132d306d8eb68589c6b5a081b045885f1c13c615e30ae1877d42c3a09dd0fea4d6b63ada16270f138206c143617c7052d8278c2bc616311d56c570c1746161c9956c30042f8e0a27040d85c6c3fd60b5b0ead8982461c920ad860087ac42d221e91045849cb611a217089d96c231c158e081b0f0d8589c104e24a89a96c29dc189a1f769c96c30043ada34b9061a820d418aa0a550b0e85b742b0608c705638206c3c361feb0b138209c2f0224a91016c575c189a08b697e6c9714702937cd85ad8336c1036171b0be382c9c6c313dcd8eb6830d4106a0cd5046a89d642c3a159d0ec14fb3618ea25c519ea4db36164e24a89366c75b4186a0835062a89892459b216105884f336100616829666cf1942cd934cd8fe6859b2499b0b5b11828a336103617d11584483362d621e650ef18fc542cd9274d8400830043d621d6d05f185eb418ea1d830ac187df43dfa161d046a82b7417fa1edd1ac68db443d8a09c50fab825c42e0a0bad043a87b8413de178d152085f4419160a8b0bc087ccc19661f810539822cc496a17109ac6c7ac417c61dcd05e682632631b1eb105b885dc418ea36d09b46c30043d6209650eb682f8c3c720ab90f5c826e42b720d15058a87794102a161515fa87a842b420b710bb882a0418ea17951c0a827ec2bf60bfb1bb28206c14360d1b04cb820ec2a8e16270b038556c189a0cb50ff382e9c3c061f7d067e832c42c3a1e930fe8823543f4608e905ee4afd63d620be31e7a85734179a17cd05388e7d618ea0c010bca8e0542bf60a1b0f4d8581c110e08b50bfa8750416c13cf58f588ce945f6a1f570638831d42f6e0c010bca8e05413f615fb05fd8206c1436))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d6d0fff857fc3d1e17df047f85b3c3e7e15450e9e8e3ee6e0a161c947dc206c147530fb840d879ea41f708010b8087c842e661f330fd94edee1002156d103d85c4458f617010b99822cc2b661f330659876cc2ae60c0b0bc5825ac10161dab0bc88c76c57761eec963dc5ac47e761f61060587ec43e661772903dc29cc3ce61f330b598ecec2c1636ba95ddc55b416da1dc9041e87d0c17d20b790bb187fe418d131bb98ed88aea437723a3105d4faee3e223d030ff44daee107a1fe8935dc34842c720a9b0f0d856ea4577083d0f764f2ee17c615e304f18270c496138bb84b287914415a223a905dc899410013f3b840082c843bd20bc10b884ecee100216b10ab685ccc2ee616ab0b8087ec43dda0b210fb0821a466053e3b84fd82fec10360d1b0ff582d6c2ab6223b93048ff6a78771feb0b0d8206c3c36165b0fad898241961203b9e6d82f8a7fb70c010f58832c415621dd10be8823c418a217809eedc5f1c6b9237d49aedc29cc4bb71fdd1cedc7ccc2d561eec98edccb6c2ad921db8539859cc3e660cb3048587c2c55b717190acc4cb6e3fd21e5d0ef44f36e13a61dd304c64d36e18c61e92926dc5bf418ea375b132d8836e7c02162717adcaa6c7029375b860082af47702352d0bc38211c148e1795040d8786c2e3609fb05038201c16360bd5066a8966a4cb7248b0ec14e96e10361786952dcd3a47c01325b8b9982acc78b71f330b5985cac11e6385b84758a16e518a269b04b64816e100216b10b95832ac3e6609b30b9985dcc12e617010fd882e843e21259b8bc0858d42ac20cb498cdc5ad443371d830b038ba6e14360cc69b4dc33543ba9269b9bc2879b2753734e90be34aa6e103609fa994dc7ccc2ed628c49e4dc5c242b4a0a129a4dc79943e72173904274a26e2d92156e984dc85841915209b91d1829ca7e371d6d05f18570c3d8629809d8dc7ac412ca351b050685fc42be21f149a8dc7ac412ca1df1060487c5262370c8b0f9985c2a7c370cc30abc4b86e17c615e304f18e7243d8609d304238f06e3d261e1b04934d06e3cca17390e9c8773a50370be30ee98274c2f193feb8be38309c10360d1b0ff585e1c4ed533eb8f32855b43bc617830fc18210c3f5e161f0677874bc194a1e8505e2858142af20c4b1975c7ccc2f1522eb8bb987ec279d716b10f328778c156616b30479823ac3f620a130be285a9452d5276b849d88c9276d716b10bb9857cc4fda1fb09eb5c25cc447a09b3051985d2c3dc9296b8f3285ccc15661f330b598552c11d63edc9d35c5bf42d0608c705638206c3c361feb1235c5e1c3c7623249435c20043cca09650ab68778c129e1d851c99827bc7fe628ab055c87ae460e60caf0fe785644194a2e3d05e285b24457a0b210b908c84c2e021e110b9989dcc3e661f1d0ac98baf2515739cb15958dcac2b062f2b863a8327a6e570ac70f0d877ec6d952b2b92d98f0ac7d95232b8ab68df742dfa1da10f2c87c44159216a90539879cc3c3a1f330b5985aac2c161eed0fd4877a27857178704238206c3c36169b05ed8281c2f8e08070af18570c2bea1df50b548f72c479716fd0f2c4f72e16c21635055a8580c116939cb9d0585b04419626cb1f65ce7246f660c269b65ce054193d26cb8eb685e1c3f0e081b050d8596c2f8e0bc704588278c2fa20add04b14832e10021e650ab68de2c2f0e1f87040d8286c2cb617c704dd82f1c116209e3144587d442fa20a2306578258c194a15a9042e8241418960a4b0f99832cc181608b30f5585c043dda172105e4877a26f173e8b0fe78e62c2dfa168306638286c2fb60cbb0b5487962731715c3047e8578c663a16829f45c7994178a3f0b040d87aec51160caf190987ed4193e15831245ce054711726c505634a22e18020a390610830e27e170c010b2d87c1c118e17c7045885a0c2b063ea90410878d43f6a15350bfa8c84c12ea0caf0583828e4143609ba9d05c30042f021feb060d82c6c10360a1b0b8d8596c2f8e0a5b0523892ca7fe70c010f32875b43e021f8104a889acc60e6217304be87df47ee63773064c82f1479e6081b0bc38587451e615830fda8c84c69e60cae9e79c7c6c17b633529a79c266c3d761fe1051c4a3ce2ffa0caf043a8c84a7ee71da113b98ddce2dfa1fce93b9c20042d9230410b8587c2c3e660cb30b998282c2e020b210bd4877a242e71d6d0b418eecc13da15c30af185f1c1036099b041d87aec2e8e0ae90ff0820e41005307384b2834541562155b1bd9c346c622a0c9e9dd9c30042d062eb30fe7896cc2ab20b410f2c496ce11760cbb040d8286c2f0e1fc71ce44bace3cca0bc5145949ace118e0ac7040d8786c18b6178704ad8209c49673ea90b18822c251671d6d0b418760c3f6a3213065785ff42c3a1f87050d8566c187609bb0ff082ba41071393384b2875b455260d1514a9825445da6366d0be387f1c104e0a27040d8286c3c36171b0f3d8341c113617db044382b1c3ab608b10fe8825d47aa621d30b418a74c2c3a0ba30f6e85c1253a715c304aa8e4f243a716fd0fbe8cd4a5da7178706238206c1a361f1b0b2d82f6c11761f07046385f1c2e0e08b10af187f442b8609751ea98ad4c2dfa335295a9c556466a70ca90f2a82b027aa70c010ba085fd43a6a17350ec14a54e180237930bc387e1c148e081b050d85c6c2cb609fb0be3825ec163615e30bc082f4411620b050efa824843faa0c9e9bc9c30043ada366d0be38209c10361e1b0ff5879ec2e8e0ac70bc082f443e0a0b050aee82da42c3a1f7d1e664aa4e180230931b3685f1c144e081b0b8d87fac3ab62b129849c30042f0e0a47040d85c6c2cb60b1b1589c32c415620bd11a824f44e4cfa25130b4b884724a2737e3058b8dbb4702a173e9089c302c14161f3306598262c3f162a138bdc855e2642708010f32832945c7a0b210b908a0542e0228c50b998ff8e3dca2fe38f998552a6fc70c010f588799412ca1d6d05f18ce743d4209a10ad082b9c142e0d17054b82204150208710f388c50c3ece20c31bb28b014765a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x319f8555876cc3e953e9f8400855b42a921de9047b4ea7e3e6a0cb5049682d82453f081b05034f27e3ffa17fd0f49858744e3a0926944fc75b4118e0ac7040d8786c2f0e1dfb0b0e823543ba9331f90cd832d2463f1e1b06434f47e12ca1ffd063285a0c3e2a16c7068d82bea423f1635055a4f87e164a1e92970fc58b42cd9361f867e8f06a4c3f396f16b78f07c3fee1f1f13374f07e5fde0965055c834542c2a15670b5785bdc4cce1eae97f7c300412ca1d6d05f18f3bc4cde1e9504ca8777c147e08770b5782d7c4ade1fd5063a8245413f61dfb040d8786c2c4e0ac719b74f3be17c616f7054782e3c2c1e3815063a827ec3bf6081b0f0d8589c158e3e0119b7c560c3b061ffd1d204b5be3ebe090f1337495be5e0e0b5e9cb7c30043d6216910f488765c3dae39151453499be3cca09650eb682f8c5dce0be70b9f832fc127e1eaf0ab78327c117e0c77055c82e14629e37051df68b8bc182a09e512668bc245e4a165b0f2d8256c10360a1b0f0d87fec3d360b7b0b038221c2b8e0cfb05638db442c6a352f0b4187ff42ffa1e930b0e878b42f861725059285954141a0ab504a882d826a5f0be30b7e87df412a61e350f928308c76352e2f8600825943ada22cf0fbe833f42c3a17fd1ce78206c2cb61f0704638271c2e4e2f250ac18308c3eb624cd0f1a854d43c360be505068586c48ae35049ce7c259417c60b5b0b13898245e4a1e9304ad831943c360cfb0f8a48b3e3ada274f040d82d6c2c4e2f250f2d8256c14361e1b0f9382b1c641d274f8eb68596c118e1727179285a0c19b617fd0b8d85874164e259698a7c300412ca1e15048a857943fca1545062282d3c17de3fb71cfb87744781e3d8f0bc38211c148e081b0f0d85c6c2cb60adb0fad82c6c6bce17809ec7c30043ada310f0bc087954561e16830bfe85874591e081b0b2d82b6c2e4e35e719238965a791f171b05934b23e3d620b5b0ffd8589c11e2163512cb824b412c20ca7055a8346c120d2b0f84638331c158e081b050d8786c16b616db04ad8d79a621f1d6d0ff58586c10361e1b046385c9c124e320f8b418883e4b2e2f809e07c799412fa16fd051785b24178a37f70b9085e8443b61f109bfbc5ac43cca27730fd08edec2c2220bb10b28a5ac154a1fb09cfbc30043ada2b770bc082544514e165b0f2d8256c10360a1b0f0d85e1c2c4e089b0bed87c9c158e36d112cb858742ffa16830b7e82cd466a52b778f58875b417c61feb060d8586c1636081b050d8786c2e36165b046385c9c3d4e1f5b04938291c2e6225970b0e859442ffa08f10b41833f4410e1e929fdbc200418021eb10ab682f8c2d821f010be88a4dc2f0e1f8704238206c14361e1b0b2d8281c2e4e15db0fad8201c124e17310b28823c42c1217e114d487a4c13260cfd0f168754c2c6a3ceb0efa882ec2e020ab50ae4876843e223ebb0539820f44bb52937840087ac42ada1d6d10cb8206c2cb60bdb045d8281c2c8e08c70b9385cc42b221651122b823c42c1217e11a0b858743c3a16550fbe8965c2d061e27069387bf43ffa0a1b068d8326c2bb61e8705e38301c13121e630b1a85cb44aae15551dab882ec2e02205b0ae4859b43f9a0ab50ed087c446bb63eba9dabc22cc15660cb30b598572c2d960a350f5a4955e3cca0d2105c682f6415ea1f9d0564822a4465620bb0b998f3ac3e660b430fe285e2c2ef124578eb685d6c11b60cdb050d8346c2e3609bb0f9d82c9c4b2e161d0bfe8a22c2d0616fd0f8c4965e17c61f7d0b4187ff473a921978f58875b417c60b5b04ed87fec2c4e3917047885944125a28a70f2d8256c14361e1b0b6d8221c158e0a091b6882cd4126a1683050687ff42ffa1e930be185872722f1d6d05f1858242fc229a90f49858d413260cfd0f168f3ac417624170b0e8d05e2daa3c46920bc5f0c2caa1d5304538329c3c360d1b0fed8251c2d7609070fce82ad41152085911954d79e3d62095114538774411e209611f73c24b414112ee78f58825947ece0b71058b85a5c3fce15671c0a82ae413f6081b0bc38589c7c023ecc9fb3c259462ce31271d338d4b43b7e169f1c0a831d46dda09fb048a8e59e1036178712e24c59e12ca0ab9068a85854195e2667920a826da74cf0c010f588259417c63127191387b14138a15c50f2f825c42e260caf0bdb8e05418ea09fb05fd8206c1a361feb04cd820ec3d761e7b0b438761c2f0e1dc70aad89c9c2f0209511f938d29c1562171513928e29a694f09650aa28e29e3fc23f469453c259411621e150b984fc9e12ca0c450fe8822c24e4f09650bd6833542fa2288b0bfe82eb42f1a1e63062282da4160931278eb682f8c18fa0a7d1c0a831d43bf6256d0f414c89e18021d6d05f188d1c538e0c4305218590c702a179504fd857ec7c76081b050d87fac2d0e088704068254412621781066a82e32538f0c01063a8cb1c67aa0c35041a8291c10aa0cd51ac24cb1e6e8e09649163c7ac43ada0c39051c857743fc216890ee885e32418f1f19061c4fd1e10723e3d1a794dd1e13f63e3b040d824542f0e3ecc91a3c5ddc6a8d3d4784b2855147c753547863a8951e702a394784fd8206c2f0e16271f00897125c8f0c75061a4d91e14261d5305568d332548f2609185c4c91e164e171b066d4f11e2ed217fd135d4d11e193e31869223c55b43bc60ce10b88829cc3e6609cb0b5585dac3dda0a130baa82ab413fa0bb496c3c20043e221ec105884e61e3ffe33fb0f9f4c61e12ca1d6d05f387b5c16be160f0b9f832fc169e093d0aa287cf471f534878fff859fc119e1ebd0e9f4c21e15fa1e929043c26b468493f078faf8bc1e18021eb10eb687a54132a15e70fea827ec17f6081b068d82d6c2ab626091c8c4841e3fd6161b040d8786c2cb61f5b17924a81e3cd2161c9903c25941476093b17a28206c1a360c490ff582d6c2ab63fda9ffdc2eec3cf637fb8fdc82c124ff70b051dfdcc3ec2cb52bfb8fb087ec267f71fff0f8b824dc10be167f0b67832f45df529fb8fff85adc18ee1ebd0ebb4bbee12ca) (ReplayFast.packedGroup 6 0x81b050d8786c1a36171b043d8281c118e097b0b0d85eec108e0c07066d87a0c2c6a1f35065a824b42dea1ef50ab0823c43bf21ef90bc082ca410f2161d041887da415ba0c84b0f0c7ac417c672e125709ab842b9a0bcd0be685dbc2f2a15510fa699982d5c362e1367052b863e9a3126b970c2bbc3e9a6a60b170c25942e2a260915cc98402d9c31f4d2d30533862e6620bb102d553863f1a50e105778795c2ede1f6f0adb9c38680c25a60a870c30043d62096534b085a443d2209910eb8858dc2e6e1d97101685e549ac21f310b8a98404198e289f050d82ca418f60af8a6b0c596c12b65561840d8786c2c4e0ac72cb0cf804c2016961989387ac417c6406128309a984b4c215cd05e685f342f2a15513330c7cd42fea231f0f0356986c8c25460b530c75b417c60c430b218790c2f2a1551040687be4150e171b0b3d551867c025860b230c249c3c362a99112c56186c2020ac70f0d9c18655322758a830c79dc2eee24daa030c25942e2a5fa1924598402df430b29041187e72ef437ba12bd0c25942ade1e45063b5ee86c9820c9f05f3825942c1e0b5f0f6b85bf4db4216250ab75b68612ca173f2e5082f94197e1d3f0ab7831dc3ada0be313048f2fc16b608db066d8206c1a36171b045d8231c2e4e1f3b059385a0caa021e930ffe82ff41132161d059487962b9430cbf0e9f855bcd6420c76aa50c231c198e16c7040d8286c1a360b5b0b1387c9c15f655010f8a87a4c14ca57210eb0823c2ae433d1f31608286c16760cbb10ff5ac863d6209650aa892484f442162705938206c2e36165b056d87dec19b64f810f8a823c415120b30a490c7ac412ca62c138108286c2d06175b0b6d85b1c9f020d1b047882beca9817a2185f19c8843d256a218e9c928863dc21710b910c30043f864bc12a809e7042e4e1f270553834a410360a1b0b8d85e0416b61e5b0f6d98102e0431d6d05f198b0417a60bfd050d8f2fc2c3a0c7b05948bafacf8316b10ef185ec43b6217e320a052f063d6209650ff58586c1236081b0f0d8346c10f61f7b0b9387d6c3f767ac0bce0c77e412ca087b063d829ec10360a1b0f0d874ec11f60cc7055d87c542d061e590bec82262f5831ef9195a87c5410f20d2d0bd2823c2c583096505f1823ec198e1f1505e985a0ae98308f12a60c29943e2964c184b2828542e2a1d33049985cfc2dfa4641064f82f8c16be160f065f874fc3dae156f0f498589c124e0b27040d8786c2e36165b056d822ec2c360cdb26a05b5062aa20ab0a6a0d690492820c76aaa0c21d4a6021f10a2a0c30043ada1e950aca832d292830c010eac85584c0821780a0a0ce2d43a961f4b0659876cc16560aab0b16825b28c831eb105b89de02b4830c9f065f855bc18020d293cc08206c2cb60adb0e9f8f804124e0b270f0d85c6c2c360cdb0bc09810418ed70418478875447dcd60418f58855449f02730104785be062b5a0988a7c0c75847dcd7781860087ac43d4209a10bb885a5cd70315591f008d3a411755381860087ac42d2209910eb885cdc3cae3e01057c8589c1036087abcc0c589c3a7e3e00b4c0c25944c123a6b068c858ec3c764501050d8786c19760cfb0f2c85f643e2946818ae887c12f5035301058856a0618021d6d05f1828a47102161d0bc387e1c108e0c471d358206c14361e1b068d8596c14761f7b0aed825ec2ef61f470fad87eec4db23a011304830842c420b3104018c68417a61dd304c452c06a6021710b980c2744166153018539825cc3e6609b30bb9832ac5c8a1e6cba80c28ec1a3155018f168cad2ca033207068c514061476163b040d8286c3a760cbb044c87962c20316fd128c5040618ea7e018bca85bf463356e0185d087ec29c0316b1057882182ac03156d0ef185e0c3f061f62ad00c5b843f616a01861689b02940352010b0e5c8061a521d58a900c5e1c108e081b0f0d8231c124e3e0104c15d00612ca0bbb0f3d83214150a1f850fdc5a0061a5215610eac5c00612ca1d6d04638331c10360a1b05dd85e1c18f6161d05948208c56bd3dff8e9d87aec3e320a3892ffc7ac412ca08490524823c243ff08990aac4fbfe12ca1d9b0bcd8206c1a361627057d8adfa45ff0bbb0f3d87ee42e0934ff8f3282ce42d9231da947fc23c42e4a1e92907fc7ffc2b9216c90bc882df4145a085295bfcf8043e29337f8f9985aaa46ff17b904bc4f5fe3cca17850b5b4d5fe16860a1292bfc25943c4a1d510efc4c5fe1962326d15a04f9fe13fa0ad2973fc7cb43aaa0d0c933fc596c3eb6092705988f8043d2615d10fd2823c43c4a3cbe943fc5e1c148e081b0b8d8bfb25f7f252117104defe3fd6161b058d8206c3c36171b04638249c148e238092dfc5d4c3bf939bf8b588778c2ee6176b1d8c4fafe3ffa1fd2975fc208c3bf136bf947d87faa4d7f1f330b59829cc2e5608f31b424f2fe12ca178704238206c3c361f7b0fad882fe4c121f149f9fcd0fc3cf52f3f96ef879926e7f1f390f3249cfe74b6161c9d9fc23cc3f612b3f84b282d142bc5233f84b282f8c168a3fd09a9fc79942c661f769c9fc75b42c4e0927040d8786c118e084717c08560a747f24470b804a8fe133a161c991fc25b43cda16ad14124b0fe2e56166c9a1fc206c2f8d243f9eef855e2707f0c0b05d58c76c187a1fe89fefc5d5410d21fc09befc26b43ffa2da49defc7bb4187a16ab0f9982eaa7bbf0cb30fc54b77e178a1d989aefc26b411e125df8ee48877c3bd20bf90bdc4877e2ada1dc90abc834743fd126df840085ac43bc60a1314b585dac15d617010f99876cc14e60af315fd85c427ebf156d18dd87fa26ebf17190ecc49d7e174a08651eaf4ad7e2bf21df90fc2821e27abf08f1043c875443df1255f843c8218c3fa5295f867085c0262bf08010ab6875247d3d2e5f8ab685fa43bd2171d0fe44a97e3ada0bf50bfa826742aa20c229a2fc2f8c3ca6165305fa4a17e3cca0b430fe28214a7f3f1e650f9c87d3a6f3f17010ae4877a2773f1dc90f764ae7e2d621e650ef187d14118a095f0b19859b43dca)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x41c90ba68a114e392158305e997f22ac5308010ab6875b417c6162704938206c3c3608c70be38211c2b061d830f7e8274c3ffa0bfd0b0e87874133a1eed2bf885b8c3cba1ec9043785c0413c215d8afe4c25943ada41c90ba690b24e392158305fe8b86c2f8e1fc704138206c14361e1b05dd85e1c18f60b7b067d821e47e36161d0f8a878743e4a52492bf85c7264d623b2d1a4c9480283935ac93f64c7d343eed5ec98ab6856a45c7a1de905dc85c742c0a0a5d0f7656b26491636d12564cbd6c2f0d72c98ae785d347a2616b6a164c568c13c617c718e88209a99931d6d0b138249c10361e1b04638211c6cc21d82a464c20042d620ca10b5085e62819373490f275fd262ada176b047587ccc2d660c0b04d59b9242fd21fe904b382ea45c69734984738e2d4dc9243498b5982d2afa930d230f96855b43bc61d930aa19c822ca9308752580515263fd209c924a456526135a0a311cf6525261002156d0ff485fa43d920ba90ed495122dc930ab30b05826ac3fd209c93c24519262ada1de30abe8564c3dda0b230bb15492610020c01056487b2413f2170105a885b042f015449a28487bb2c8931ffd061c511266bba1e64bc24c55b4ca121eecb424c2ab415a548498f768284c135616b30475501262d621e650b9582aac3e661db30bb987d2c456a1fb0bdc4c21d43cd95b899ab6831ead7131e650ef18284c3b4a0c250f7250e263cca1de30509876944b854d899f0093c22eb130a610ef085e02cb131627040d8596c7e422820b4c4c2d6c67321f5b066d8786c2e360847059393c22dd133cbf1dc09ca244c120b5b066d8206c2e3608c72544c2c9c6da1728984b28f2fc3e2a3b810fbd82bec10360d1b0b1385b1c6da164898f5882d6c56827400ac44c7f443a9a740106428206c12f6165b050d8306c2eb638baa784cee046da177098e9d87aec418d67098ff582c6c1036171b04638291c77021d82a984c55b418161e0b0f99826cc2d560b6b2b0087bb2aa130c25050959426d2120800a284c76ac2e021db30ad95a4263fd217e90f64821a42e0161098ab68567c18be38b50aa582d2c3e6616b30b558582c3ad61eed0bf482d7411c57209853687bb466fe172aa104c55b43ffe3bdeae04c2a2c3db16c098b588799411660ab3065985acc151608f30fd882b843d4a15d8a804d28043ad960098b58879942ee60c8b0fd887a9415c209d8abf8c7ffc707d67f18fac82e628fe317330ad987ccc3b660c0b0ed599bc2a7e31fa50f4958fc6180209650eb687ae42c4a7af10ba4823243e1e0a8f05c79e4c43cb169f18eb682f8c18861e430f7c587c6180208c706638206c14361feb065d9a0042f0166f18f3287ce47ebd7af1b57892b842aed6af18600875b4d6621da10f30855843ac27f313c7882654147e17d504fd955843bf578f1860087ac412ca1d6d05f19f9c43c2a09150af287914c20208c7066382b1c10360a1b0f0d87fac16b609db0ec385e1c3c8e1dfb37d09e5c4148616430b9b85e0411e26e5130b85e5c63ada161d0ecb830042f020ad50bea585c617c60d1337085f9c6dce272e10bbb5b9c63d62096505f193584bd6208c7066382b1c2d8e081b050d8786c1a360b5b05dd87fec2c4e16a7063d8581c3e4e1dfb0eed8f804aa021e9337d8823c4702a0a65290882224f7216fb1860087ac43cca17ad054885a443d22099104d385d5c2fae0a37059b859c415f21ef90bc4820a417860c57045b87ce42c6654e128d8879243e9a08b0a8d8cf47c2cae08750f709ea02bd630c010f58825943ada61010f4185c547c02162704938349c10361e1b068d821ec13f60a0704238301c2c6a1f35205885a44132253810f7c82ca42dea50b18b0e85b743ba940b1a9088e052fe631eb105f1857342f9a1f350b038286c2bf638150fa6879dad6631eb104b282f8caa6215cd0feb85b7c3afe7e01048a98784f4a15531ac189c8c42e6e6130bc98c22ec1976081b050d8589c198e5960b098de8c410360a070463832d4c2023e010693858d41a360c06bd18c7fec2c4e3e010b1a8cc7ae4630c0104b298744ffa2091530808231c198e081b050d87fac197672010bc0560c618021d6d0aca828fc8a82331f152d8281affa30c0125e8875641a5217810ff58586c10361e1b05038201c8c214bd18600875b417c608bb065d82aec10360a1b0f0d87fac2c4e0cc7053d85e04c2020b5106948f80418861df8b0e8c3004130256d13b6890b44982220dabb68d8b4412c956d184b2875b417c60c4305218590c3c860d132e6898b46122a42d1b0808c294663d5cd184b299344c20217e50b8a98342c9a30cc705638286c3c360c7b0b03877ec86a21ef8b068d95443df21d512ea89b944a6a2081b04ed87fec3b0e4e1123088581c143615fb0bea54d4613f60a0721a8ce0543dea16b4aea8c7ac4e2a208f11c0a8aa6c16b56551843d829ec10361e1b0ffd8781c8c2171518f58875443dea08f10b5a88a7c16b56e518f26833541862381505c68c47413f57a5184b2879dcc722171505f298404118e0cc705638206c14361e1b05ad82eec3ff616270b53831ec2c0e1f270efd87ac417c6179523088758411e238150444856dcaa021e933dc8dc8443dea16f5380087be417fa255eb1c8c300412ca7a110bca9dc44c20237bf04638331c158e16c7040d8286c3c360d1b05ad874ec1a0e17870b138216c2fb60cbb0443878ec3bf60afb0f8a88c94b92215612a4885e0412ea1e4d1b4d5724617c641012b90878b43d2554918f588259417c615610eb085d4411e20a65043287a4c11321e2d0f2c830342f8616a8bb88c30043d6209650bf2824cc7c0216270f138249c1a4e0b27040d8286c3c360d1b0b8d827ec140e15db05c38586c180e0cdb1c0a879348c2215610eb085e0411e26e118bea93846180217ad0f1082884df0146118b1a832d2f4235211106d97e82d42309fb1c0a528463ac20a08b908c58d43e6952118f588259417c61795260895284c2014c11860087ac412ca1d6d0bf28f8042c4e1e2704938349c164e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9e2bd82d17e4e392158311c08ea6c5c355305862e85b62c60b156d04e487fa4123a1d98b682d8fc414dd4d058f6485e842b315505b4c49f0143b361f9b040d85c6c2f0e16270f638db42c20b1da90b80504163fd6161b058d8206c3c36171b04638249c148e36d0bd02c231c158e081b0f0d85e1cc0095205972f827243bd142058bd087e62f80b0c010f58897fc658a0c9104489d62411e14405b71c8d0e4103616271b6882b1c3c3660058f1d900164db25da9068c57fe618021f95049495de42fa957f98600882743ad947f9b0809efe618021d6d046382b1c10361e1b0ff585e1c3bf60c35041a87e5410aa161d056a85e028bf37b7905f15e7e619fa2d30acfcc760c118e0ac71a4c8206c3c3652010b138209cd0f16ef9b70085c029df31f110bd087e844dbd66f98f998312a8df348f90eb65ebe63ada1feb058d99c241036171b046385f1c148e15830af1943e413c574f98eb68578c13c676790efd8786c158e48f98ac18760ca1f30add151f583e618020cc13fbcc794415f15f79860089b641a3216292bbcc24842f01677985f19d5e4f6f3178704238206c3c3608c70be38249c86f315830ec18578c13c6165316985d5e63ada6079040d8589c82f2082706138786c1a360ac705fd8a36282f315e304f18bec4ecf2388b0ac15d9e63ada0c352bdc820d28cf34c7906005e9e61802178704238ab6472b172798600981e410360b5b0b1389824d0f24c7986138289c6b320d1b0b8d82fec3ab63c98b43cc75b417c615e323dc8278ac0f31d6d04fd85f1c186a08350af18278caf730b9d04ee858728f731dc304e18bca2b77309650fff855d4ab7209370b3f877fc2e9a75b90fff8ad743aed75b985a2875daab7341b904f38335c2e3e0cdf0b1f85d3412ca475905a287eda83735ab90ba287a7c12be4eb98ba690364f5720964b35cc29743cba1604bd5cc2d14176d5ab984b2962e41a2e0a3705cf821fc2dfe174d23ac82d1412ed4cb9840085fa43fd217a90ae485c02f1731f330645562e612ca6f39054882d5c17ae1f370ba68565cbe730b451e895bce6f9b27c3904cb87a5c2abe177f045b85e3c17fe28c514b587dac11d60cb30b59828ac3f961e753f649a4e4f27220bb0ae75e4e612ca15450fbb5a4e68c721f76a49cc3004147609fb048c830d4106a09211b625b8e63fd60b1b040d85c6c148e3438a31ccdc146dda60191366820d478760bbf0aaa87d447c097c398ba6940e42c2e1fd72dcc8560ce0722f5b3c1cc7fac2f0e39c914d298062e0734e9904b2540e6100216b131ec82284154216a104d38339c112e5b99146285dac3ed61f33065985c2c15167398b1ecc2594abb216e70fab96e64a6d20b450bdb55766180251d938e48560c5c366859054085a048eb151d984b282d143a8a094505bb820042ada28c514b585dac3e66178b053590b642a920b490bb68f86c3ded42d9905d85adaf9b31eb104b2963642ae21d71045b85d3481b20b450ecb56366eab20a970b2f855fc17fe174d33ac50366e3921583170d85f1c103617870b138db42ceb36d5923acca114e3921583170d85f1c184e081b068d85bec2f0e0bfb22f45b56612ca0b4505bb5d5663d6228c522248a5ac2ed61f6b0475833ac15d61f33065985acc13661db3053985c2c15160a2b0fe5826ac16160af30f3a9de6416e2177104cb85d34f0b271c90ac18b86c2f8e081b0bc38589c6319785984b282d14174d68598eb685f1c184e081b068d85bec2f0e0bfb041a89b34b1d17799840085ac483320ca1055082442b73308c7040d87facb331739985f18560c3b061efd04be82764919209670b3387ff415fa08fd1c9f87a4ab33308c705638206c3c3651998bc3877ecc031419984b298c64ed32177f274cc2d143ced769984b296c642abe178f0fbb87914188a1f4d118e85bbc123e4f1935088206c2f0e6019224c877ec4ada1d82a24cd806413f61dfb040d8786c2c4e0ac70ac188e0478820b2f171e821ba9e3367091bdf825f4165e16c9171e8dd7ab633096505a285d342f6e5319a5648bf32c6330c010f588259417c659e90b0490fa49032178705238206c2e360a3b0fbd827ec118e17c7058d8560cf032174d170d8578c2d8a1ec504e28571417ee0c710b8982f0c3e2a166f0bdb85924186a0a550efa8a1ac2f0226cb04b482462f033155f3f648dc143eed4819a00c8557cfd922fccb00ccfb14180140198ba694fa4158e71c90f0d8209c13c6366d1f548288c13de169f0468832b42e1953e98ac19f5a43b0543e985f182c4c2efe174d34748560c3b0679e93eb4517a6c9d21d6cbcf4d9ba4180159e9860085ac417c61fb10678923a41626177f0ba69a3a42b061d833eb499ba62f0e0a47040d85c6c2cb609fb0be382c6c2bc61e77061a820d414aa1df50bc087884116164e9841a8d2e4604a58e98b6e82752d1d37f690eb6523a63ada6c6922b485d34a6d27f69846382b1c10361e1b0bc38771c3bf608271f548d9b413c6096304ee820d2a6d315830ec192b24fad339c906138346c17f61d6d0bca87df4a161456985f18557c2f1e72690ec1825f482d2361f0423505a69e121627040d8d0e4e592156d26649840410ba0b2f0f76827243f421f98b934c231c158e081b0f0d82d6cfb526b28b634c7ac412ca0be30b898584c995276a92ad48231c198e0ac70b638206c14361e1b068d87fac16b6178705bd878ec15f608f11192824641a320a652ed487c943e2a7da9930487ddabb530c010eb6858a43c522144aad4c560c3dfa1ffd0437946a42c4e081b30d48d0e2a3534f0930d4c5e1c10360a3b048c826a43dc215d8bb54c75b42e9a71c90ac18760c17fa2e1b0be38309c10360d1b0bc382fec2c3a159d061a532a612ca315f396493ca417ca0c15379485d34e3921583170d85f1c103617870b1393c22de536e891a9f53ca692520b19399482cbcc2020ac70f0d9aca63eee1f4d38305cca62e9a71c90ac187bf43ffa2e1b0be38206c2f0e162711c090b243b9e0bcf0ad485b6292530be3064c9b924ac52) (ReplayFast.packedGroup 6 0x1e930ed1831943fa63dff1445826b43fc146359107875b2f46b0c010eb6824641a321e690b3489312c46b08010b5885ccc2ee66ef8b61ac211c3c361f5b130489e72c86b26091289510d63bc6096d0f36820b46a31483584b28778c13260b251b23500d654da0a4abfeada554dfa95fd5866a85e02dfab55d5346a90362efab1eb105f18f44c2d8a1ec504e28571417ee171f04cf82e7c2cbe0c7104b885c4c6a3a247514355575617c616930589874fc180209650eb696e642b067839040d827ec2f8e6079061a820d42bc609e30fc38311c14aa16dd05e18286c1a36178104bd87d1c178e1fbb04908788419aa080304b187ee4174a0b04b46ac7ac417c61ec504e285c4c18021d6d064f9e554a7d215830bc387e1c10360a1b04fd85f1c12f60bc7061a820d413c60a550b6e85e0419aa09210f1097952caab1d8b04258a84af2ab71c92ccc8327ad2ab1feb058d8206c2e3608c70be38291c48d95e5585828258adcab2c3905f15395618021eb104c88765c48ea1e56bd2ac7ac417c615cd05e685dbc178643a4b12ac25943d727b04be2ac30043ada1e9504ca825bc3baa0bc305fd8b1d42bc558558ef4833641221485585e18578c40ea09f8b02ac2594168a6dc4bfcacc3ec2e095f958b8d875eadf2b09ab0eb59ee52ef2b09650b2487d34d72a0c90bdcadea1419c55b95951a98062d72b1d9b05cd8206c3c361feb28cc50e56180234890f585765615626d95adc482be29b2b1e650ef182c642eb21ee505e282e4c158569958ab68778c2d56176b398a586563f42085104f85fa5613567a8537245ba5610024dc539b295a563f4209110470823649a0a1700b54ac5544cac94a958400855b4156609ab0b8085f243dd95c95a68a87992d92b339904c1532562ada1de30bb9823cc15e61f330b59876cc12d609ab05758238c19c67f1585a192c52be2b0965067e9e3929e2b081b051d82462ae2b7a15220259c563d6209650f8a87c143c4a2b40a58ac7d0ce62b0a130b1187bb2c62b1e650eb5964542d660b89145253456194a57e529f2875ac663216b31452564562d621e6504b5875ac3e6616b30bb982d2c66323148b70ac33043d514e15860082584165a0a0904608847af42b1d6d049e87cf42c394a158bc38211c148e081b0f0d85c6c3b361f5b260ac2c6cf809741584b282854d70164158ef18302c3c161f3304d985dac16d60ce304718248c16460a130aa194c229fcb0965247282f8aafcb156d0ef18338c11c61f4305a18248c16464848a9f2c55b42ee608f30f9985acc12d609ab06718238c3e860b230f765e79617521eecacf2c2d743dd969e58ae88262293cb1eb104b282f8c13ca17a50fd2823c416b60cdb040d85c6c10f60b270b7c8270c3d256ae58fb48321295cb16b12e728778aa5cb16b10bb9857cc2e121fb0ae72c22b4195a2504a672c20042e660c8b0b80876a43db178e5849295402b1cb09a50b8c5a396178a1ee4a472c54cc3c661e92a872c25943e2a1ef90682821e2becb16b10f048242416124965053659d963d620b5b05dd879ec11e21fb923405cd962d621e650b55826ac3e6616b30aa5823cc629175658ab085ca415816565930482cc28acb0a21053085e02b2cb66f906055a596820a5d24a4b2c5ac43cca1de30fd6830b4105a3c9b0fd85b9963f624e658484878243f8156659c1287992cccb16b10f328778c1426162d046987bc43dc95265840085ac488ca1f330b9985dcc2e021fb1067085ab45e6944658b58821cc14e62d250b8882acc2dc216b31d9f501962bc646f904f157e962e660ab30f9985acc2e5608eb04b69ee96f54a1e6cadd2c25b43cda16b10ef1822b4195a3384a1d2c578c3fea1fc7050d8221a9b4b16c9179f5d6962d621733055987ccc2d660a73047987c444b0a1710a8d2c231c158e081b0f0d8589c104e0b4d1b0c5da962d621f110b8882e84b4017aa58b588dc643bc56aa58b588778c2d9a1ecd063658a9614e6329b29805f2962d621e6504b28778c2f6217450fa282314198a0ac505738755c2eae1df7068f87a7c2b3e1d9f062f8297c3b6217e3309285a142f0a1d8504af82edc14de0b333e92831d4113d7d25b8928227aba4b09650b24996245f7e36d10bc38211c10361e1b0ecd87d6cf809712586669e9e4e4f1612584b2855b4d38a4dc504af82cccfb8a0ab90f5c822bc2f9e74250b99822cc3e660cb3060585c2c15166305210487974a6097425843a95f12a84b08010ab68552c3a960b4b0f99832cc2d660c8b0f858582c9a0a63050b80908243b525304abe2c2004e78a1701268285e843e1626610f885cf163b5208e10b888c26c15b17dc5844f831d49d716dc5866699de29b8b1e650b199ea143dca2fe30b555e7163e9a0c34ace2ce59c13f569c58f32825942ada77852c228257c1666089f063a96514d98a17330ad987ccc3b660c0b0aa5876ac2fd21ee50f7682ea4115e0ab92ddc5b3163cca4b4535a287fa42fd248c50b5587ccc2a967244a462c20042ada1d6d0f769e12410ba08690be785c042dfa61010ae49b414118e1f95139f5ad16b48a1e64a5a2c200412ca0ab90f5c822bc2f9e6e490b598222c2d164d050b80876a411c20ad8aca2c21d4f70a66450b9987ccc10e60a73060585c2c3fd2630505e4821843e2166458f32949143fd25a458b0585acc16967245addc87b92a48b080104b287724179209c9053785c042f9e16250b6085bf4c3e26100ac22c79942c661ee50aa582d2c3e6616b30b558582c3ad65a851faf5de163f1a089f063a966128f0b0c75206c5ee1610020965055c87ae4115e17cf3724915242d660c0b0f398222c3e661711268285cccf30b08e10b805661612ca0bb72f428257c16660b4533bc9e9e46d195e858f32825942c665285206485f3c3d7270e0bd42cb5b42ad95a858ab698424153a0ce2b942d9ae42ad952858f32825942ada16330f7282edc2a961d4b05a587914188a1f33065985acc14de1eef0b9985aac3f16160b10ef8d6d499714f058f3287b94633e096cb382c5e8c7bb6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e6d191f859043c820ba1069587cb42c5a093f2b768764c3f2617790ab787914fdda0abf0599951d4f0e97eed9faf8d11cef416eed8b558f16c135576ed8eb489b62addb154d049f59bb63a9a29c6a376c799414e6154b2bf8922b4122172ed84b2856e4f1da0964a176c5b84ca917ced84b282f8c6a360b2d29f85d3b6100217010430876a4cad978edabb685f94142a09150b8a8f8047dfe092705938786c2e36161b066d96f32aedb41052a8259db62ada1de30b9982acc2b661f330b59876cc12d608eb0ed59ea1419c608e30ba18750ce629656d8ef482b642d320a992fba8244292db0875287a5c5b612ca1f8d0ecb879dc2f6e25470f1c82c541372626d0b5b599b612ca09151f008589c124e081b0f0d8586c9271626d8f74971b284db20bb104d82c42b8db746d0bdb879dca631746d84b2834543bca08150b0a856e415721eb90bdb879dc95923bd4a036d60b4fd297fad9c0a82594b38a161520d65deb62e661eb314b587ccc13660c0b0bc595fc4171625dea9d6d76b4180163ada7848560c3ffa53ccaed6c20d4186a0cd51ae25d6b6aa5a482d2e569cab42d6652acacd6c57ec1436160704438571cc35b2a5f0f9a506b613f63a5b1bb257ab62d221e910f9853ab6995a16b0bb56c55b43bc60bbd0bde821f48a595aad8b5b94ab43eed4aad8fa68e052e55b08f31f4254ab63cca1785217a50ab612ca1545050c572b612d629850eb5532b614e609730f99826cc2ee60cab04b69a8043cd948ad84cc87b92e15b5d2d0400542b6c82a78f4b056c31d42e9a7fd4bf96c2f14170a0ca52d5a53cb618ea4105339655cb62f2a79c4b396d8404118e0ac7040d8786c48d54b2d84b2820a42c4a7501040d82d6cd3015d2d8b8896bd43e214d2d8fc5832cc2ad5552d8b5589afc1355452d8f179f0b43b5d592d984a87992d25b16b10f88984b47309512dbb528a57ac25b08010b8887c443ec26e2d8bd085c029c5b1e650f7293c142a96174b0fa587ccc13661db30bb9825cc15563ac50f365f0b63cca75a537ba829cc2ce61f330659980243e163094ac16c5acc3ce61710a416c302c530a160aa816c3464bb520918a016c5dcc2ed6285aafe6c2f8c129a3bb0a7e6c23cc115608eb2dd259f36156621012fd25ef362e3a1578ade6c29d4f8096bcd853a92854f42973cd8ab485872a79b0be30bc38211c10361e1b04638249c74821d82aae6c5e94175965cd851d8a7143c7579cd84b28589410521e58a4e6c2f8c2d0e1627101d87a4a839b1f330b5985dcc2ed644f4a766c59743dd976cd8fa182d0cd32966cd8f588259417c609e505f287e942f4a1e930478833f49c297ccdb66693c542c4d6ccd8600825943ada0919051d858ec3c76093b040d8286c3c360d1b0ff582d6c2f0e089b0b6d833ec2ab6260918ce90d343e2a614d3126858743c5209291a368ffea869b0c010f588259417c609e50fd285e943d2608f1069685944caca0a0905e8825842f01614d84b2875b43e2a624d0b0e95934d52a3ffaab26c30043d6215d105e8854c411e217810404825541581624d8f588259417c6644d1ffd88bfc2ba20863147f5913612ca0be30492878943d26086332445c136610e1e58a826c30043d6209650eb682f8c14761e3b040d8786c13361ebb0f3d85e1c19f60ac70b0e85ff42d066c8d0b1c82bf418b21e930f8a8218c3e120c85041087f82b31b0be30514823f4ad1a17c3050c87a4c3c761ffd0f0d983d29d1b17bb0abd8dfeaad1b0a29047e828642c760a1b0f238e8f2951b1e650619828cc16ca1f65057297dd49df16c8d84b2829a4174a0c38aa46c29cc12e61f3304d985dcc2ed60cab2dd25c236d4421e64a846c75441411608d840087994141e1d5f26fa9e7d483ea0c4d049f8dc14420e650119039fbd412327a352ed495fe415920a2f04d487abc2ade0bef049c82e14178a0ca514b598c54beea1ee50aa58752c3e961f330659876cc16e60c4b0b5585dac3ae61ef30f8582cac3dd60aab37ba93fd42cda440d1cdf87e8413e21d9116c385c02881b08010ab682d0c10a622bd0abe9192418821eed052e85c0413820904a7fac2004d7ea0b4313f2828b4457a08410bc85afd62d621de30509858b4124609b10b78824145b0e0ad0a6fac259416660abf06268efb4127d79f584b282934109a4ef5055f824fc182a40f4a0facf44c157d7ef59b828c81c420e2324a77ac2934109a0abf049f9f5d481e97af586918b9fab5eb17a114af5abd63f1a52f4a57ac5d642e3172f5853a9a592a5eb096505a299dd285eb156d3d428fd7cdf2a08e30bf482a74b3c964f5bbd0828ba89eb08ab142d5e3d62ada1fe90bf4932e43b9275b4a87ad8a94944160f5856385a0a81eb757524ba5fdd6737e2e1eafbad89d43cc96f75840087c442e2217a13cc259dd67a2637053a3a5edd612ca17c704138206c3c360b5b067d882fa86eb0ca505f75f5d612ca0be513048f2fc6f9975758b2d8756c1036171b0bc38589c144e3618a4bacdf54196217d11ef48e8646c317e758400856a411c2379ea73ac5e1c108e0a47040d8786c2e36165b0fad82c6c44757275a2248a5ac997162758539825cc3e6609b30bb585d2c7db974759ec2875b2a8eb16bd18768df34c86978758eb69c1d4167a163d1c7d5c1d661da3ea928d28df342f8e1fc704138982410360a1b0f0d8266c3a761ebb0ffd8589c2d4e17db0b038791c3e4e0cfb315a5b6d63cca0aa53cda5d6d62b661fa90ed9916d63b561eecbcdac302c2c161f330b59879cc2e221f110670988d2fd6b1fa10b88824243f614eb584008a5ac88921fe90bf485724c2095ab59eb587992d56b1e6504c28761418dd52b5b22487a4ac56b7fd52e5a87c648e695cb58f588259417c670b504f28319410ca1e93047887b0c15fa3894b85ac7ac412ca0be30f8a83494164a08f11bef87a4aee6b1eb104b2827944ebd47358600825943ada0be32c9a8580c7e3646350bfe87ff42c3a1e930b2a824943c5a1f9d108f82d041151593584b2875b417c616830fbe833f42c3a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x56238f32825943bc61eb9055c824bc175e7f492c615488e12ca0b5b040d8596c118e4823068a858543d720ab918ce824bc175e2e3d060f5208e12ca40230b8a831d41305402384b293f0c183e0c4518ce53f0e12ca78f5285683134137e24cd048a8260c3f6a4c9cb9e1c55b43bc63b810bc387e1c108e0c4705238206c14361e1b068d85c6c2cb60adb04fd87c1c138e15db0f7d82e1c3eb61707058d9130c2f061f8305bb82ffc2ec626092661825ac16d6161f0f99826cc2e661e0b265c5330e3d62096506228c5fac987288b05745130eae8608753fa15630e178a16c9171e915249d6a09a51abf8844afe8709653f8e9ba0c3d6e1eb9126d55d0e12ca26091b82857943fca087525a1d590ca6857343a64e9e3d2a6870975063a830043d620be30bca82f5413aa16c10f1082884514e165104788582413124e11102d85cb42c26166d061187f3417e976438626942b2ac870c753321c30042f2a35e72d21d7f5417a96a439d2182f8a948717c7040d85e1c6d1962438b828fcfc13c57c43843a9fc72b887174d05718a454184d7443863a9feb2a8870be30f5d8589ca5697843bf3a8de02b087096505e1825142bc5704384b282114174a0a69178096634af056f838fa1855e29f071f63068e8238aaf072f01282689b628f0716b10ef185ab457896b838ab685aac9d9a17cb0f3a8dd4287071733055987ccc2d66172b04799560e11d66583843a8a16a8b07156d0ef18788c1a46498385098550c3dd951838f49858742f864834bf41c55b4fe2a1de2b741c79943e726682bb41dc5b46a595683a54187c52cd0772ad2e56920b4aa5a16b32d5652a0e12ca0be30efc82be43f8653f1043c5720e74b63b80b641c5ac42ee65a011db55520e3ada1d3d065e85872f1071de304b68f2e43cd948838b9e9820ae107173d04419820e12060b030f1e94022be073e010b138249c10361e1b051d8211c80097b038fff875dab6071e650f2787ce4f94973038f9987fcaa60769fd1083830043d62096505f18dc14499a0ab117848596c3cb6081b050d82eec3cf616870b6d831ec110e59fd0bf29a00ce8061e930f6985b4c8806098d0be8877443fa217810478821e415f21ef905a087dd4a119740385f18314c14a60a0ca201c2f8c3da616d30bc65a00e18021d6d05f18315414aa161d0bc085f44b7fa08790f7c87f0c11ea1e930f6985632b7fb0a6335725aff618021d6d181282f5418aa0a550b0e85e0419ba08dd0be896224171a0879047a87be2b3fb61fd327e5a7f6420e3705055896e24a4f961fd8600825946e0a210705588dbb45e123b810b2d8796c12b61fd5040d8286c3c360a5505dd85a1c3b0e0c7b067d85e043e2a17d12b3e593f618021eb104b2875b417c61fff047f8dc14420e24cd05588dbb45e12165b0f2d8256c10360a1b0f0d82eec2d0e1d870b6d831ec19f61f15293e959f42fa21dd10fe885e0411e20879307c82be43df21fd505a087ca43f86508d0b0e87a4c3eea08dd0be982632acfb1eb105f185eb4c8fa1e930fe1943945c32178ca93ec30043ada08d5066a858742f02082317365d1f63f861e2d0506591f617c617d30ae985e32b0fb0c010f5885f443ba217810478824b412c2508cafdecdc14420e36ed1dc08c092af7b09650ac482f942c921f89062489824797e0b5b0bad87d6c11b60cdb040d8286c3c360d1b0b8d8596c10f609fb0f8382d1c118e159b061d826ec3d0e1d470f5385eec3e760b270458875b417c61fff0be887f44872a08790fc0983e415f21ef9056487ca41a5216290fe18d26cfe7a0c7d053e823fc3bda168304c1831d42b797f3d8f32875b417c61fff0b0e87c643d261fa32aee821d48c7a1f4f06338793c199e0857042785b3c2b9e164f0aa7823dc17fa34250b19856142e5a0c8d0b4688b1c2fea0c4f0fe6832943dc2166d0b95901243e662f34a31ec7ffce4ba17f50fe6908f4987a1717361e8779a847b1fff0f1b85b5cd87b08d53c1e530f6b07a342533ee85a34167e783d863a82f52b07b1e650fff85a3c17be1dff0f9f882ec2c6608d50b99826343e66172d161f59f763cca0bfd1a1285cb42d1a22c7047482f7477021d5f0507854fc157e1eaf0b1999572abbb156d0ef1821d481ba0bfd1a1285cb4191a168d116385fd411d21fcd05ee85f74770252dd057685bb43fc60813044b854dc8eba1ecea96ec2d3ce1ba5cdd0b6b91372b9bb08010b588799419421e970bc28faea89bb1d5f05078778c8aba0c133b565c3763cca095f0bc28ae7a81bb1fff04ff85c5c3c6e168f05ef87dfc8aba16cea3aec79943ffe455d04ff82ffc17fa34250b1985cb4191a168d116385fd43f5e1fcd32aec7b845999455d840087994e4ba7e5d055f828bc2f0a406d23f88a57afcbb1e650fff8235440761fd51dc088b1c2a5e1dff0bd785e143dc2406cb92ec75b43ffe0c8d05468d0943fa61f3f0fae87f52e8bb0c010bed832ec2ab21e5905a085aa2d0bb0b8d064297e542b0d505d860087ac412ca0be3130487cc42cb61e5b04ad8206c14361e1b04ed85bec2d0e16a70f93833ecbe2a1e930fd28318c3e2a74010f12823c4135a29a91a1297272d33b1fa129325267617c616271a6d99d92c33b08010b55826ac3b561f330b59876cc14e608f30ad99ea76a25a1710ad4ec2d6c3eb60cdb040d8786c2e3608c7042392a22b93b0c210f6a85e32993b1e6506058282c2c166db50f99832cc2d6644490595822ac2f8a1fc53fba5fc762d621e6505e29b9242d9216b30ff48faec3ce608f33f5a91122963b6c9505ad5cc762d621e65374a85594104a1fb10570824442f4274ecaa8ec55b43fd217e90ee49e792b23b156d0b8e98c1495ea1de8a88ec7ed4c439611d8aa891874800a1feb0b0d8206c3c36165b0fad948728c3b0a3b049d8206c1a360b5b0aad948764c120ab0b10edf074843b0c7505af5f07618ea0c770400825943bc60a750507954b4c54a325b0b079c234e55a482d2aa09952485da0ce1385687abc2d666235102d85c04145e0ab9042587ccc12da) (ReplayFast.packedGroup 6 0x156d0ef182ae410de680b2185855943d4a09a5065298c2ce5170a730b39879cc3e660cb30b5985ccc2f660b730bb98242c2d56176b0eb987bcc3e16160b372487ec4b23a0a13201987e843dda0a2d0ef4827c42cba1ec9042885c0411c21fc1226985b42c61772b3353950c2e3cca4f33041283094b01608010b58855b414e616730f3987ccc196616b30b9982dcc2ee615f306458262c189616ab1cdf82ecc3ae6160b372487ec4dfa65ec9057082ea43b5215e90b84908242e021ed1058e85e842a8244d30fc85602ee56665f2b405c799416ca1f652c595402e2fba3b8137248211c2d661e1b047587d6c518a260932c987e3410ea72acb5f9c799414660b650fb296ee2c7e7096505a282cccd3e6176f0e9f82af4abe70ccd2cf9597ce3cca4f3304129a1cab3e715513d2a5a7ce3d621e6504b293acc16e20b170b4b82d9c17ce0abd066692d4cc36670f3051982d943eca28c52546821b48892176b0fb5823ac3f6a1f33065985accb772170b05459b924157272330ab35c3ce8f0a08010b588799412ca156d0ef183454157215672a39855943d4a09a53539829cc2ce61e730f99832cc2d6617b30bb98242c2d56176b0f7987c2c2c166e490fd88284c8066591d0fd0828b43bd21eed04f887b242cba15910b8087cc411c21f510fe05a9ce100216b13a398302c14161f33065985dcc3e1656950fd85d1ce96664548aa39c79949e66082506129beccd0e760730f998302ca5664548b039c20042d621773064591acadf6708010b58855b414e616730f3987ccc196616b30bb98322c737e0bb30b059b9243f626fd3057082ea43b5215e92972908242e021f51058e85e84dbc61540b0d9c259418ea72b32f59c559c157240d8a759d84cced670c9f055e833346a3946b38fd882b84122217a10f4c8e3b2e56708753ad254ace1002156d0b8599f4c17521da90af4908242e02091d0bd099fc4122158b394629112452d6176b0fb59fd243e660cb30b8582a2ce4654f338f3287b948892296b0aa5915243e660c8b2a1952cce100216b10ab69c4cc2e0208e10ed4824443bd21fa104e485a643f6242090fb98317419665c08b899c7b242f425854b099dc34c2ade0cbf0b9f87b5c946617dd372485acc11d628c5043a9abd4e5594a3384669e34ae46708010ab69bf4c17521da90af4908242e02091d2102550ce10021e650f729bf4cbeea54250ed487d642e0217a10488500ce17521759318290822dfa7080132b6877a411c22894b3e9d6b4c3bd208e104e491bb2d7a708010f32856a4194a69d305008238419a245d30f9985fcc1816520523765174e13160c4b05dc82812d3a708012d6987ccc2e66098b062585c0417721ec90b028b7b43bd21f230468896d488915ad38400879942ada0c0b0aa5915243bd21ee504e487b24104a42090b8083174d81144d3843a9f64af1a732ad2c215634e2c4e081b0be39610ae1a70abd06669554cbea6173732a957d4e18021eb104b29978c2d221e910f2b92d4c3e620c15272a52d4e2cb61d5b040d85c6c2f0e162705139a1e2daa70965123a8205481b15553863a9d84acaa70c010f58875b417c60c4305778acfc2f8e0a27040d85c6c3fd60b5b0ead89824bd25565384b287ffc2bfe1f17049b87a3c10be17df0b3f823fc11de1dff0f9f82514199a4f93060087ac412ca171527f28589c124e0b27040d8786c2e36165b0b0d8336cbd254f93b3c98ad74cb264d92b3c9c259417ca0c15068a89824797e7b75066d9364c791e6878bec9c2134cf9a4ead38565364e3ada153d045e85872cb270c010f5885e1c108e0a47040d8786c2e36165b0fad82c6cbd270cb10558829443ca22238ab49c79943b0a6a92a349c2af42c1d7a9386669d84ab527087525495aa4e10ea6d12a549dc04ca8264de33b099b44ca6264be3398982594165e0b45302a82ae43b9e1ee10b888859414e61e7304b987ccc2d6609b30b998242c1916160b0ba5832ac16327843106687cb487c57313b10982592a6270965045b8295c16660b45312a5b44e3cca0bc50b649fc74ef5a70ad0539859cc3ce65f750f99832cc2d66098b0fc58582c69fe25df21045d84e12ca1d6d05f1831f414fa16370f7f82ccc168a57e305415884e3d7247f8a109c5b24fd2a47f10b59879cc11e6692caa09c55dcb02615633b419ba0ab02709650fbb82cccff5970138fc6920b4aa5a5cad395685acca55a1f4d3bf1c5d343eed57e3846382b1c10361e1b05ad89824e0c14be384b2824542e2a64611f0050f8e2c5e0b2f338282f3adbc715910f985378ec33a79e33d429fc72cbc70965059997ce2f3c716b130ce9ea14d9c616b30639879cc11e6094b05a5822ac11d617110f889da943dc20ce10b7082184c46a16f10f99859b418160aad3c7a90e22d9c7080105598582cd1c61fe905a187d0c2b923a3eb471c55b42c161d6b0ff485fa42ec61dc92cf257d8e3cca0bc51fc253d8e2fba173d0f1e82af4a6c61f8d25b187d3416ed4b638fa6821d4dd0553638eb682f8c9d460b8306218290c2c861e430b9b8344c2ffe17770aba831d4db460965363182f943c2a260905ad85d6c10360a1b0f83825ec3d0e0b872e31876fc189a50ad0f0f87c142f2a1e3104065718ea74671a2b631dc68c18021eb104b2831146dda319d0b2d8796c10360a1b05ad8276c3cf616870ec38221ca746179505ea82fd4101a1ff104a8823c42f0217a5270854e8e12ca17ad0fe887c14ab9a1d8cb6d1c25943fd6161b040d8786c2cb61f5b13049068c188a71a38f0f9e3d410ea4c9ca0d1c841c633a1dbf3b218787a9d470c010f5898a8c2d221e910b1b8765c77021787040d8596c514d62a38eb682f8ce7860c7d053e879f415fe1eff0abb855d4ac460c7504b29488c4c127b230ff58206c2cb608c73b91824541305772390838c674137e7643060f5ec8e12ca0c7534918307ca15a0c4d04df9248c7fb609150ff28260c198e0ac7050d8786c2db61dfb2b215a48e998649238f2d8256c14361e1b05638259413060a153a2e9f10c125d))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb39293dc79943bc60bc521dd85b24a77617790b5285c641426159326d25e1ee14e644650fd087c4290f70c010558832c412a217d10bc05feee3cca1d852fb15beee3a7e0c9f04b287b5c197e0be7063b82d14119a6774a5ddc2ce4c27573bb94b5882eaa777281d0f3258eee194a1604a1ddc79943b0a68e4aeddc7b8416216dbb85ad87d6c10361e1b051d8586c108e2324acddc28ec3c76081b0f0d85e1c564961bbbd4e82002837716fd25965faee7c3e6980af5dc778c3ffe170b0bc587eac5e7e15790ac9875f2b57717cb1e2d87f2a95771e650b9c874e43f9e3a0106575f2ee14761e3b049d8206c3c360d1b0bc382b1c184e4064ac5dc7ffc473a15cf0f5e877faa17716290b3485e0281773705308e5fcee18020a3b04fd981e41a320919061a820d4148e0cc104908d61296770d19048c94cee3c5273ccb19dc2f8c3baa09fb0efd82fec10361e1b068d8589c158e0c2721bc564ee18020835061a97de4dc29513b86669df8ac2771ee9321d85edc3ffe663b0ebb8259416661f76b31dde8ec3eed463b863a96a4af4771e770fff930ec3aee17770abb9b0ec156e0c77043b9d10ad8770abd063b530ee10ea4a8d3809831dac8770c010eb687ffcad2641eb33ed85d2419921e8f04fb87e3cfdd6160f066682af4afb71551242a59f6e12ca1d6d05f187ffcbe3665db060e87c4c112616970b9b857fc16660cbf066682af4caa565dbab298259416667edb0bd087e843cca76eb0eb2821d4a4c97edbad6d831d416be1d3f064f823342e7e1ed705f399dd2b5b76e5b23ad82d7c3a7e173f064f9a36ce8ea178704238206c3c36165b0fad9636c415a605aac6ddc36c3cc968db8f329036ce1b71f8d3b7582b94aa8140db8ab7825943d5e0ab922fc967e44d6258d31d6051d6e157a0ccd34ad9cd6c6a3a535ab9add67cc2edd535ba1ad82c5cec25435b84b29b56cbd66655ab6adc30043d62099136a98795acab70965302a9c4941572172eb4adc30043ada1e9504ca87c7c2dbe1ddf2f4d825badcb70b593b59875b417c6725b040e8324c162e173f055e9ea4ae4b71d6d2fcd82af42c7a0b3d05af858742f0e0847040d8786c2cb61f5b0e9f9f26ca0b6459b10565416ecc96605b85f389824cb26156eafcdc30043d620a113e4d9f66cf3361d810bb882d9ce7360ccd05f35ce6e17ce40d92aa09290cb0857d9b860087ac4170209910eb88795cdaa6459b866687b5af3370c010eb69b26c3d2a09950b6f825bcbd367e9b866682d7abd371e6505f19dbac16be09850eea877bc13f60bfb040d8346c2c4e0c2704f19e9ac2bc57c9b8f3282b94d0156c9baa4d85dbcabe61d3eaa4dd55043f1a15753bea5e26e3d62096505ad8276c11e217a534f25826e12ca0d152d4e89822be371e6504b287ffc3c7e177f04cb85bbc3bfe155f0f7f822dc2ffe76eb055f82b943aca176504c29b7ac1572086f043a9d694deea0a730b39879cc12e61f33065985acc136617b305b985dcc159609cb0b5585dac3de61f0b0495832ac3dc262a5051a9706c2f42699cae0dc20042d62156d0ef18d4d46f0a1f2d0b5682ab42c9a16d10fd88284c683a09f10abe82e443dda3fdf0b805dfae2d621eb104b2876843f421fb10b04823c414a21e253e768282287d709650b8a9a6244c116deb8fa6831d412ca59eb0b8a82f94182a6e88acf5d87ac97c6646132c99efe49e1161ebb2c98ee0283d72f1d04b25fbae12ca1fff0f4782ccc3f1d76eb8600825943ada0be32b29962ac2e921f4904648332410ce1f970ffb87c3c151e0b8f0f40827dc3f1e160f0f2282ccc157a0ccd36b582f94182a0d1513049edd4b756175b066d8278c1436171b04dd82c9c79761e930487991242b4616f70afb9a02cd7a56d6b8f588259417c674ab3ad5991ac102a0ab90b7b9a02cb4d608f1335582d6c19b6081b0b8d821ec2f8e0b270b7c8278cf4d709c31121569ae2d621e650b04912ac2bee0ca50ad493ccc104a1fb10bb987ccc181667d2b235c7ac43cca0be329d58206c16b61627047885824895615f72dd587a4ca8860b530b7b896d4d0160ca5279956eae12ca092504e19edd4567d53ab84b28596c3ef617c7055887c5419f215e2bad5c7ac412ca49e50afb99aac15120865065885bdc2cb61d5b34059af4c1036171b04878589c144e3cbab355c7ac411e20b5b0bad8336c10360a1b0b8d8596c2f8e0a5b0593832c479761630ba55c259414a21e252eca512ae2ba227fb0658562ae12ca4f2b0f1f82d7c168a0b33055e8333418ea7c54b795d39942d614f2b84b298fcc2efe09970b778557c3dfe08b70bff82afc3c8a552b041982c54e1060c7525f1821d4e025552ba8059462cc19659cb063a9a6244c12412b2546821b4d7e5412b8f588799412ca4bcb39159a8ac19e20825047893ccc10ca086eb515c21d4ed4a5264b915c200412ca156d0bb987dcc11e60cf30f99832cc2d6609b3060585c2c14960ab30ec59b924161665f305dc85c6410de0ba5048f9ca14841209c9048e877a4173217a9371652f2e2d621eb10f3282594e5121dc50f1287b9411e2154b0b049362c3e661fa111755672e2d621e650ef1829ccbeea1f330ee287d94104a0c250bb9857cc191609cb0b3585dac3bd60a131cdf87ec485960c75374450b2e12ca0be504b2821d4c54a6c830b708e8743f1a086f32c982e94123e272d1f6682efac1971e6504528559416ca4f4ab7a5c31d482094f4b840085ac42ada758b04379192c14e616730f3987ccc196616b30b9985ecc2ee6090b0b5587c2c2c166e492c8e85c643dda4d050f2e859742e0216c1373287e84b25a097d063a8760c4eb2664b8fc6955028c970801060085ac43d6209650ab6831d4d312410537448789411e2160926c5876842f421fa10fd885dcc11e60cf30f9985acc13660c0b0b8582acc13566e49058585c04b23a16c10f7695fc42f02085d05648794410aa4cc9056098eb45d36089aa6c5c21d43e21758b8f3287a94134a0ca53185820042d62156d39458778aa31708010b588799412ca) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9650af287f943c8a0c4504fb857dc3e7216b10f329a25c992e681734cb85acc11e60d0b044582d2c13d6519704c982d0c3f8a1ee529dd82a942dee17190fd89510c145a5665040d825f411761e59057b9e65e2d921fa10acc5a65e2c1609ab3d42932e2a32f1e650ef182f8c169608eb0bf58284c16a616a5342490eec3dfa15fd057b85bdc18721ebb04dd8206c143608bb0f139c132992f1de305b18248c16461d632b8b9c21cf1e968978ef19285c16c6092305918758cae2e0a13047593c5e2d660ab3105d55c5e3cca156d04c987f14da2e16b30b058212c13561eed0ee49be0c3ff20be8b68bc5ac43cca156d04798342c169609eb0f7294eec154a17f90b7b85c643f6254430516959941036097d045d8796415ee157d0b648e76cbd754a17b40b882eae42f7a870400879943bc60be90520859e43cf217010f72827042d4a1e05201a8284ad02f1e650ab68778c2e6608b30559856cc3e660cb30b59876cc12d60beb0475876acf50a176305a187d0c79d60a130f7685ab4154a3e7eb6f3c7e3cfdd660c723499449acbcf7ee70f3282594106616330fc78583c157a174d20639449afdcf1e6504b29639c2fca09150b8a9fbac16663e01049985e143c4e0a1b04bd82f1c156e78e704878598c3e5a17050afb85c8c8b4e7b88bc73c55345e1158e78f329c39c2f0a50e6b873d839ca1cf48670b075839e12ca6f67055b87914bacd6f67855b9f59c8b4e6b672db385acc11e66582adb3c26ace34d6b678bb5823ac3e6616b304b5826aca34d7d67a4b39759e13ee6d67843a9bbb4bb4e7a850b9982acc992a1f330b599b7ea92cf160f373387d34ccce09433ea49299c121d6e67ba338243c3a9a6a673333dbe542d6608f304559560ad4cf09432533c554413f2087b063d8206c14360b5b0f2d9319e4c125a86ba33c778c3c461f2d050985dac3e66172b3dc45219e3f1e0abd306385d34a24d40678fa182d0c2ada1de306918788c909157a78fe88221477f60cb0bdd3c7ffceb4e1f3eb5d3c337415d14ba78ab69569c3bc553a78fff9dc9c2e2d43a78aa689334b50d5da78f3287ce4417675acbad3d691c157d55a785918248c930545a78b95822ac3e6616b30b559c69e3ad651a7bd428238ac34f08010b58879943c020901065082a842b6277270b19821d4be4e0c673893829cc2ce609730f99832cc1366176b0f8582cac1956096d0ef3904149ff6672d0b339701c1a320ac9221a89f942c595f278f3285e149e4f57270f325dc9eb48e1e96ab93c7ce416220a730f39825cc3e6616b304d985aac2ed61d6b37ca832acf50a4d27bc418238aea4f0c012082967149ff60c35041a8246410aa5778b893d701c162151278ab19c09cdc4e1e65055b9809adc4f0c010eb69a09c844e5fc70f4087fb4b04e4c26b513c2f8c158e09270ac19e7e43b0542278600875b43d2a0995319d5309e2f2a4aad319d827ec13aa081b0b7d5609e2c1a4026b413c79942c1e6026b813d7f1c18ea160eb013c5e24b48d402784a69bf1cbf8f21052d235bf1e18021e650eb6825242e921f49066485e9c10ce0b970fcb85fdc181e170f06478763c2f12469330e35d71e10360a1b05ad8796cb50d79c78fbd833ec10361e1b05ad8256cb50d61c78f3282594e98e1e390ef287ae413720ab9366382bdc19ee16f704c29c51c194a20bb055b8a5acafb60bc504fb5b31e763a62430afb5d31e156e6287178497f342f8e0a27040d85c6c16b61d5b2d435831e12ca40c785a282adafe8f0be305ad85d6c19b6081b050d85c6c117609bb059387964c8923086b9a3c7ffcb48e17df3ca350d1e12ca16b932a35751e12ca0cb93d1a5351e17761e7b0fdc82212ca8f3d25048c5151e9c8e1e64bca3c25943ffe1d7705a29851ae28f4bbb0f325451ebc8e2b5cb0a3c7ffc56ba370533235791e6e0a4d92b723c56a4143d4e47a93d82f142d92237eb323d364c3e7d46478bc38a3347bd15a478600825943ada0b332843822543d2a09950f738235c101e0b1f0f8f82b7c2dbe15df0eef830fc147e08752343878e41a2a16150f5c826e415720c2f0ea785abcc2760877105d82c84fd360b5f0b9982acc502a0abd0fea87ccc2d6628c504fd82fec2e16178b0aa58342c10360d1b0b138556c184e0ab10ac89a90cb0861def355a929ec12dd4687a10e9521af50f1fa90f7656a1e72321eb0b543c5ac46f0a0a2d2d00876d2c50f096505f2830544c127b75066d8f23cbf99548784b29221cb10e0b45043b5621e16be174d319d5221e157a0b5eb843c84641815508785f19ec1c19260a93058b9dc1c157a173ebb83d9c1c2e9a173eb383c55dcaaa6173ebd83c7ac412ca0be337dd82af4e20e15cd05e685f342c2e1fd70ebf829c43cee0b450666982b412ca1eb90adc8e7d2e20f1d6d05f19581c18860a432e215781e12ca09b9068c98404b2755607a90382a442b4e0b5725039001c2b2d4a0784b282d142b2d5207bc0382284134e0ce732035701e3cca17390e9c8599cbff60966b203c2594c00e1da6bc03d37ec2e8a0ae70bab82594176e600785a29001e18ea609b31fd57feeb3763a00b7fdc27042e014ffb851d8e96ccb9957fb8ef187ffc13960c2b0635826d45e320d0d0f70896fac7f70ccd233c9efe4c8c26cfab6fdc5cac70b54dfb8f3282844b9f61e390f9c85ce43a7271fb0ba6979eae3f71eb104b282f8c3d8a15c50b7387d5c12e2094f0fe7832bc3a8a3feb0ba68e8041476081b0f5d85e1c7392288b1a79573ee2aea68fab67dde9e4467e2fb10541553ee100208410b0885c043b8209b4b47ddddec18ea174d04b29feb43eae094f0ea2826e42dce537abbbdc25943dd2513b1cb792dec168a737b1e8952dee2f6e7442b9bdc5b9cefa9537b863a875b4f9767af938bd834643f8e0c271ff58286c1a3617db05fd964ec2f3a0c34b8bddfcec74b674f8b0bdc2eac839a17aabf3dc5b242b315e7b863a94c62dcf71f67253d82d9aecf720ad0ecb559ee3cca3fe31db5519ee67aa300129d6569ee3ada3c9f05f1529ee3cca) (ReplayFast.packedGroup 6 0xab32177c26ac417652acae77c25943bde1f4d062294abaa9df0c0104b2875b4eede0cc90afb87e3cfdd60c450b82879ec103617c70f71833342c1d776f84b287ffc86de476f8aff87c5c126e17df047f8287c3bfe0c453bc750dbef09e5a4704cb822dc3dfe091f0f1f98e3acadf156d203782974acde08a30b35879ac3e660cb30bc58562c3d5617b93de687bb2ecdf5a470fbb559be3bc67a85041e82d8c2d561eab04d5856ac3e660cb30b59826cc2ae6178b0fd585bac3cd608eb05c585a8c142617b90ebc855e441fe082d3ac7501be3cca09650ef19d8bc1a2a0b15040a85854aa5e1eb9055c856e49e5e75f7062687e34a15e7c4f30d7956bc3d6e6eaf04db556be18021eb129579aabc2d221e910aab87cc477f60c84b0d7c79943bc615670f339babe3d4a57370b648284c42260be93b1b82ea4826d6aafa65782fbc8f6e093ea957c30043ada09950eca87d7cfd9e1deea657d52bcd15e0c1eaa57da2bc2fde5fbd23238320c57e968af917f8206c2cb6319ca857c30043ada0cc90afb82adcaf4e090ea797c30043ada7d2f2d23833242bee17050b07879ec156e0abd040d8333466097d2f8597821bce28e16c93097882eaaa5f1fff0aff87c5c126e1e8f0bef823fc143e542f3d81584be42260be9045982ea419661e6b04515d8be18021eb104b2875b417c61fff226b9d13c13421e7d2017857fc126e17df050f9ec0c188a542f917f8206c2cb6502f3afb831343e7e57cf0adf540be3ffe778f0eff500bef89e47cf2d238247c3c7e738ebbe7c82eca23957cf8ea687f44836d47cf8ab19d7dc3f1a0c4d05269cc3c8b9e0877063b831d4ed063b8104238786c2e7624db0f8c5173e180209650eb697b3c132a1d950faf877bc188a7ecf8fe89a172bd9f096525a782454188a0bef0bf798b3c16b208990b9d8786c108e3b811f6658b3e2ada52b705ae825743aba654f0b5893d3c3e661573060585e2c17d215c9105d822cc3d660cb304d98792c17165a76a7a7c5ac42c960acb04e58769412120b09051a85ed2969f4a4f295b82174da9e0bef0bf7831d4bf796d4f917f8206c2cb609fb27275953e100217e926ab8302c422616b30f9985724129617330bd987694de561700a727c75b4836e1fd1049f8dc142c3a3b81062a8b91a949f1e650ef187a94ae6e613705095f13ef09e75f70fc683134a21d744f8fff96a3cb09e15ff3c27d691c2ffd584f84b287ffc8f1e1f17049b85f7c11fe1dff050f829143aee778f8fff87cfc199a5146a3c7d691c123e1eff0f1f8265ce71f08b70fbb98e3e12ca0c45117f8206c2cb609fb30c75d63e1002156d0465820ac2e5616eb05368214c3c1a3e2505ba5863efd1e1f4d055f5fa3e6e0a319d130487d6c3c367ba70b0d8ee0418ea6018ad47c300412ca1de30fff8558cebee1f8d062682934a21e790f2b9b8284c1326730f380787604162e1f1705d38e1b417ce1f67062287f449d1a0c850f0d825ec158e0927050d8f8043f0e3b8118c65cc3e18021eb104b287a4413221d970aab82a14188a1e7b040d8596c4159790f8ab694adc16da4ff704c99983aa21f09650b4b85cdc3b7e1e1f0bbb831143fa2535706425983e18021eb10fff9b03ce01e1e9104c8858dc126e16570aab9b1dc15096c0f84b287ffc162e1f1705d38e1b42ace1f67363b8311472d9700f84b287ffc99ee7b03050f856fc188a47b6a7fbc5ac43bc60a1334ca87dac11d61f33065985acc2ae6178b0f258762ccaaa1da50bdc8572494ed75f78b588338c992a6f9504b5855ac16d616b30f99832cc13660bf304a5822ac11d6098b0b55859ac3ae61f8b0f058a16c2f7270370ebc855e4dc6e15c90ed2826c4beca1790a67bc5ac42ada4f37295b8348c16ba537706058282c3c1621130f99832cc136615c904c58592c3ae61f8b05b585ee43b4a0ce30ebc826c4149a1790a9bbc5ac417d20ac90b6485724f4ee0ce3264a9be5412d6156b0b5987ccc19660bf304a5822ac11d6098b0eb987e2c3b4a285b0bdc826c4beca17910ebc5e9de3f1a5276ad3bc5ee43b4a4a778ebc826c42f215277b43b821dc3d6e1577126d831dad8ef0be304bd855ec14361e1b0f13856ec84ae1e92b43bc2594bd6e77b70ff283114179e1f2f2a218206c117623cabbdbd2edc3e5e09af23dbc8bfc3fa2081b0b2d906da976f09652a218206c2cb645b705e7877bc2fde2f251083921ec182a7f46a2dbc2594836e1fd10faf858bc633a0c153fa389822836f4e8d1d82832c2bd6f09650eb682f8c14fa0c1f05d7826fc188a0c390fe8856ec3c364e8ca95bd92dc2d561eab0f99832cc12d61e6b0671831342d4564b78400855b43dda41370ee48313442260ce30ff482fa412d615c13981831a29e6f1e650f52984daae6f08010ab687dac11d60ceb065985acc13660a8b0f3582acc3b1609ab32aa9a38c161617b90b648572413d20b19381b85c0412ba1ec10f6c584deec6e6c36a09bc5a8cb5ae32eb0b355b8de2e66090b27eb5d8de2d561eab04d587ccc196616b3060587eac12d616eb0f358338c189a76d70b515b0ded3ae1f330b998242c1916098b0b3585ee4e06e67d727eb5c0de2ada1eed0b5187724189a157926968338a9faf156d05ae82574dbad67d78400855b4422616c90ee48572416321eed0b8082d7412ba09e10f6c5b75e1002551d05f485b242b920b190b8087b0499c969d7860585e2c3f56096b0b759547419c60c4d2d6b93c5cedaf16b1047987ec4145a5cd72b3256b5e2ada1eed0b51877243cd6157906598562c2f715cd78ab687ffc16da0b5d05f485b2416f944d78600825943ada1fff0ba48332410ce1f97054787a3c171e1fed0afb9979c3f1a6de7062682adc121e0c450fe882c14a6af1e7b04bd8206c1436165b0bad9319a9aaf09ab34715d55e2ada176b047587ccc2d66154b0559826ace42d7157853c879e42c0a596505f45f95e12ca0be30f4983194c892544304dd8206c1436165b0bad96a1a94af08eb0b5982accc4af20bb34cb5095e12ca0c6532245715e3cca))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1feb0bc3854eddc01ef818f839d71c110dcf8184b2855143a9a0ab0dbc0c77ec2ff61e1b0b8d82b1c2a762db8c3c0c291c7701fb818aa696a1b7703f9810b129b65337031d6d068c824643c522a06c5c0c259547021715371c924e474b62724d1c0c9e744d9a09fb05fd8206c1a361feb0aad921eb5b030c010b0d8321c130ea5810bc0833542fa20b8cd2c0c29549cfdc58184b283115d601f98184b287914da81d981860085e1c148e081b0b8d828ec16360919285d834632303155160c09e8551d01c1818f588259417c617870423a420410361e1b0fe1899fb1d030c010f588259450feab01154e828ec2c761e3b040d8286c3c361feb05ad82eec2c4e0c7b067d97c0c4c12155105988574417a208f10bc0878942c525682ce40c7d348175ec818600824641a32d48104b4858a45001d481a59d875b329031d6d0fa6855446e0a33fb230e92ceb7103f301273a8d11cc239e8818fff856fc2d9e08ef1903939d4420eee00c840c30043d62178704238291c10361e1b0b8d8596c10f61f5b058d82cc42ba20bd1047885e042c52257ed380d3e0c2ad9c7019b828ee030e031f4d1b768dc14c032666d371c7ac063fa20cb0d580c75b44db2533b068c7cc063a9a56ecd980dae9c3ad9d3019dc08da33260315512bde78c063d62096504f2878946bbe3424de80c259413ca77350fe18e73b5a03155134fe9aff31a0309a905f47d4062d621e650ef183094104a0a130fd88578443d9f9018ad48329415f245d3056487ccc18160be8c480c79943bc60be30612820941426478305a9859b43d261fcd0fe1828333c031fb53cff7b806a906502cd700d5db4d3123b810bc38291c1036171b0ecd930534c03096505a78d11c2a8a608cdd00c79942b520ca5222482fa354031e6506058552c12d60be90f7287f143cf246ff0bb1708063ada0be30b2d8796c10360a1b0bc38589c3e4e5182c600ca90462363040da00c799548020a4f05c28573b48031e650bc2876142dddf80184b28245477d9d8018b58879943bc616cd0f668205c3bae0d0f046f85efc3cfe0b7f0fa78fe7c16de1fef0b19859b42e5608ab0f9985acc2e666256adffc79943aae1df7068f8257cb6061633105d8e2d45fc61732a6ffde2e42a9575ff8fff9cd1c3bfd65ff8b2882544872979ff8f3287ffc3e2e167f047f9b59cf6061f390fff87e34149a0c4d0adf933fce2fd66ff840282fa28dff1de304919295c14256aff8f328778c2a96096b0f7285d8c2d4a1f433aab8284a99ff1e6523bf953fe178a16c9227fc799464264213105d85c842e6615b314b58dfdc3e661db30552825ac3b563ceb3d42919228eff1e650ab68778cf3be20bb0b99856ccd02e1f330ed98248c16464a570bc5876ac14261eed0fe287724df0617f914b55c5fe12ca1fff050f831143fa2370510839d9fa9cff095104065d9fe3cca156d265f91efc178a16c92109882ec2e421733055987acc2b661f330b59826cc3b661573060585c2c2f16154b0685823ac17161dab22a385ee4f50a179137c182fa43f421eed05d48ab6a8f7f0c010f32855b43ada1de30fff854bcf3be20bb0bca85ccc11660ab30ad987ccc196616b30ed9825ac17d608eb0ed59ea142ec61f4305a187bb41426085d04fe85874d09208a504d285ebc857e178105b48ffec534259dea15fc2544eaca3f271ab68226a997f0a233f1f82d8c3ac609a92f9f85fa49aae0c0b0b5987ccc3ce608f30b99986eabe7f1e650ef19c17c2aca08d3399f59cfe8c8e5b3f1dc092f8ab67f3e3b23238ee047b99733f8ef1882ec2e660ab30f5987ccc2d6609b30ab98302c2f161fab0b75823ac17160be9050985ee43b9220ff0ebc5f8fe12ca1fff300f9327cd87e15ff0f8b824dc3d1e0a1f0adf9ec0c3fa20c4526a38206c2cb65bdf0f9f5b0fed07e0ab73b379e17cf3be705f105d82934ced9683f84b29067cd7be784f2d2382efc132e08b7048f831143fa24d47040d8596cf74e5bdf8ea69677ad7bf09653c2f9c77c197e0bef05f387b5c127e0c450fe89351c1036165b2b769677af3bf08753cf15677e12ca41b705f2832c2e3bf1e650ef19ab7c149a08c337ca85acc169608ab047587b943f8a0a130fa99ee22d5bf0c010f58825943e9a6f5f05c087a44132216370b9b8555c14ae0c450f5c822143cf6097b040d8286c118e1f870f138ee047c022f84b7afc30043d62096522af87a8413421697044087d9c3fce1e67062287f443d724d47040d8596c17b608bb1bee830541961455f84b2875b417c65e5f0f218787ca21e1dbf062282f94af4d5e5fa22f830043d6209650eb6826543b2a1f5f0ef7973bc188a1fd105f285e949a8e0b8d040d87a1c2cb60a1b0f9885d6c6661445fb82f9867af0bf43bb250f8552c3e6676ccb82fc55b44176779f0ad987d0cb3de1db30b11916d2ef3f1e650ab68778c417617210b9982acc3d6615b314b587ccc2d6609b30ed987f142f8a15730bc5823ac17161dab0bc88284c2f7216231dcf82de2c33f4f63231d5067e180209650eb68332410ce1f970afb8243c188a1fd10442879ec12f6081b050d8596c2eb626090b078753419614c9f8600825943ada1fff0b069d07cd83e4b1f066482a3c3d1e0b8f0afb87e3cfdd60c450b079dc7e12ca0abd06668278ca24e17c70ef29fe52963f09653e0f9e13cb48e0997045b87bfc123e1e3f06229847cf74e761f0fc6831d46e0a36ed1dc092f8c7259611f8f32825943d720b2f05e29ceece28d761fbd0f82acc2d66087527e65e87eef9e20bb27b196a4a943f1e6505e285b248776434932aa5f07e12ca1fff23b75b07e3ffe0ab735f75d07e3cca1de306269019c3c466f950b5982d2c11d635c2a80fc7f141425601f8f328778c114a15650469995bc12864eef055b87ffc97de406735f7dd9bc3aed4bef8fff967bc3aee766f0ef18758c168676cd050987ccc11d60c0b04b585acc85dd59ef845982acc2b660cb30b59876cc3cd608eb0ed59fa0c19454eef8ef1953bc3ac60b433b668284c3e6608eb0605825ac2d66) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ec504e2831c412e29b410b19b30443d7a0c9ee608c259588221f8d0bdb831342a8a0c9f7da085a7b88232f2b400887fac1636081b0b8d827ec148e7a1560088327be0231e650b4282e142b0a166f7640827bb80234aad0bdb6004612ca0c9f0f5ebbf842a8a17b6f7f0c5edd5dc20c0104b282845ddc2166f7ef087c04955a09fb05fd85fec10360d1b0b8d8316c2f0e155b0a9dade041a3209190b8a87d04aff2cf810b1882cc3fbc30c010bc0b37853bc3153b0b8d85fec9559cde18f32875b41a320919255d9dbb42cd209690657827bc194a9ee1040d87fec2f0e43470b0e87f3c3efa1f952ffc82f142bf64f05050d87f343d36160705b08847b3dc309fb25567bb8740824aacd770c30043cca0b850ac2859bc13de287f7700828ec2c76081b050d879ec18f6f34104b482f441609cae18f5882f8d99c215cd05e685f343c26c4410ab18d21c3cee1d3f0fa6a738618ea38150bca966b399c308010f32825942adac0e1064a82a542d2a1edf0fb6b8d042c661d5f0f5ea23843f6e154511746238618ea3947166285d7c3e5a1e6d12f095feb81c393610fc6a3d859ec20c770f32825942a8aedc0e7b0c7af5cec18f61da2082cfc189a09776e3087afbcec31e6575b0858cdb6c208bf5300831dbb6c3234779b082593d6c35a473dd3825943eeef3618aa2acd8618ea4be33a9364d863ccaeba140b0858cc16ca1f65057285b956882a3412d239ee9cbeea296b146287af43ed60ceb0575832cc13661db30ae587b2c15e6096530dd87ddc2a8a0a35063aa618487d6e0c1573087cb4177d8161f6309691cf74e1ebd063a8e51da4c1ae618400830043cca54fb683085c043f0217816d308f80524c2086f0e9c976ebb4c31e6527fd99cb412320b2f0b3485ce4bb76086ee930d5cb43eed92618b138249c10361e1b051d8586c108e5d46ee30c25942a8a8740f630c55b43bc6d8610bde87ef4167e1ebd063a8e51c598a17950f5f85f542aaa2398ec30fee8510c198618b0d8786c124e3e0137a56218720c21ebd063b6c187b302d840e830f5104100190618aba831dc18ea39472d5d879d4598a1795053b85f549f9a1f2d0aaa85acc3cda162b0b959ebd43e660acb051a95febf743b3a15dd0c31d43d7a9ba19ca392ab3d74308bf0f5e831d4728e4aad05bb6ce863cca09650aa2bd7057b82fdc1735082394f74eeda10fc6b3703db4308bf47508283d43421e650fff874e42e725abb30bd87abc145ecc41049f93f342aea70430b59879d417de162b0eb59ebd42e46a701051e686863ccabea10b9c906ec145dbea18f32855bc2e72ebc10517b3104127d8ea18f328283c2e720a2f0b7eb7f03cd43ddc16110822fc141edaa13dd36ea869a4e0ce2ed50c28bd6c42ee210abaa248519421f330b5585dad41420ce3047192e9ced9a458305f7855bc127e56ed72a0855447e4d8ca18f328552c2e561e6d4850855bc178a1ee50f9687994127e56ed10839b0d4640e6501048c9751caff243750f57642863e5ab881049f682862ada1773048585f2c185616ab0bb5879d57642156f3152900b56242611d2b76b2904f5ea0bef0f7685c8d4e01bb218b5887994178a62a5201687cac11560aab065985acc3b661f0b0fa587b951a420bef3e66829a43d5e1ee10f528e61416218d218b58879942ada1de30b5282a94194a0a130fd885c6416861fa10fb1856645b0e0a5d254a6248612d641cd0eb56c4863cca287f6cc082fbc3d5e0ca50f7090124162216ad0bd08bcd3dc431e6505c2856142ade8e8105f76d8863cca17dd3d0a8211c3c361f5b13048d11cadda4fcd0b59875ad64420b850ac2a88842addb221f5e08238c2ade17235110e460417ddc2218b7e9ee9c141e08bf0f32855b43bc61fff6fe092cb42ade0b852d5d985ec2aea1e756620824fc9f9aebc10f9685acc3cda162b0eb585cacf5ea1f33051e85dad4e021f430b8e85c8c3c46501f32aa77f063cca17dd3d0a85e1c108e081b0f0d8596c147608bb0fad85cec4c12b3c10ab782e15d782fb81049f7af069f9a16b30eb58238c80ce0ce2d9e0c2594105279cd0b128306411321dd91e5f7f7075b821e64dee0daf34e5e9ddc18f3287e35db83cdc156e0c58ccf74dcdc19a23822fcc119f5c184b2820cc16663e010b138249c10361e1b051d8586c108e7a15200290d1cba8e0919068c826a4159257f919f58d06dfd821f8d30467fb063cca0a2f0ab782fbc157e1eaf05e287a14194a1ee5271697dd49e0a154b0ea587d2c3e660cb30ed982dcc2ee60c4b0bb5875cc3e160b2b055596e94f74a4ff4d160dcbb4e106ae00c160c259412ee43eb5060b6304188a081f7c6085f75498208e30b9187afde602bf40d260c25ac43765cacc260c5ccc4175f8c1f46099bb43d7dd8c1f06087afdd1831f2d11cc879b576820b550b9585b843e664ce0f060c7534ce7da0c18fc6831343d7eff41afdeafd0612ca09150ff29a624a6323b810bc38291c1036171b0b2d82b6c13f60b1b2b2161d063d7afb41863aa2e0376831e6d19a089c5336835a470aaf7ad0612ca61eb1dc09c20d0481f3418bc0858a4fef1d3418fffa6903268309b96ea078d06b48e163ed1a0c7ffc1292168f2d2385e3b7a830c154980775063d7a9c80cea0c2595f302165b04ad8206c3c361627067d8adfb2a8309d50bea795062cb6155b040d8346c2f0e093b5580765063cca0b85043b825bc3e9a1fd504fd82fec10360d1b05ad8556c4c12f980c0a0c799412ca15450aa6b3104420e32071b828599cf42a1739328089b64800a5d47058895fe43ace09673f9685d9b348317f70fcf9691c12bdca4184b2a46051d02171505f283054797e7a14d120d160c657a1e6cc120c2f94182a3cbede20c7994170a15850537a3a043dddcc418aa6b9104fde9f44184669d7fb68835a470b7f751063b821ec104da791066e0a7a14d220d809c2efdc441ad2385dfb088309652d23826e42b9dd841cdc0828ec3c76081b0f0d87fac2c4e0ac72f818eb0320830927144497c0b408309fb0bfd8206c2e36) (ReplayFast.packedGroup 6 0x175b0fad8206c14361e1b05ed828ec10f609fb046387bec2c361d830b7eb2ac4139e0d19065f83004bc0e1d4d0e989a7c43d521f01042aa55035ce30cbf5b38a39c6955a1f4d1f726d9c612ca15457338659c74ce2e671e5588273b4ce31ebd065f719c610021e650ab6b51c42a921d490fd385e5c101ed2710bc2b6ec411edd2718f32a1ac42fba30450f9c82fa41816160b0f0587ccc2d6609b30bb5822ac16d608755d50751c73762089504f38335c19be87b10eafb5ac43f6e43eb435885f74770270830bc39a6241036165b0bcab3ec42baa4cc30af7821d5124208e30b91bfd042ebdcfb18eafadec4728e17d4dbd8cee042f0e081b04fd82f543e9a1fb6c3d8c79942f0a154f6dd8c21d595c19bb18600875b5f5621e9504ca856542bce0ad70b6f82d7c3cca096505f1afac42d0a178505c28561410ee1d4f04b7877bc3d7aaeb10bea827ec3bf617fb040d8786c2e360b5b0f3d8589c19f60ac73513854ec4c121d83068c833f43d261fa50f8a87de4ce29beb1cf58821d5e5a19eb18f5eb2ac43a9daeb19f008589c103609fb0fa682f53ad630b1b4c3085c6d0f01a6b1868c95fe4123186b1843ab6743f563aab10b0b87f5de56208756a986aac610eaa930e558c21d5f4618ab1d958bcac610eab950d958c21d43ccad9312d238573c3e721f7759288ee042e7a1e3d384185e1c3f0e0c4705239a62410360a1b068d85c6c2cb60adb04fd87c1c138e15db0f7d82e1c2e0e0b1b04b287ddc3e9a43eb1b82bf4c42bca1fe55c9892d0b7e6316b10ef187d14118a08e70bab877dc2fee0b1f0ecf8297d0e62d340d398c25942a8a8700c398c7995566216850bc282edd3e221e4ed598eccc43c9e087544c882edb66631e650f9c8e2d49b8a584510dd8552b06631ebd6ca07f4c612ca1e457cc09964dd68236ed2dca734c7aa62e5314da0be8c4129dd531e220be8c4119de531ec989691d08820b2f38a3ae4c664b620baec98c558df46209cf55186a4c63cca09657f1882c5d226209b94098644c6174ec1315dd082f9b82631e654098ee8c414cdfe31d518a78c56c621576cf18c799412ca09b96d1882b3c2f0ab550db18fe8c4159e86310b9f798c612ca1715258e898230c631ebd25707e8c63ccaba318bc2a4143b463096504dc9769c159daa318f3282595006216850bc282e142b0a90315a188315c3cae155704dcab0c4ecf61f4d0f6b6b0c62cb6e541040d85e1cf429b43184b2b60c41a2a09b95a0085544169e1f4d30f589453b063b9510b27a20c4169da8318b59858ac16198831a1f5ac9443e9a30931dc0640c612ca1d971ebf826e595c18031e7e88259520a20c5704dcb5b443d7a1ed6e7e8c2595f7a2161504dcac14520a20b4f0fa68dbb58e023814fde8c3005ada2b9510beea4144ddda892105a78338c11c670831dc09a62573a21787052385d3c1036171b0bca879342cb60adb04fd82c6c17aa0cd50bc085adc12ca5fbd21f587f946bcdb9d18f96a8903b3a30c010eb6ab645ada209490ba487d241992086705cb87e5c3fee0c0f0b8787c3c3fdaeed132f3833dbdda316190a9d85c6c2ff6160f255682adbada30c010eb6bdd44112a1e9504ca856542bce08d7056b8203c3e3e0adf0b6fbcb463cca096505f19087416be17d504fd857ec3bf617fb040d8286c3c36171b05ad8589c16f61607067d82b1c2a763e010ec18560cc2020cfd061798a943d261ffd05e985abc12728f510f7082c4410ee1da1130485514116a1f15068c87d344a2a092d047c9b9531ea390510ea77dd463d62875105b885dc54ea1e751863a82f9b4ea30be7592882e9b0ea31eb149a882a442ae21d710bcb8335c2fae9051062bb284564a21d96c9a8f754416ae0bf70b8f8267d20a2f21104a777547b2a20acd05eb82c3c19beb95148288233b6aa317330559856cc3e6616b30ed985cac12d6cf90dca8c7ba595c1d951da28bc5442a7e1d5f5c28a25463dd2ed90f8a8c259594a21ee976c88775c1a1e6aa505b785cac2c8aa0410f998262c18960bb97448859dc3cca0c75682895c549ff6b0610b5f8a1fc123215af0ff7826a42e4663bae528f4945d0a216775928c31d53741d2518400825942ada0c95054a85a5411be1e6f0fdb879143e9a2f050bf2828542e2a9d40da28f0e456f22f8510eaf831d4728e4aad0fdb7e147d0a2b8518b6b8283d20a20b4ef428c31d4728e4aad065b8565d60a390510b5b741463a9a467ac828c79943e72a4c12ed385ccc156615b30f9985acc3b66172b67c8c23ac3b567a855d506de462d62156d0ef187b34139a0d0f046f87d3cd54a45a70b95822ac3e6616b304e585aacdf2a1f430f768757412ba1eb4e1c8c7ba5db2209650b3b85515d422153ef6c8eb84599c1ad91840085ac42c021e0104808228419420aa105d88269c2f4e0ce70f738305c9e4e0c670f748769d132316b104b28778c2a8ac7110fa282314198a0ac54f88aa8443cca096505f1a624414decc911f00baa442e721d390be7822bc2dfa3a6b36dd85ff43ffa5a813f5d7aa463cca156d0fff87b94cf821d4b05a58230c196616b30fc585eac3ad615790fb18338c2e3a0a5d051e732463cca162749308206c115e0a3b0e9c834643dca67c105648752c1186243ecc48ea245d12390411f006a2463cca089f063aa6184f40a672d58308560c115e341b0f7e87b843dca4dff04ec67c463cca0b850ac2829bc3ddebc413d0a8211c3c361f5b1304a46038e2308010b5887995e4220ca10550a8c4411ca0b1104b9826cc19561e6d0f96a05042fcda311c288879942fba1de7063a90fadc18261a70bf38f8043e5a92610f368259c19561d3904d9825cc162185118f32b0444162217390e9c8599c12ced1111f008779c3d7a4f2ce888c249d24c21e1b04239e85382230a730f39825cc3e6616b304d985dad7421ae118fff82a4416ae0bd7061b878dc3a6e159704b28551534221ebd0b6b6e8463ad60cab5d50668462daeea118fa6acd8354231ebd044f72846197e1ed77908c7ac43cca0be3657087dc42d8a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x85a98b58879951c1216334354666a62d621e6504b2a38242c661eb9055c828bc3d5ebaa90590882ec502a1733045982acc3e660cb30b5987b8414e6154b05458332c2b960beb047982c450d53f5010fd08c52375538aa9470476aa63cca8e090b1987b94104a6072c554dfa54eb4a16b30f399bdd325530965063aa72a58e0216150f0aafd042fceea28ce54d2f8ce626609b298c825943bca08150b0a82ae5a151e4a984b287ffc152215a705cb82d5c11ae0bd7061b878dc3a6ebf29068a858552151d0a99b828f3d3215315970b6b87d358153c7014738602a612ca09b96f946fca73e5216d6ef94c21d512a19f298f32a38242b2e1f4d739485a142f0a08570f5eacd83ce538e0965948313413ae0c7521f5bfd03b6531e65470487f1416861d78e594c799412ca8e090b19831d564a243eb0f5e8ee0410ea08571b82831157e82095704eb85c8c3e5a45a70f366d4a63cca156d0ef1a38242ac616335f14823b42f7a1fbd060982e7c18ea178904bb87d3487d6b2517e9887af410eab40106678dcfd0581be29f51485c7c11be1fdf108287edc3cca8e090ab1858cc3e9a0c756a38ac94487d60c4d1dc085d7d7e823704f514fd0a4133e21054514c799412ca8e090ab1859dc3e9a0c7521f5bf4c564a20b6f0f5e8ee04170a08751b8283115b001f4298ab68778d2f9217830fc18597c3cca8e090ab1858cc2f2a0c750bc4adf242fba1ebd0b9e878f491061ecf34c485e143e72176304b587ccc2e6620bb05bb87d344c12fd313151833bb6f9339473ce282ddb2f931795063abd32577921f8d0fa6b732377931e6547048558c2c66c2c97ee490fad64a21ebd1dc08dc142f12fab15fa0831342e9dfdc9860087ac43cca096505f1855d51c1216330b6287b14138a094f0f5e85514955a8b8153b8a810413f615fb05fd85fec2d3e166f040d8286c1a36171b062687fac1a0e178704438556c2a7623252ea3825d44db20d190fe7832bcaff20bc5049c827bcb92a1723065298c543ec6a70104a182d0d4b026b830bc087ccc2c42154b0658856243dc9c2c9c7048558c53f676836e64c5edc3cca8e090ab1858cc420a9bb0fa64c79951c121ee90bc2884157a92a2c10bdb830043cca09650fa68592596923b8125569efe4d72a779504fd82fec11221da10f308298410360d1b0bb087f3c3fd6155b059c85e05f3020be10410859bc195e0cb1048a831142b061d8304f787bf412fa8c00e5a4c30042f0e0a47040d85c6c3b3609fb058d832441122456505ea6f52618021eb10f328259417c68e090ab1afe242d8a1ec504e28571412e209130f9c85edc3e9ac049062685a7da49217dd1dc085cf43c7a17870fc38291c10360a1b0b8d8596c10f609fb0f838271c2b360c3b04dd82c6c17aa0cd50bc087f8412a228a71f9387d44151a09ef0574a960410720c230657831e43c8af900e924c21d43cca09650abaa38242c66467b3dfc827ec17f6081b068d87fac3cf616870ec385e1c2c4e155b542482454188a1e4523fc827bc2cde54ff0fe76a12612ca1d6d243d85c542b061d8313a687df45f020caee024c79951c12163365586fe263cca8e090ab1858cdf562d6b10fc6831353112352d126d9da0c3e721eb70bee8ee042e7a1e3d244185e1c3f0e084734c48206c14361e1b056d827ec140e1727061d826ec12f61e870f5385cec100e09270f8cae623eb137e950b59879cc11e6087530dd9da942e661f333c3d6e62618021eb104b282f8c17aa1635066a821d42f02ca892f8a87a4c16a6f689336687e1418c6ce890478824b412c208b4e744c26b47d7e5948fb44c79943bc68e090edb82ba484ae09b70f708329480da20bb05908a5ac502a5508e544c79942aea8e090ab1858cc2b6e4ea305e285b24417644ff0b9982acc3d661f330b59826cc1816178b0aa5829ac1a160b8b05f485ee4ff766f832f5d936542e3198898f32825951c1215630b1990fad64a2fd310bee8ee042e7a1e3d244185e1c3f0e0c471b829a62410360a1b068d831157e82165b056d827ec3e0e09c70aed87bec170e17070eb785fbc3e7244c34584c82ec2e6615b3340b87ccc3b660c0b0ed5a0c263cca156d470482c8c8dfe1eed0fe287724cdfeb9f0fa84c7ac417c615cd05e685f343e1e16df063f875fc3c261e770e9f87d3418ea8e090ab185e554212081b0bc38ee0539c1a109c7048558c140e1f0704e3986b3bc131e6547048558c2c660c757d58638263ccaf7710fffa28242bfe1f17049b87a3c10be167f047f877fc3aee21057a206a82618025ead0f58628263ccac6f152208799412ca5fc704af85ffc16fe0bff0f9b85bfc3dfe163f0aaf878fc116e0abf04cb85e3c3eee1f4d050885e25a6e21f39780482454162a17151f009c20c18ea6460f804e3fc412ca1ee95928834543bca08150b0a87ae415720b2f38a3882ec6e0a2fb521c163fc63cca09650bee87af4b1763b810b9e878f43e7237050b4285854188a1e4520f58247d27e21f6571f8831d5156193f1863ab17c3c7e31e650aba87d942aca1fc50be293a8c4176173304598f3ac3e660cb30f15877cc2c9a4ae50b7089cb38be3a1f10597b67c573e373bb393a767c63cca0b65065282a949d46086f105d8f3ac13265a7b0b7e9480343e316b10f329c51c2d9220bb5d0085ccc1566296b0f9985acc154a170b04798342c3f6217193ccb71bc618021e6504b2875b43bc60be304a485d243e920cc9043382e5c3f2e17f70ffb8303c2e1e1f0f064782a3c3b1e0b8f0fc79fbac2c1e0ab70fa682af4168a57db2893827dc3c720d150ef2826e43d720ab90bc4833dc15ee16f775b887614178a0ab314b585acc194a09a50475857dc1426771f22558264c2b4620b10f497ddc62f4e178929d375dc612ca1615273ab4c034ee31ebd57708dafde021fb718fd385e5c101ecae1047b7adc612ca09b90f5c833dc15ee20bb38a374dc610ea844179088573b46e309650633826e51321fd718f8f908758ce1dd71843ab34c33ae309654b38ab9c42e2a0c150f0a8982416b6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x210721d38933417aa165b0f2d8335410360a1b043a85e042c0e1f810f9a832d43f9a092d0ed08558411e2092f0b04a65a441760b210b9982acc2b663c810f9985acc3b660825053985c2c2a96172b04b5823cc1a1608eb0ed5b2d641622166d060f85d842e5a789ad11cc799412ca8e09476c878e41a2a161504dc87ae415720acf049782ebc2f0a173f063a85e5580920c4d04df90e9c3cb60a1b043aa65a43dc21607105d832d42e661da11166780e71db2a4597fec700e71c128ed95eec7ff6612ca97d90f1c826e42b720b4f0f32a38251db2178559ecb01232fb31e654704a77643dd217850f32a38242c668ed949ec87ed414ea90510f9cacf663f1a0c4d418c64f663cca8e090ab1858cd1db2c6715eecc7e34189aff18ceece3b65e5620b4ed6ecc30043d6216910f48858dc2e6e0965476c87b5c3e9a0c7548ec834542c2aaa090b2d8556c10360d1b0bc382fec77024aacc8ecca29d1db2165b04ad8206c3c3617870b1382b1c9b11eed9c76c82addeb320c76c76cc30043ada1fff044a87a54132a15950eca828743dce15e7046b82b5c101e0b1f0f8f82b7c2dbe15df0eef85f7c187e0a3f0640826042fda210504b2a382511b20d150b0a826e43a9e087705af87d3418eac049062687d7c17aab8d984fd82fec10360d1b05ad8556df70188d985afa436410ee1f4d406c643663cca8e090bc2a0cc43a9d80d98f32825951c1215630b19828452eb21d4f0f5e855147e0e0c4d7eb865d663cca8e090ab1858cc3dd21f397eb8a3824189a1f5f063ab796396b316b10f328778d1c1216330f7294eec2d4a0aa50b8c8284c3f6246492c96675663cca1de30fffa38242c6616c905e290eec3fd20c0b0f0587ccc136616ab05b5ac56442261f4305a1875f4142658e5179f6c5663cca1de34704858cca77616a50b8c8284c8c922f3eef2cc259417aaf80104fd857ec3bf60bfb040d8286c3c360d1b05ad820ec3d361607044382b1c2ab626097cc0bee058b02096f0af2877bc15d2dc590b7e8d17c939a15830beeab163b8b309830f9a878b49399ac598f32830bc753e16c905e28300d740277090b57691662d621e650ef1bb6642f621f4504628331411ce1d570efb8347c2b3e0c5f502c85e259f31a0598f32825951c1216850bc282e14176e1e4f49a0829bb9f338e0969cc87e34189a0bb7054fb5dc43cca8e090ab1858cdb8c21e4f0f9c8e2d4b7fe154b638087ccd09825284e9ccc25957b321e4f04dc879951c1216335f986f6663cca8e090b19accc3db33c19904bb859dc16eef599865b8769c2b2e09654704af8a43c7209b90adc87ae47afe21050fdba3825a3321f8d0626a7c642d6dd1998f32a38242c660c756eb87066612ca1f4d774c834542c2ac0a8cf4cc31359561ee998ab6ada6419da1e17041bad4a36d3321054514820042d621e654704858cdc132ec990f008240419420aa1044bb726418ce1785063aac94487d6c7015fa0821d42fce0c4d27937726612ca1ebd79b07b2661002156d5f14855243a92098f424c823ddf6e230450fdaa9cc309331e65470485e1418ea1e654704858cc87d6b2516938b1c04189abf410f077826610020d010580854dd3e51ff198f32828443e729f1984b2a38242ac68319063b8769c18ea76835f1485e54770217030f5c82ae42f0e08470f5b826dc10361e1b05038201c2c6a0cb5043aa65a43dc21da1213660c6725521de7049facfa5f0020875428c6b4663cca8e090b199ea142d561dab0f99876cc181615b3398e614673fd299a90f328778c2aea8e090ab1858cd40321721105d85ccc11660ab30f5987ccc196616b304d9821cc14e6178b0aa582a2c199615cb05f5823cc1a1608eb05c5ac86418f2e7e9130f85ee43dc221ed05888284d0b524e016d946c86612ca8e090ab1855bcc9ea1551064caf50417c643a73ce39e39c499a165b0f2da1da410360a1b041d874ec3d760bbb0f3d85a9c18f61f270f8ca0ea4be2a1eaf0f498e73c3ffa7e575e80b8c04c985a0198f32a38242c66996905179e77cef419fe98f32825951c1216330f2283114af420bef4bf4f1da5cfd31e650abaa38242ac61633105d8987c2e6668170ad4832943e660b6355006cfa63cca09650ab68778c2aea8e090b1985f7410ea91e9062295e8417de7343105d85ccc156615b30f9985acc3b660c0b04b5823ac3b5683090bb187d0c16861eed05099abfc3f5216a538ab647a612ca8e090ab1a66a477dafb6905f2830544c12930105ad8336c2ade081b0b8d8596c2e4e0b275174879942aea8e090b199084c178a16c9105d913fc2e660bef0f9987f44836e0c0b468068ba63cca156d0ef182f8c2aea8e090b19828bcf3be16fd105d85ccc11660ab30ad987ccc196616b30ed98302c2a960d2b0b95825ac3cd608eb0ed5b7da43d260b53050987f1416861763418485a8c16ba733eefb4c79943bc615754704858cc1326483505098250c155a17633332859b38ed399693cf161da63fa2505cfdb4c7ac43cca096505f1a38242c6643a73ce39e39c499a165b0f2d8256c10360a1b0f0d820ec3a761ebb05dd879ec2db60c7b0f9382b1dd2d2996905179e77c2ade15512f8a858949f0274c10f49665a7eb128e08f4b4c79951c121633059085c8441761733045982acc2b661f33065985acc3b660a730ab985bcc1816170b0aa585cac3f560a8b06658572c17d608f3068585b2c11d61dab051aa81a41a0683a90f57bd1a4145e1f194134822957a0243bb0ab7609a67bfe7709144585d841352b301058882fa4efd6289afa34c799412ca8e090b19aa1a413ca1625069282c942ade499d05f7a0c24d02da8698f58825943e2a39cf0432878b411e216512508681a62d62156d41d487abc2e32f3a90517bdea43f6216ad0b708f2d3ef531e650ab687ffc2aea1fa10412964b4fcf6159904be8327410a209830ebe827c43dfa6a86f9d4c79951c1216330b7e8260c2ffa1ffd610060ea63cca1de305f1a38242c661ee10588887b4142609930f49a16a416320a2f1bc088fb417dd) (ReplayFast.packedGroup 6 0x1de6ef62ecb156d8a1f970b8782a3c171e210570626db17658a86c57d62825fc2eee21054cdc61b17658a92c4fd62f6b14420acac4ed62e3b65658a1fbf522c854fb958bb2c54cdc855ddc189b2c58fffbd4242cfd92c58fff824dd5bb21d96e162c25943ffe8e09476cadd143f1a0c4d4c62823fcf6061f3f0477856fc730e36ed0bca87f55d1021551068a82054d3f998c5e46287efd59f21576e462c25951db2f9f904dcb83151452153ef062eb3e5ddb1a0c58fffa3b6412921fa70bcb82fdc161e088f0b478563c196ec19905076dd163ffeab4504a487e9c2f2e1df705fb82c3c111e168f0ac7a0a14141dab458fffaf51413ce0cd706078347c2e3e0cdf04ef82f7c107e82850eaf6f5163ffea5450ba282b9c2eae17f70f4fbd5163b3e1f9f052fa3b6548b2089ed2a2c20043cca09650fff855d51c121633476cbe11413fe15ff0b8b87c5c3c6e09370f478217c14fe167f0fbf823fc3aeeda850b428239419ca17850ac282e142d9e0a1f0477855443e7e94810fa685e541a2a08150b5c832e47dca39870fea854bc2f5e0c350aaa9a7f43f6a15bf27e69523492da1f2d2d5d87b8464b616b30f3a82c442c560b0d0bd09bfeb488b1d6d0b2a87a741419f845fa84ac1143b7a0d17051b8323c173e0cff414282cfb608bbf8505c182a5c166e1d8f0b2f82bfd050a08bedfc2ede14142e17d70b878267c3f7e097f4142854fb6f0b9d8543c285edc2eee1d970abbbbb630f0b1e6504b2a3825070a0ce705ab87d5c3fee179f0f2fb6a142f0a094f04dca3b657c520c9ec1c2e3614192e1d371082ab3e33b0b1eb105b885a5c174e8d8586008799412ca8e090ab1858cdb50a0ce50bc2bc6142b0208a10ad382c5c14ce09b973a8a6ec3e30b08010f32a38242c668ed97b42a7a142c0209a7048b821d546e19e85c76cab3e415220c3740548215bed0b0c010eb685d243e9208c9066485e9c172e1f970547a13e3b50b21050fffb92a5f90a08a104d385e9c19ce0c17048b85c5c192e1de74142e3b65db31fc858fffafbe5e90a08670ffb87c3c3d1eacf9055b7d21612ca1fff65fc87c5c126e085f0b3f823fc3e7e81050f1c834543bca16157842b01242d9df08584b287ffc3dd216b9065c854bc2f5e17950ebb8200418021e650fff855d51c121633476c87d34730e37051f72830d43faa1fb50aaa8c96cb57662a5385687b843cea0b110ed085e843f4220fb0b6082705da0a17811083856fc9f9a1f2d54187b4163cca1d6d0fffa38242c668ed904a882ac42cb61e5b040d8286c17761e7b044d82b042c5208190494823bc3f72161d05e282774acf6170506528287b020b09650fffa3b6577f21ee90bca875dc3e9a15451cc38dc146dda0c350fea87ed4c54a325b5902a2814868e5d470a978d06d180a70acc502c30051db2b804d902c30043ada8ed90ff58306c78762107040d8286c3c420a3b0f7d827543bba0918c602c30043cca1fff476cb1fe411de0bc5680285ebcf46ab805851d824ec8c3a081b068d8254416b6155b152385e03a00b08010600879943ffe8e090b19a3b643dc20b110bd087e8441f616c104e085e04acf609510652918754d620a1ee3fce3b642aa2461d28166efe63cca1fff4704858cd956216cee5fcc2f8dea1283f9054982c5d59f2f2f974fc87ba553f183f9f6fc879951c121633043aa4143dbf31eb104b2a3b65f3f209b972fc82dc5bc120be6f2fce3b6553f21f574be48327bf3f38ed905a78299c129e81f8f4fce27e5fdf1a9f9ed7c85cfdedf189f98fffa3b65809216cf04678299c129e0acf40fcc315ddb31fef9e02482d3b7df30be30fff87c4c112616970affab3e42eedf6f98f32a38242ac61633476caaac5bc121fb505a787b5d26c1daf98f32a38242ac61633476c831d55561f2f984b2a382413723d7f0bbb855dc3b2ebcf9601c85adb79f31e654704858cc10eab050d67cc30043ada99b90ba487d2411920cc90fcb82a3c171e84f98f4087fb42c1e1f4d063a85e541422d879687c87af53bc242ace87cc79951c121633067b9979c2f0a1f392e2b83134121e3bed04b2821d5eaf20be5060a87e244c120b5b0bad8206c143608bb0acd826ec47961fe1041c82bdc2dee99690f70882ec164221650b99822cc502a1f330659829cc2a960a8b06658572c17d6abb8fabcc799412ca8e090b199e39d71b24aad05ea85f742aaab179105da65a415ee79e304fb855457701b17984b282f8c2e6608b30559856cc3e660cb30b59876cc2e16154b069585cac12d60a8b04798342c11d61dab613c82bdc163216fd793c87a4c164adf6911e58329c1a3616baf93cc2f8c2c267e570b7b87b846f02ac78e13cc799417c68c7904c9830943d26cb59563cc57dc18c657a6c63cc79943bc615754704858cc14260aad0b368ed5c2c5a0cd3115a761e63cca09654704878e43bca08150b0a826e43d720ab9067b82bdc2dee1785602483134121ecbb9105d85ccc11660ab30f99832cc2d660a730aa582a2c199615cb05f5823cc11d608750f70aaee70b520b10e5dcc79951c127e950b59831cc3ce608f306858222c2d160b4b0435823ad5a329d5922a4827dc181615510f9982be42e66daa9043d83294103615f70f3d87f44160999b98f32825943ada0be34704ab76541720c4305218590c2bda0bed535c878e41a2a09b90adc8273c2f0ac049065f87e34189a0c750bcab32e43b7da6b9865f825951db21f4d063a85e541422f2b90aa287af46dda4aacf95cc79951c121633476c8273c2f0a1f394eb8831343b7ead810f0d87d6c4c12ccb98600a3b6410eac4b977c08dbb4420ea5812d21712e63cca09654704858cc3c8a0c4505778787d2fd21e654704858cd1db217dd458493d8b41731d6d05f1b80e418fa0a7d0b3ea88e42e7e1e654704858cc3e9a8631063a85e5495c20acf731885f742f0a9b394f4c826fb36731e6504b2a3b643e72cd39048a87f94130608c7066382b1c10360a1b0f0d87fac16b616db04ad877eccc85cd39860087ac43cca8e090b19a3b646dda))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x88e58f588799412ca0be30fffa38242c668ed95ba287e35658a1e39068a82c543bca08150b0a828442f2a88651f72bbe04f1ce43a712668841c6e0a165b0f2d8256c10360a1b0f0d87fec2d0e16db0b03876ed98ca1fb558d285544e8fa587d34fe87a4c3faa0b53140d85f7554ca20bb0b99822cc156615b30f99832cc2d661db30b858552c2e56096b05458792c11e60d0b0475876ad5cca152f0edca240416b2cb5935c485824e081ae658f58825943ffeb7450fc6acb14193208b927c082c642f5e08f10f70826b46f023eb5050f6a9963d6209650fffadd143f1ab2c54cb4854bc11724f810bd7823c42c1209ad3cda8fad4dc8e17e8e632c75b51db2b7450fc6acb146c6a0bd50b1a82354196a169d0b0e6e19730ca99690a97661963cca8e090b1983264f3bd88658600879943ada1fff0abaa38242c668ed95ba287e35658a3ee577c090e9c420e37050b2d8796c10360a1b05dd85a1c113617db063dbb6946c6aad0105ea823bc19aa08d5043a85e042c3a09513ab282585488a152f0f1682f142d92499d227f8287bdb4b0c010eb6a3b656e8a1f8d5962874d5634a155105069a7f410461fd50b0e8337411ba5889043c82be416820a5905546c6963cca1fff4704858cd1db29e01047760696180209650eb687ffd1db2b7450fc6acb14730e16cf0aa28dc1414223d4761628841c640e3025063c85e54ba8e1fd5066a823542f02161d04a8824a4ca021e19068a877941562ef810b2d8796c10360a1b04cd820ec17761e7b044d820442dd21fb9056087f443a6a09610f8285fd4111a789af452e8c95214ad0a50ad38279c152ecd24e852fbc95814990a585ab85c7c2cbecd24e052e3c952e4a17a705cb8303c3b1edec4f792c2e0c3a6e083f61e263c96122e0c3704ef82bfdbd899725c76cacb15e64a9b2561e28335c3f6ec1990eaf66c971db2b2c5059b82ddd833208bef992e3b65658a0a910acbb06642dada325c76cacb143b7a0d17051b8323c173e0cff522c82cfb9a4b0c010f588799412ca8e09476cadd14189ab2c561e28560411421ea104d08568416e20a17058b85a5c174e1fe705f385e25fc4af9f904dcaee83fc4b1e65470485e143e7280255d1285e5418ead6254cb48799bac4b8ed9596285bf4e82a0cb5198f9720c140dba258b90882ec2e660ab30f9985acc2ae616f30aa5834ac2e5616eb0479823ac2d621e650abaa38242c668ed95ba287e35658a1795063aac94477021787040d827ec140e0bd5045a832d42aaa1fcd04be85bf410ea1e670b36a31e42d5a0c25142f986543f6180258f32825951c121633476cadd143f1a1e39068a858543d721e674cb4882eda6021733055985e1c3e6616b3040d85c2c2f16154b0685823ac2cb60ab17cc0b16042b226e7ae1e2c25951c128ed95ba283135658ad1c5067387d5c3fee179f0f2f85edc2d3e0c9f5f14834542c2a8ed95ba287e35a602178705238206c2e36165b058d921eba38b8ed95962b7b14134e17a7048b8325d48b2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1dab3d42a0c242ec60b430fa19abfc3dda15650fd49c55befcb1e6504b2875b51c121563476cadd143f1ab2c50f9ca57942e2a0be5060a87e244c1293011e5f82d6c3eb6b1a5040d8786c2cb609fb2b9682f5419aa08d532ff85874514e1e9d054687a355b0195e5860087ac43ada0be30fffa3b656e8a1f8d59628fb95df0278e721d389334420e37050b2d8796c10360a1b04ed87fec2c0ed2e51b1a82f5598ca0cd5046a8768410ea17810b0e8254412c215615222823c42a5e1e2d0ee8a65a43d2620bb14d485ccc2ec222cce972c7ac412ca0be30fffa3b656e8a1f8d596287ed5634a15513a3e94c0c3d2616250f12854bc11e299690b048774453520b210b90882ec6d0217610b9987e844599) (ReplayFast.packedGroup 2 0x1fff5962ad8542e8a0ae70bab85fddea89b6158f3287ffd1c12b7450626a8315d14a09ff0aff85c5c3e2e1e37049b87a3c10be0bdf053f87dfc11fe7b030f9f856fd782a178940d26f0563cca8e090f7485e142f1288e504b287ffc2f2af7e50f228311411de0a1f0f3287ffc3e72b8650f32855b51c121633105d85ccc2b661f330ed98302c12d6))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| pos 12 ||| pos 36 ||| pos 38 ||| neg 39 ||| neg 48 ||| pos 68 ||| neg 102 ||| pos 103 ||| neg 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 12 ||| pos 36 ||| pos 38 ||| neg 39 ||| neg 48 ||| pos 68 ||| neg 102 ||| pos 103 ||| neg 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 12 ||| pos 36 ||| pos 38 ||| neg 39 ||| neg 48 ||| pos 68 ||| neg 102 ||| pos 103 ||| neg 106)) (b8 : f 8 = true) (b12 : f 12 = false) (b36 : f 36 = false) (b38 : f 38 = false) (b39 : f 39 = true) (b48 : f 48 = true) (b68 : f 68 = false) (b102 : f 102 = true) (b103 : f 103 = false) (b106 : f 106 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 24, 72, 76, 79, 97, 136, 205, 206, 213] := by
    by_contra hno
    have : (neg 8 ||| pos 12 ||| pos 36 ||| pos 38 ||| neg 39 ||| neg 48 ||| pos 68 ||| neg 102 ||| pos 103 ||| neg 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 24 ||| 2 ^ 72 ||| 2 ^ 76 ||| 2 ^ 79 ||| 2 ^ 97 ||| 2 ^ 136 ||| 2 ^ 205 ||| 2 ^ 206 ||| 2 ^ 213).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h24 : (2 ^ 24 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h76 : (2 ^ 76 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h205 : (2 ^ 205 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h24, h72, h76, h79, h97, h136, h205, h206, h213]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 24/2=12 by decide, show 24%2=0 by decide] at ek; simp [b12] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 205/2=102 by decide, show 205%2=1 by decide] at ek; simp [b102] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek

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
  have b12 : CertH5.Sinz.extAssign p w 12 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, true, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b102 : CertH5.Sinz.extAssign p w 102 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed32Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b12 b36 b38 b39 b48 b68 b102 b103 b106


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 :=
  (Packed32Bank.R0.main Packed32Bank.L0Proof Packed32Bank.L1Proof)

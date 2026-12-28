import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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


namespace Packed34Bank.R0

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(46,true,true),(61,true,false),(31,true,true),(55,true,true),(41,false,false),(52,true,false),(47,true,true),(41,true,false),(42,true,true),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(46,true,false),(61,true,false),(31,true,true),(55,true,true),(41,false,false),(52,true,false),(47,true,true),(41,true,false),(42,true,true),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (46 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed34Bank.R0

namespace Packed34Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 745539)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210971) (leaf 4210947)))) (.fork (.fork (leaf 26) (.fork (leaf 2) (leaf 131781917195880447467733156))) (.fork (leaf 134705812644067) (.fork (leaf 1193447346517305449837751713954) (leaf 131177380490088539141456018))))) (.fork (.fork (.fork (leaf 4555235) (.fork (leaf 4522419) (leaf 4424117))) (.fork (leaf 4563499) (.fork (leaf 4530727) (leaf 4432411)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4505987) (leaf 4407683))) (.fork (leaf 226) (.fork (leaf 4292891) (leaf 4301323)))))) (.fork (.fork (.fork (.fork (leaf 4276483) (leaf 11275034664)) (.fork (leaf 11274838056) (.fork (leaf 11274772520) (leaf 15771992108)))) (.fork (.fork (leaf 129363770408741611182047396) (.fork (leaf 138004481728683) (leaf 138004616012003))) (.fork (leaf 250) (.fork (leaf 128108474212521) (leaf 128108608643239))))) (.fork (.fork (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552961672) (leaf 4473257))) (.fork (leaf 4407779) (.fork (leaf 4497955) (leaf 4489617)))) (.fork (.fork (leaf 4424081) (.fork (leaf 4489627) (leaf 4473219))) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 955748349207967563039883952259) (leaf 112710479126669))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112709673787525) (leaf 113810124972175)) (.fork (leaf 113809185431687) (.fork (leaf 120900256599719085723451528) (leaf 120900256599719085723467912)))) (.fork (.fork (leaf 154) (.fork (leaf 130) (leaf 117273036364967636236304517))) (.fork (leaf 125907840311429) (.fork (leaf 4440453) (leaf 4465183))))) (.fork (.fork (.fork (leaf 4456857) (.fork (leaf 4424089) (leaf 99135754527527676485877768))) (.fork (leaf 56630687899719) (.fork (leaf 123318403422882320981590152) (leaf 99516071190661)))) (.fork (.fork (leaf 129966536164050399005032590) (.fork (leaf 96216999387271) (leaf 100617059360903))) (.fork (leaf 128759233702948603344208010) (.fork (leaf 4407727) (leaf 4407723)))))) (.fork (.fork (.fork (.fork (leaf 136904835899561) (.fork (leaf 4424105) (leaf 4506025))) (.fork (leaf 4522393) (.fork (leaf 123318403422882320981606536) (leaf 100616656707719)))) (.fork (.fork (leaf 100615582834823) (.fork (leaf 91819355463811) (leaf 136904835915945))) (.fork (leaf 86322065875085) (.fork (leaf 120899075936032527735685256) (leaf 87421443301511))))) (.fork (.fork (.fork (leaf 83022725570691) (.fork (leaf 4407707) (leaf 99135754491495030974873608))) (.fork (leaf 62129453998121) (.fork (leaf 62128917192777) (leaf 137826103698209809360257160)))) (.fork (.fork (leaf 125907840344261) (.fork (leaf 114912724066449) (leaf 111225898279994892218925104))) (.fork (leaf 62129722466349) (.fork (leaf 62128917192781) (leaf 87421577519247)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136904835915977) (leaf 136904835899593)) (.fork (leaf 4473289) (.fork (leaf 137826103698209809360273544) (leaf 109411541508227)))) (.fork (.fork (leaf 109411004637315) (.fork (leaf 4506057) (leaf 4473241))) (.fork (leaf 87420906365063) (.fork (leaf 108311895646339) (leaf 81923079708803))))) (.fork (.fork (.fork (leaf 108311358775427) (.fork (leaf 4227401) (leaf 4235779))) (.fork (leaf 13422362691) (.fork (leaf 548923) (leaf 54430590853123)))) (.fork (.fork (leaf 54430456635395) (.fork (leaf 98) (leaf 13422362683))) (.fork (leaf 13422518344) (.fork (leaf 8255332411) (leaf 8255332443)))))) (.fork (.fork (.fork (.fork (leaf 122) (.fork (leaf 97926681115943859833552900) (leaf 61029808365639))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 62129722662957) (leaf 111225898279995991730552880)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4227441) (leaf 4227397))) (.fork (leaf 4366867) (.fork (leaf 4342019) (leaf 110511187435657))))) (.fork (.fork (.fork (leaf 92919001391241) (.fork (leaf 88255274414894044026257412) (leaf 35737953542185))) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347790445215167578120) (leaf 61029808365607)))) (.fork (.fork (leaf 99135754527527676485861384) (.fork (leaf 53332287348809) (leaf 59930162520133))) (.fork (leaf 4227369) (.fork (leaf 4227365) (leaf 62126769446953))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67626341195803) (leaf 95117487743109)) (.fork (leaf 86321931657349) (.fork (leaf 96217938927759) (leaf 66528037642341)))) (.fork (.fork (leaf 66528037642343) (.fork (leaf 128154696997159993552978056) (leaf 96218610196615))) (.fork (leaf 62129722662989) (.fork (leaf 62129856897103) (leaf 114912858316945))))) (.fork (.fork (.fork (leaf 112434676543674628493180980) (.fork (leaf 66524816023605) (leaf 113643749955258445950943320))) (.fork (leaf 113643749955258445145505848) (.fork (leaf 65428391780451) (leaf 110016824868412175078228012)))) (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 37934023614467) (leaf 55530236715013))) (.fork (leaf 42336097181701) (.fork (leaf 37935634227203) (leaf 4227437)))))) (.fork (.fork (.fork (.fork (leaf 4227373) (.fork (leaf 4211043) (leaf 128108608430249))) (.fork (leaf 127004935774343) (.fork (leaf 66528440279127) (leaf 111225898279995991999184976)))) (.fork (.fork (leaf 90719709601923) (.fork (leaf 4473315) (leaf 95118293082253))) (.fork (leaf 106115691307167) (.fork (leaf 192) (leaf 128108474425541))))) (.fork (.fork (.fork (leaf 4227449) (.fork (leaf 4210999) (leaf 4227381))) (.fork (leaf 4260209) (.fork (leaf 4268551) (leaf 4243757)))) (.fork (.fork (leaf 90673421238059478307651620) (.fork (leaf 81000833945388945089052676) (leaf 4227337))) (.fork (leaf 129968307114532419996532878) (.fork (leaf 124527476834463938610626700) (leaf 106115557073053))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121510062301381) (leaf 140244250521373594172883144)) (.fork (leaf 113811198713999) (.fork (leaf 1843297) (leaf 1974385)))) (.fork (.fork (leaf 117877573070759544562450567) (.fork (leaf 131405666967751) (leaf 112711552868493))) (.fork (leaf 4489681) (.fork (leaf 4440477) (leaf 4407687))))) (.fork (.fork (.fork (leaf 4456873) (.fork (leaf 125905692598437) (leaf 95119098552453))) (.fork (leaf 66528440279095) (.fork (leaf 129361999467265690067828876) (leaf 4440493)))) (.fork (.fork (leaf 4456849) (.fork (leaf 123317222723171364021371016) (leaf 103914386186389))) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1109271653573455062324326301856) (leaf 105015105872015)))))) (.fork (.fork (.fork (.fork (leaf 95119232770189) (.fork (leaf 4456879) (leaf 4440547))) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 141304358969537) (leaf 141304224751809)))) (.fork (.fork (leaf 4325697) (.fork (leaf 4334095) (leaf 792320313167227029817276104736))) (.fork (leaf 4309361) (.fork (leaf 90673421238059478307651596) (leaf 4243725))))) (.fork (.fork (.fork (leaf 4260161) (.fork (leaf 4227393) (leaf 40133852209157))) (.fork (leaf 40133852209159) (.fork (leaf 86321394720901) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 152334099125940578019901624) (.fork (leaf 4489723) (leaf 4424185))) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 4260143))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 4424169)) (.fork (leaf 147498100659037338362216616) (.fork (leaf 20341569134595) (leaf 22541666164741)))) (.fork (.fork (leaf 22541666164743) (.fork (leaf 4276521) (leaf 4292929))) (.fork (leaf 53330676293657) (.fork (leaf 114912858284177) (leaf 93696104730989123407855654))))) (.fork (.fork (.fork (leaf 89464347826477860678582308) (.fork (leaf 151729562424653919393988822) (leaf 140204578889951))) (.fork (leaf 125132013540254747425161358) (.fork (leaf 132386453901671256282251414) (leaf 131177380490087439629828242)))) (.fork (.fork (leaf 119307280507029) (.fork (leaf 4260137) (leaf 100615985504407))) (.fork (leaf 62129454227497) (.fork (leaf 139104933028069) (leaf 140204444672183)))))) (.fork (.fork (.fork (.fork (leaf 99516339658901) (.fork (leaf 89464347826477860678565896) (leaf 55528357437477))) (.fork (leaf 79791760533807327459983364) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 137825513366366805143617672) (.fork (leaf 136351522422836) (leaf 136351656640566))) (.fork (leaf 100067638165556) (.fork (leaf 136353669906516) (leaf 131781917195880447467733140))))) (.fork (.fork (.fork (leaf 17248559293) (.fork (leaf 152334099125940578825207992) (leaf 4555257))) (.fork (leaf 4440501) (.fork (leaf 4538777) (leaf 16308944950)))) (.fork (.fork (leaf 16308928564) (.fork (leaf 16644989048) (leaf 138005018599603))) (.fork (leaf 138005287166179) (.fork (leaf 138005152948451) (leaf 4424137)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 4210991)) (.fork (leaf 106114751733905) (.fork (leaf 129363770408741611182047372) (leaf 126945623585576177102004386)))) (.fork (.fork (leaf 106114751766673) (.fork (leaf 21441080778755) (leaf 4292961))) (.fork (leaf 90673421238059478307602444) (.fork (leaf 4276601) (leaf 143871470702081848601378972))))) (.fork (.fork (.fork (leaf 10671595675) (.fork (leaf 17043571204103) (leaf 8246941245443))) (.fork (leaf 4243789) (.fork (leaf 127550160291368085226799238) (leaf 106114751783081)))) (.fork (.fork (leaf 128154696997156145060937864) (.fork (leaf 62129454243881) (leaf 90068884532267569981440010))) (.fork (leaf 4210987) (.fork (leaf 4292977) (leaf 29140078370853)))))) (.fork (.fork (.fork (.fork (leaf 35738221977645) (.fork (leaf 39035280089091) (leaf 106390194929469984315408416))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 69826572574823) (leaf 4358523)))) (.fork (.fork (leaf 4276579) (.fork (leaf 4342043) (leaf 53330676293661))) (.fork (leaf 53330676293663) (.fork (leaf 4292987) (leaf 69826572574767))))) (.fork (.fork (.fork (leaf 62129856897071) (.fork (leaf 129363770354696766184784012) (leaf 12953559217))) (.fork (leaf 129363770408739961713229964) (.fork (leaf 139035177055746581992079500) (leaf 112713432342661)))) (.fork (.fork (leaf 4440525) (.fork (leaf 4424141) (leaf 106113677893777))) (.fork (leaf 106113677910161) (.fork (leaf 4440475) (leaf 4456911))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407759) (leaf 139639713752531290929283214)) (.fork (leaf 113812943986823) (.fork (leaf 84628054252200188107210760) (leaf 53332287348761)))) (.fork (.fork (leaf 47830433718279) (.fork (leaf 84628054252200188107194376) (leaf 15944596496389))) (.fork (leaf 56627600613383) (.fork (leaf 24741763391493) (leaf 4211067))))) (.fork (.fork (.fork (leaf 24740957921293) (.fork (leaf 24740152582149) (leaf 82209907429036952849055752))) (.fork (leaf 82209907429036952849072136) (.fork (leaf 4227345) (leaf 4342033)))) (.fork (.fork (leaf 69825498701855) (.fork (leaf 59930162520101) (leaf 4325729))) (.fork (leaf 110511187370119) (.fork (leaf 110511187370117) (leaf 15944059559941)))))) (.fork (.fork (.fork (.fork (leaf 106113677861009) (.fork (leaf 136903761928345) (leaf 4276505))) (.fork (leaf 69827243663455) (.fork (leaf 106113677893785) (leaf 106113677910169)))) (.fork (.fork (leaf 13745036271623) (.fork (leaf 13745036271621) (leaf 22541129293829))) (.fork (leaf 22541129293831) (.fork (leaf 4358513) (leaf 82209907429036952849072140))))) (.fork (.fork (.fork (leaf 64328745918563) (.fork (leaf 113643749955257345633878072) (leaf 66526963769369))) (.fork (leaf 66524816023577) (.fork (leaf 69825498701911) (leaf 53332690001951)))) (.fork (.fork (leaf 16644923512) (.fork (leaf 66526963769431) (leaf 144476007398866557538582734))) (.fork (leaf 118210990497927) (.fork (leaf 4407775) (leaf 4407711)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 78582687194285503361908741) (leaf 15772008494)) (.fork (leaf 129968307114532419996565646) (.fork (leaf 51129237069845) (leaf 69826572574799)))) (.fork (.fork (leaf 59930430972003) (.fork (leaf 57731273482311) (leaf 111225898279995991998988336))) (.fork (leaf 100949364581849158054887438) (.fork (leaf 43432789811215) (leaf 43431850270727))))) (.fork (.fork (.fork (leaf 61029271330831) (.fork (leaf 40133315338247) (leaf 7147429601283))) (.fork (leaf 62129454227529) (.fork (leaf 62129454243913) (leaf 69825498701903)))) (.fork (.fork (leaf 129968307114532419996565670) (.fork (leaf 106115691372719) (leaf 100617059377319))) (.fork (leaf 79791760605869320014209030) (.fork (leaf 469803011) (leaf 79791760605869320014209028)))))) (.fork (.fork (.fork (.fork (leaf 12953575613) (.fork (leaf 53332555702301) (leaf 83572547584016))) (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 100065759117336)))) (.fork (.fork (leaf 106115288719529) (.fork (leaf 106115288604825) (leaf 109960827043856))) (.fork (leaf 109961363914776) (.fork (leaf 95669054717996) (leaf 106114751766697))))) (.fork (.fork (.fork (leaf 13422977096) (.fork (leaf 9866182672) (leaf 12953559201))) (.fork (leaf 129363770408741611181998220) (.fork (leaf 125905424130181) (leaf 4522489)))) (.fork (.fork (leaf 152333840858011647692439736) (.fork (leaf 16308863020) (leaf 140204444672215))) (.fork (leaf 136905775440087) (.fork (leaf 13087408144) (leaf 13423370312))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005338443943) (leaf 4440451)) (.fork (leaf 128154696961127348041973896) (.fork (leaf 138001260044443) (leaf 138001394393243)))) (.fork (.fork (leaf 4211019) (.fork (leaf 99740291233317385788735498) (leaf 4325755))) (.fork (leaf 4309323) (.fork (leaf 59929625469003) (leaf 91277957943850287122169894))))) (.fork (.fork (.fork (leaf 90068884532266470469812234) (.fork (leaf 151125025714356761367576756) (leaf 16980598971))) (.fork (leaf 135805190037671) (.fork (leaf 99517413531813) (leaf 4424181)))) (.fork (.fork (leaf 148707174052606756505026764) (.fork (leaf 4440557) (leaf 139639713815581685712470158))) (.fork (leaf 127008828350631) (.fork (leaf 17248559265) (leaf 134706081079523)))))) (.fork (.fork (.fork (.fork (leaf 15504023779) (.fork (leaf 131407143526567) (leaf 14698528846))) (.fork (leaf 53332690001999) (.fork (leaf 151729562420147570182111414) (leaf 152334099125940578825339064)))) (.fork (.fork (leaf 136903762043081) (.fork (leaf 149311710749391465442230478) (leaf 122712686017380005652349062))) (.fork (leaf 132386453901671256282251430) (.fork (leaf 142057860602720521998090390) (leaf 134702322573461))))) (.fork (.fork (.fork (leaf 142661511833270045606740120) (.fork (leaf 131407143526599) (leaf 135805726941411))) (.fork (leaf 130306155323589) (.fork (leaf 130307497500845) (leaf 56629748359175)))) (.fork (.fork (leaf 4276553) (.fork (leaf 12644987756547) (leaf 84628054252200188107210772))) (.fork (leaf 4227353) (.fork (leaf 4362543153) (leaf 137221566992414602499211398)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135804250415303) (leaf 1957999)) (.fork (leaf 1220629) (.fork (leaf 14698479688) (leaf 1777753)))) (.fork (.fork (leaf 130307497681093) (.fork (leaf 1876069) (leaf 128759233702949702855835786))) (.fork (leaf 14698086424) (.fork (leaf 12953575585) (leaf 1318945))))) (.fork (.fork (.fork (leaf 1712209) (.fork (leaf 120900256599710839184916616) (leaf 1089541))) (.fork (leaf 4522457) (.fork (leaf 4440565) (leaf 4407799)))) (.fork (.fork (leaf 4407791) (.fork (leaf 4407767) (leaf 4407751))) (.fork (leaf 4407735) (.fork (leaf 4407703) (leaf 1941613)))))) (.fork (.fork (.fork (.fork (leaf 17114816731) (.fork (leaf 16980599003) (leaf 14698143899))) (.fork (leaf 1794163) (.fork (leaf 1794115) (leaf 1794083)))) (.fork (.fork (leaf 1794067) (.fork (leaf 1794059) (leaf 16846119099))) (.fork (leaf 138003407790235) (.fork (leaf 138003407855771) (leaf 138003676356763))))) (.fork (.fork (.fork (leaf 2089087) (.fork (leaf 110621361574202983892762670) (leaf 12550783022))) (.fork (leaf 91276186993368266130636814) (.fork (leaf 52228882915343) (leaf 52231030431771)))) (.fork (.fork (leaf 4309291) (.fork (leaf 4260207) (leaf 4243835))) (.fork (leaf 113263388508236) (.fork (leaf 62126769446959) (leaf 1826911))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140202699514015) (leaf 13825064979)) (.fork (leaf 1531923) (.fork (leaf 4362477601) (leaf 113261375242286)))) (.fork (.fork (leaf 13825957966) (.fork (leaf 14227767355) (leaf 13825064971))) (.fork (leaf 1531915) (.fork (leaf 12550602776) (leaf 53332689936415))))) (.fork (.fork (.fork (leaf 13691740236) (.fork (leaf 1531963) (leaf 1695823))) (.fork (leaf 116562057658446) (.fork (leaf 122608365592731) (leaf 134804600693310393056346270)))) (.fork (.fork (leaf 139101174472877) (.fork (leaf 17114833147) (leaf 138430640403998419151503498))) (.fork (leaf 103915460010125) (.fork (leaf 13825368142) (leaf 1532019)))))) (.fork (.fork (.fork (.fork (leaf 13825065027) (.fork (leaf 1531971) (leaf 14227767331))) (.fork (leaf 1892455) (.fork (leaf 127005875314855) (leaf 1368103)))) (.fork (.fork (leaf 4489675) (.fork (leaf 4456895) (leaf 4424145))) (.fork (leaf 4424129) (.fork (leaf 16309190740) (leaf 91277957943850287122169870))))) (.fork (.fork (.fork (leaf 69823350956079) (.fork (leaf 4407803) (leaf 109962840309806))) (.fork (leaf 113263120072776) (.fork (leaf 99135754527527676485877828) (leaf 59929625468997)))) (.fork (.fork (leaf 100344827885064449117683724) (.fork (leaf 97926681115941660810297348) (leaf 4325659))) (.fork (leaf 1302559) (.fork (leaf 80999653353768227677749252) (leaf 4227405))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227341) (leaf 6913040483)) (.fork (leaf 116559910174766) (.fork (leaf 108807751456828358694338600) (leaf 4227433)))) (.fork (.fork (leaf 57731139264581) (.fork (leaf 35738356146207) (leaf 100344827939109294114947140))) (.fork (leaf 4260193) (.fork (leaf 105015105904783) (leaf 4489665))))) (.fork (.fork (.fork (leaf 93089501971846011145191444) (.fork (leaf 92487031319406406267060242) (leaf 55530505183301))) (.fork (leaf 4243811) (.fork (leaf 99135164195684672269221896) (leaf 79790579942186610048679940)))) (.fork (.fork (leaf 113259898847256) (.fork (leaf 95667712540696) (leaf 14228611156))) (.fork (leaf 14698578004) (.fork (leaf 116561923440716) (leaf 13423304776)))))) (.fork (.fork (.fork (.fork (leaf 112163608428616) (.fork (leaf 14698512460) (leaf 140200686117039))) (.fork (leaf 53330676293649) (.fork (leaf 116559507521576) (leaf 16644530296)))) (.fork (.fork (leaf 12550733864) (.fork (leaf 138001528610971) (leaf 140204444672231))) (.fork (leaf 127007083520135) (.fork (leaf 136350717116456) (leaf 92369177608216))))) (.fork (.fork (.fork (leaf 12550537232) (.fork (leaf 16308879406) (leaf 94567664025616))) (.fork (leaf 10939924496) (.fork (leaf 13423108168) (leaf 154147487882384119948886206)))) (.fork (.fork (leaf 4555259) (.fork (leaf 4538779) (leaf 10201751576))) (.fork (leaf 123318403422878472489566344) (.fork (leaf 85222285795459) (leaf 85222151577731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 40134925950981) (leaf 93091568025196665124454420)) (.fork (leaf 112434676557187077582389332) (.fork (leaf 92919001325703) (leaf 92919001325701)))) (.fork (.fork (leaf 136905775440055) (.fork (leaf 4260151) (leaf 93694038668630720082395158))) (.fork (leaf 67624193450011) (.fork (leaf 67624059232283) (leaf 92368640737296))))) (.fork (.fork (.fork (leaf 4555177) (.fork (leaf 4538825) (leaf 137826103698205960868233352))) (.fork (leaf 13087719478) (.fork (leaf 13087653934) (leaf 13087604776)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 124807791796355) (leaf 135804116066455))) (.fork (leaf 16643981427) (.fork (leaf 136902151184537) (leaf 10201489432)))))) (.fork (.fork (.fork (.fork (leaf 9060786307) (.fork (leaf 35737953558581) (leaf 42332338626565))) (.fork (leaf 116561655005256) (.fork (leaf 110512261111943) (leaf 110512261111941)))) (.fork (.fork (leaf 4407731) (.fork (leaf 30238650343447) (leaf 35738356211743))) (.fork (leaf 745507) (.fork (leaf 483363) (leaf 54429248413699))))) (.fork (.fork (.fork (leaf 54428443107331) (.fork (leaf 106115288703145) (leaf 35737953558553))) (.fork (leaf 110510650499207) (.fork (leaf 110510650499205) (leaf 29139004497941)))) (.fork (.fork (leaf 47832447000599) (.fork (leaf 92918464454791) (leaf 92918464454789))) (.fork (leaf 84122371432583) (.fork (leaf 84122371432581) (leaf 12214755382)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 21442020302851) (leaf 4243821)) (.fork (leaf 88255274378863047984037892) (.fork (leaf 20342374440963) (leaf 93091568025198314593337364)))) (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 40134925950983) (leaf 25839664226311))) (.fork (leaf 59929625468941) (.fork (leaf 12080537652) (leaf 125907571875973))))) (.fork (.fork (.fork (leaf 118207768879239) (.fork (leaf 118208171548823) (leaf 127007486189767))) (.fork (leaf 47833655336967) (.fork (leaf 113810124955783) (leaf 59927477723173)))) (.fork (.fork (leaf 54428308889603) (.fork (leaf 10200743955) (leaf 84626873552489231146975240))) (.fork (leaf 14844950634499) (.fork (leaf 14844816416771) (leaf 127550160291364786691915910)))))) (.fork (.fork (.fork (.fork (leaf 4407719) (.fork (leaf 4424109) (leaf 35737953558569))) (.fork (leaf 120900256599719085723467916) (.fork (leaf 4227421) (leaf 105181121517887267174711324)))) (.fork (.fork (leaf 14227767363) (.fork (leaf 125905692565637) (leaf 112711552835717))) (.fork (leaf 69827243728991) (.fork (leaf 4260169) (leaf 6778806339))))) (.fork (.fork (.fork (leaf 51131384569883) (.fork (leaf 69827243532351) (leaf 4243805))) (.fork (leaf 3959660571) (.fork (leaf 139035177109791426989293708) (leaf 55531981545509)))) (.fork (.fork (leaf 55528088969221) (.fork (leaf 114912858317001) (leaf 136349106503696))) (.fork (leaf 35738356211759) (.fork (leaf 12953460897) (leaf 4407807))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738221977629) (leaf 69823350956087)) (.fork (leaf 140200686117023) (.fork (leaf 135805190037703) (leaf 139104127393965)))) (.fork (.fork (leaf 4489643) (.fork (leaf 42333143965709) (leaf 56631493189671))) (.fork (leaf 132384387839312852956790934) (.fork (leaf 40133315338245) (leaf 134705544192165))))) (.fork (.fork (.fork (leaf 11545744547843) (.fork (leaf 4309265) (leaf 51129237069837))) (.fork (leaf 88859811120685952352403462) (.fork (leaf 21441483431939) (leaf 136905641205941)))) (.fork (.fork (leaf 139104933028021) (.fork (leaf 84628054144109948558278664) (leaf 15944730714125))) (.fork (leaf 47830836387863) (.fork (leaf 81000834017453136196747268) (leaf 116557896908816)))))) (.fork (.fork (.fork (.fork (leaf 12645390409731) (.fork (leaf 116558433779736) (leaf 14228217940))) (.fork (leaf 116560447045686) (.fork (leaf 4227333) (leaf 128154696997159993552978084)))) (.fork (.fork (leaf 109963377180726) (.fork (leaf 13422911560) (leaf 1351717))) (.fork (leaf 1417261) (.fork (leaf 97926681115943860034904130) (leaf 35737953443865))))) (.fork (.fork (.fork (leaf 4227445) (.fork (leaf 16643981331) (leaf 16643981323))) (.fork (leaf 10200743947) (.fork (leaf 13087473688) (leaf 16644595832)))) (.fork (.fork (leaf 69827109511255) (.fork (leaf 103367511405016791359471638) (leaf 4260183))) (.fork (leaf 35738221912093) (.fork (leaf 113643749955258445950812216) (leaf 2348851203))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54428711542787) (leaf 94300641405253634983526424)) (.fork (leaf 16309092424) (.fork (leaf 16308633616) (leaf 16308830248)))) (.fork (.fork (leaf 16309125196) (.fork (leaf 1990803) (leaf 1990795))) (.fork (leaf 109962437656616) (.fork (leaf 134702322458773) (leaf 13087703092))))) (.fork (.fork (.fork (leaf 15504007363) (.fork (leaf 13087334531) (leaf 1925315))) (.fork (leaf 1794243) (.fork (leaf 1597627) (leaf 1597587)))) (.fork (.fork (leaf 1597579) (.fork (leaf 106115557138605) (leaf 11543863340))) (.fork (leaf 12080734260) (.fork (leaf 11275427880) (leaf 94018647187587)))))) (.fork (.fork (.fork (.fork (leaf 85221614641283) (.fork (leaf 118211393167559) (leaf 146289027247455171178430628))) (.fork (leaf 125906229502117) (.fork (leaf 52228882915351) (leaf 13422362643)))) (.fork (.fork (leaf 13422362659) (.fork (leaf 13422362635) (leaf 13422714952))) (.fork (leaf 9664225296) (.fork (leaf 10201096216) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 4496334851) (.fork (leaf 9663963152) (leaf 10200834072))) (.fork (leaf 11274616867) (.fork (leaf 10201292824) (leaf 10201030680)))) (.fork (.fork (leaf 9664159760) (.fork (leaf 9664421904) (leaf 9663807499))) (.fork (leaf 9663832080) (.fork (leaf 11274616851) (leaf 11274616843))))))) (.fork (.fork (.fork (.fork (.fork (leaf 9664618512) (leaf 11275231272)) (.fork (leaf 12214296630) (.fork (leaf 12080078900) (leaf 16643981371)))) (.fork (.fork (leaf 66528037642313) (.fork (leaf 1925179) (leaf 1335355))) (.fork (leaf 12214255651) (.fork (leaf 14227767315) (leaf 14844279480323))))) (.fork (.fork (.fork (leaf 4496384003) (.fork (leaf 2348900355) (leaf 62128917192721))) (.fork (leaf 14228021332) (.fork (leaf 35737953542169) (leaf 136902151184553)))) (.fork (.fork (leaf 12080021539) (.fork (leaf 16643981347) (leaf 1925155))) (.fork (leaf 1531939) (.fork (leaf 1335331) (leaf 4243739)))))) (.fork (.fork (.fork (.fork (leaf 4292881) (.fork (leaf 6644326435) (leaf 8523833403))) (.fork (leaf 81605370723245044522893318) (.fork (leaf 47834058006599) (leaf 4362592313)))) (.fork (.fork (leaf 2348867587) (.fork (leaf 4243781) (leaf 4210959))) (.fork (leaf 2080612379) (.fork (leaf 4496449539) (leaf 2348965891))))) (.fork (.fork (.fork (leaf 942091) (.fork (leaf 53332287234073) (leaf 17044242358287))) (.fork (leaf 100065222246416) (.fork (leaf 98965710602256) (leaf 100066832859176)))) (.fork (.fork (leaf 98967321215016) (.fork (leaf 14227767307) (leaf 116560312827956))) (.fork (leaf 33537051025421) (.fork (leaf 14844413698051) (leaf 100344827939109294114897932)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 4325657)) (.fork (leaf 4309353) (.fork (leaf 4276585) (leaf 40133852274697)))) (.fork (.fork (leaf 61027123585039) (.fork (leaf 4243715) (leaf 22541666230281))) (.fork (leaf 8523833459) (.fork (leaf 7718363235) (leaf 7718346851))))) (.fork (.fork (.fork (leaf 67627952005219) (.fork (leaf 67627817787491) (leaf 65427317907479))) (.fork (leaf 89462576903014139050622984) (.fork (leaf 6913024035) (leaf 6778806307)))) (.fork (.fork (leaf 942115) (.fork (leaf 102158438020455122562727954) (leaf 113039213253971786519593014))) (.fork (leaf 98531217785703672605851654) (.fork (leaf 4276563) (leaf 4260215)))))) (.fork (.fork (.fork (.fork (leaf 4260167) (.fork (leaf 31337759301641) (leaf 61029942616163))) (.fork (leaf 132386453901671256282153110) (.fork (leaf 106115691372703) (leaf 14698217512)))) (.fork (.fork (leaf 136904835670185) (.fork (leaf 16644792440) (leaf 34638307680279))) (.fork (leaf 106114751783057) (.fork (leaf 4276531) (leaf 69827243729007))))) (.fork (.fork (.fork (leaf 66528037642281) (.fork (leaf 16644137080) (leaf 139101174472885))) (.fork (leaf 37933755179011) (.fork (leaf 61029271330887) (leaf 4243749)))) (.fork (.fork (leaf 4210983) (.fork (leaf 15772319828) (leaf 14228676692))) (.fork (leaf 14228414548) (.fork (leaf 14228283476) (leaf 1515577))))))) (.fork (.fork (.fork (.fork (.fork (leaf 6107144219) (leaf 4456863)) (.fork (leaf 14227824724) (.fork (leaf 2039929) (leaf 66524816023593)))) (.fork (.fork (leaf 136352864600136) (.fork (leaf 17248559281) (leaf 136350985551916))) (.fork (leaf 69827243663423) (.fork (leaf 29139809902597) (leaf 55528894308389))))) (.fork (.fork (.fork (leaf 138004750229731) (.fork (leaf 134705544192197) (leaf 139639713815582235803828366))) (.fork (leaf 1990715) (.fork (leaf 1794107) (leaf 1597499)))) (.fork (.fork (leaf 1204283) (.fork (leaf 1138747) (leaf 6107389979))) (.fork (leaf 128107668906181) (.fork (leaf 116559775957036) (leaf 109962706092076)))))) (.fork (.fork (.fork (.fork (leaf 109963242962996) (.fork (leaf 1286173) (leaf 1810525))) (.fork (leaf 66524816023607) (.fork (leaf 1253401) (leaf 98966247473176)))) (.fork (.fork (leaf 112160387203096) (.fork (leaf 10939990040) (leaf 10201686040))) (.fork (leaf 16308699160) (.fork (leaf 15771828248) (leaf 136349643374616))))) (.fork (.fork (.fork (leaf 136905641238745) (.fork (leaf 15772221512) (leaf 100615985488007))) (.fork (leaf 141304224768237) (.fork (leaf 147498100659037338362216648) (leaf 135805324288227)))) (.fork (.fork (leaf 128108474425509) (.fork (leaf 4473267) (leaf 4456887))) (.fork (leaf 112162266251316) (.fork (leaf 98967589650476) (leaf 154751987681179281534091488))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304358985975) (leaf 4489729)) (.fork (leaf 16643981379) (.fork (leaf 96114251522628260181950494) (leaf 137826103662177163849269384)))) (.fork (.fork (leaf 4506027) (.fork (leaf 4522395) (leaf 90673421184014633310388236))) (.fork (leaf 57727112224777) (.fork (leaf 126945623585573977877397636) (leaf 92487031319405306755432466))))) (.fork (.fork (.fork (leaf 105015105904807) (.fork (leaf 131403384971431) (leaf 139104127590573))) (.fork (leaf 131407143362735) (.fork (leaf 140203773255855) (leaf 139639123456720932223631502)))) (.fork (.fork (leaf 139639713815582235803861134) (.fork (leaf 142662397308512430458568856) (leaf 4309321))) (.fork (leaf 4211055) (.fork (leaf 62126769446929) (leaf 69827109511271)))))) (.fork (.fork (.fork (.fork (leaf 6913024067) (.fork (leaf 1646665) (leaf 81605370651179753903570950))) (.fork (leaf 4260111) (.fork (leaf 57731273482279) (leaf 13826023502)))) (.fork (.fork (leaf 1187857) (.fork (leaf 1908841) (leaf 4362575929))) (.fork (leaf 136353133035596) (.fork (leaf 16644202616) (leaf 16644333688))))) (.fork (.fork (.fork (leaf 11543273516) (.fork (leaf 95667175669776) (leaf 136902151184567))) (.fork (leaf 4362592317) (.fork (leaf 1122313) (leaf 57731139264549)))) (.fork (.fork (leaf 12550766636) (.fork (leaf 1532067) (leaf 1532051))) (.fork (leaf 1384489) (.fork (leaf 62129856700463) (leaf 66528306044981))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112161729380396) (leaf 15772254284)) (.fork (leaf 112159850332176) (.fork (leaf 112161460944936) (leaf 95668786282536)))) (.fork (.fork (leaf 94569274638376) (.fork (leaf 113260972589096) (leaf 4362543137))) (.fork (leaf 15772270670) (.fork (leaf 94568200896536) (leaf 88859811120682653817520134))))) (.fork (.fork (.fork (leaf 4243829) (.fork (leaf 146893563953245979992965286) (leaf 4407783))) (.fork (leaf 100067101294636) (.fork (leaf 4276537) (leaf 4260159)))) (.fork (.fork (leaf 4227385) (.fork (leaf 106115288719513) (leaf 4243765))) (.fork (leaf 4210995) (.fork (leaf 106115288703129) (leaf 65427317907527)))))) (.fork (.fork (.fork (.fork (leaf 2023543) (.fork (leaf 79791760605869319544422404) (leaf 11678146606))) (.fork (leaf 13825630286) (.fork (leaf 11543928876) (leaf 13691412556)))) (.fork (.fork (leaf 15771762704) (.fork (leaf 14698266670) (leaf 14698020880))) (.fork (leaf 1925339) (.fork (leaf 119310502125765) (leaf 139103053652125))))) (.fork (.fork (.fork (leaf 144476007398866557538582686) (.fork (leaf 16309141582) (leaf 136353267253326))) (.fork (leaf 13691805772) (.fork (leaf 9664815120) (leaf 16309313731)))) (.fork (.fork (leaf 13825761358) (.fork (leaf 1335443) (leaf 1335435))) (.fork (leaf 124805644050563) (.fork (leaf 25841275035655) (leaf 12953526449)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140203773452495) (leaf 140204310323415)) (.fork (leaf 140202699579599) (.fork (leaf 120900256527653245146988680) (leaf 136617030286625992707948676)))) (.fork (.fork (leaf 119691183188135269071143044) (.fork (leaf 4424077) (leaf 122109330011298504329281668))) (.fork (leaf 4424085) (.fork (leaf 30239724216359) (leaf 1679437))))) (.fork (.fork (.fork (leaf 122606218076311) (.fork (leaf 124808194449539) (leaf 139034586759936223286427788))) (.fork (leaf 136902151184565) (.fork (leaf 12550643867) (leaf 14698127515)))) (.fork (.fork (leaf 64328209031205) (.fork (leaf 127008023060679) (leaf 64325524299797))) (.fork (leaf 83418980840616371454885892) (.fork (leaf 11545476112387) (leaf 4227349)))))) (.fork (.fork (.fork (.fork (leaf 52232641372183) (.fork (leaf 13691150412) (leaf 7718330403))) (.fork (leaf 1155085) (.fork (leaf 111225898279995991999184944) (leaf 108312969388163)))) (.fork (.fork (leaf 130305886871749) (.fork (leaf 4309289) (leaf 62128917192783))) (.fork (leaf 4424101) (.fork (leaf 122713866717087114120544390) (leaf 131404458746027))))) (.fork (.fork (.fork (leaf 130303739125925) (.fork (leaf 153543024963568506460930236) (leaf 139101174472861))) (.fork (leaf 1564735) (.fork (leaf 4522433) (leaf 4440573)))) (.fork (.fork (leaf 4440485) (.fork (leaf 4440469) (leaf 4506001))) (.fork (leaf 109412615250051) (.fork (leaf 127005338427527) (leaf 4473337))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112161863598126) (leaf 1499191)) (.fork (leaf 140200686117047) (.fork (leaf 61027123585067) (leaf 61027123585063)))) (.fork (.fork (leaf 61026049810471) (.fork (leaf 113813078204559) (leaf 122609439694991))) (.fork (leaf 148707174052606756505026732) (.fork (leaf 131407277777123) (leaf 12953575601))))) (.fork (.fork (.fork (leaf 140204578824415) (.fork (leaf 39033266823171) (leaf 11543085075))) (.fork (leaf 1990675) (.fork (leaf 1925139) (leaf 1597459)))) (.fork (.fork (leaf 1335315) (.fork (leaf 1204243) (leaf 12080021523))) (.fork (leaf 93696104730989123407757334) (.fork (leaf 1237015) (leaf 64328209031237)))))) (.fork (.fork (.fork (.fork (leaf 88521223397517) (.fork (leaf 1105927) (leaf 1482805))) (.fork (leaf 128104447402149) (.fork (leaf 11543207980) (leaf 11543085067)))) (.fork (.fork (leaf 12214951990) (.fork (leaf 11678081070) (leaf 1925259))) (.fork (leaf 85221748859011) (.fork (leaf 12953526433) (leaf 101716168335525))))) (.fork (.fork (.fork (leaf 12953559225) (.fork (leaf 12953575609) (leaf 69827109511223))) (.fork (leaf 12214255635) (.fork (leaf 66528440148023) (leaf 12214255627)))) (.fork (.fork (leaf 12080021515) (.fork (leaf 11677319187) (leaf 28039358603267))) (.fork (leaf 113261912113206) (.fork (leaf 112162400469046) (leaf 113261241024556)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13690830859) (leaf 11677319179)) (.fork (leaf 41233498071043) (.fork (leaf 113261777895476) (leaf 98967723868206)))) (.fork (.fork (leaf 13087637548) (.fork (leaf 1597451) (leaf 1990667))) (.fork (leaf 12080799796) (.fork (leaf 12215017526) (leaf 11275493416))))) (.fork (.fork (.fork (leaf 1925267) (.fork (leaf 98416693764227) (leaf 13087432835))) (.fork (leaf 12215148598) (.fork (leaf 12080930868) (leaf 11678277678)))) (.fork (.fork (leaf 11275624488) (.fork (leaf 11544059948) (leaf 1794211))) (.fork (leaf 124806046703747) (.fork (leaf 124805778268291) (leaf 12550848566)))))) (.fork (.fork (.fork (.fork (leaf 12550832180) (.fork (leaf 1990843) (leaf 1925307))) (.fork (leaf 138001260109979) (.fork (leaf 2007157) (leaf 29138736029701)))) (.fork (.fork (leaf 4260217) (.fork (leaf 30238247673863) (leaf 12080341044))) (.fork (leaf 12214558774) (.fork (leaf 65427854876743) (leaf 1990747))))) (.fork (.fork (.fork (leaf 93696104730989123407855638) (.fork (leaf 1275125763) (leaf 1275109379))) (.fork (leaf 6107127827) (.fork (leaf 4358521) (leaf 4342041)))) (.fork (.fork (leaf 1531995) (.fork (leaf 1138779) (leaf 1204315))) (.fork (leaf 1204235) (.fork (leaf 4362575921) (leaf 4362592305))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62126769446957) (leaf 1450033)) (.fork (leaf 4325753) (.fork (leaf 3959644179) (leaf 738238467)))) (.fork (.fork (leaf 6107127819) (.fork (leaf 3959644171) (leaf 1946378259))) (.fork (leaf 45631544647683) (.fork (leaf 4211031) (leaf 106114751783085))))) (.fork (.fork (.fork (leaf 1925131) (.fork (leaf 1335307) (leaf 1138699))) (.fork (leaf 14698250284) (.fork (leaf 1990875) (leaf 10939949187)))) (.fork (.fork (leaf 4424093) (.fork (leaf 4424069) (leaf 1138707))) (.fork (leaf 4456855) (.fork (leaf 141303956185305) (leaf 1990851)))))) (.fork (.fork (.fork (.fork (leaf 13691543628) (.fork (leaf 13825564750) (leaf 13691347020))) (.fork (leaf 111610833232003) (.fork (leaf 13087367299) (leaf 10939883651)))) (.fork (.fork (leaf 96218744414351) (.fork (leaf 13690830867) (leaf 128108608643271))) (.fork (leaf 136351119769646) (.fork (leaf 1761367) (leaf 1532043))))) (.fork (.fork (.fork (leaf 67623924883483) (.fork (leaf 88255274414894044227608610) (leaf 31337759301653))) (.fork (leaf 4243717) (.fork (leaf 11677425710) (leaf 13825065019)))) (.fork (.fork (leaf 4211027) (.fork (leaf 66526963769417) (leaf 128107668971721))) (.fork (leaf 42334217707533) (.fork (leaf 1171471) (leaf 119311039013001)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119310502125705) (leaf 34637770743823)) (.fork (leaf 4260113) (.fork (leaf 4243741) (leaf 4227357)))) (.fork (.fork (leaf 85837127663781805736230924) (.fork (leaf 4276489) (leaf 53332690051161))) (.fork (leaf 4440517) (.fork (leaf 1548349) (leaf 140204578889919))))) (.fork (.fork (.fork (leaf 4325683) (.fork (leaf 4309347) (leaf 29140078338053))) (.fork (leaf 16643981403) (.fork (leaf 33537051025429) (leaf 88859811084653856798556166)))) (.fork (.fork (leaf 11677319203) (.fork (leaf 11543085091) (leaf 13825064995))) (.fork (leaf 1990691) (.fork (leaf 1597475) (leaf 13690830883)))))) (.fork (.fork (.fork (.fork (leaf 13690830915) (.fork (leaf 1990723) (leaf 1925187))) (.fork (leaf 1597507) (.fork (leaf 53332287299617) (leaf 4362575905)))) (.fork (.fork (leaf 4362592289) (.fork (leaf 286739) (leaf 286731))) (.fork (leaf 11543666732) (.fork (leaf 11677884462) (leaf 1925235))))) (.fork (.fork (.fork (leaf 1597555) (.fork (leaf 942099) (leaf 67627683438643))) (.fork (leaf 1990771) (.fork (leaf 7718330435) (leaf 64324987412501)))) (.fork (.fork (leaf 62129856913457) (.fork (leaf 119311039013063) (leaf 119311039013061))) (.fork (leaf 4407755) (.fork (leaf 1597531) (leaf 139105067180253))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138004481728715) (leaf 4473305)) (.fork (leaf 17248559289) (.fork (leaf 123318403314792081432674440) (leaf 121509793849541)))) (.fork (.fork (leaf 101715094462613) (.fork (leaf 47832446984199) (leaf 1630279))) (.fork (leaf 130307766132963) (.fork (leaf 112713566560397) (leaf 127550160255335989672951942))))) (.fork (.fork (.fork (leaf 125906229436549) (.fork (leaf 4456871) (leaf 139105067180221))) (.fork (leaf 119309428007063) (.fork (leaf 119309428007061) (leaf 56628003282983)))) (.fork (.fork (leaf 108203214782563847118569510) (.fork (leaf 4211047) (leaf 56630687883271))) (.fork (leaf 131405532717255) (.fork (leaf 127005875364007) (leaf 127005875298439)))))) (.fork (.fork (.fork (.fork (leaf 119311441666201) (.fork (leaf 65427854876711) (leaf 91277957880799342247591950))) (.fork (leaf 11677491246) (.fork (leaf 23641312026627) (leaf 4342095)))) (.fork (.fork (leaf 4358447) (.fork (leaf 12214362166) (leaf 12080144436))) (.fork (leaf 548883) (.fork (leaf 13690830907) (leaf 483347))))) (.fork (.fork (.fork (leaf 62129856913489) (.fork (leaf 62129722695761) (leaf 59926403964965))) (.fork (leaf 4440549) (.fork (leaf 4292907) (leaf 53332689952801)))) (.fork (.fork (leaf 140204578693311) (.fork (leaf 140204578824383) (leaf 99517413499013))) (.fork (leaf 4407743) (.fork (leaf 1433647) (leaf 113811198828687))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57728185999369) (leaf 483339)) (.fork (leaf 4456905) (.fork (leaf 942139) (leaf 15771959336)))) (.fork (.fork (leaf 14698111123) (.fork (leaf 15772074038) (leaf 1794195))) (.fork (leaf 1794187) (.fork (leaf 139035177109791426989342860) (leaf 138003542139035))))) (.fork (.fork (.fork (leaf 1204339) (.fork (leaf 40134926016521) (leaf 942171))) (.fork (leaf 1204291) (.fork (leaf 1204259) (leaf 1138803)))) (.fork (.fork (leaf 1138755) (.fork (leaf 1138723) (leaf 1794139))) (.fork (leaf 1335411) (.fork (leaf 1335387) (leaf 1335363)))))) (.fork (.fork (.fork (.fork (leaf 548875) (.fork (leaf 16846315739) (leaf 113643749955258445950943288))) (.fork (leaf 127548389367904913555996806) (.fork (leaf 119310502109321) (leaf 4456935)))) (.fork (.fork (leaf 4424165) (.fork (leaf 122109329903209914249134212) (leaf 149311710749391465442230446))) (.fork (leaf 126945623585576176900653188) (.fork (leaf 122713866609000723063652486) (leaf 4440541))))) (.fork (.fork (.fork (leaf 17248559295) (.fork (leaf 17114816755) (leaf 16980599027))) (.fork (leaf 16309346531) (.fork (leaf 16309330147) (leaf 106390194929471084095471648)))) (.fork (.fork (leaf 67626206978075) (.fork (leaf 100948774286038799349235726) (leaf 99740291233316286277107722))) (.fork (leaf 106390194929471083827036192) (.fork (leaf 100344827939109294114947084) (leaf 103367511432038939215052822))))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427989127267) (leaf 115457138711701987074490430)) (.fork (leaf 4211023) (.fork (leaf 129968307051481475121987726) (leaf 100949364644900102929465358)))) (.fork (.fork (leaf 69823350956063) (.fork (leaf 4260175) (leaf 51132458688525))) (.fork (leaf 100949364644900102929432590) (.fork (leaf 86441664369572614550765582) (leaf 48934106488855))))) (.fork (.fork (.fork (leaf 4210975) (.fork (leaf 47832447049751) (leaf 100949364644900102929465414))) (.fork (leaf 57730333745223) (.fork (leaf 42334217674757) (leaf 43432789794823)))) (.fork (.fork (leaf 61028197556239) (.fork (leaf 62129856946281) (leaf 69826975031351))) (.fork (leaf 34636696870927) (.fork (leaf 43433863667727) (leaf 4211071)))))) (.fork (.fork (.fork (.fork (leaf 4325759) (.fork (leaf 4309327) (leaf 4260223))) (.fork (leaf 66528440295513) (.fork (leaf 57730333745221) (leaf 14698332214)))) (.fork (.fork (leaf 106390194929471084095537232) (.fork (leaf 13690953804) (leaf 67626072629275))) (.fork (leaf 136903762043033) (.fork (leaf 12550660251) (leaf 100067235512366))))) (.fork (.fork (.fork (leaf 105014032031895) (.fork (leaf 4456927) (leaf 4424173))) (.fork (leaf 47830836371463) (.fork (leaf 103367511432038939215151126) (leaf 39034206347267)))) (.fork (.fork (leaf 4292939) (.fork (leaf 65426915254343) (leaf 114912724033677))) (.fork (leaf 43433863553039) (.fork (leaf 12550627475) (leaf 1990819)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925283) (leaf 88859811120685952419553314)) (.fork (leaf 65425170161703) (.fork (leaf 103367511432038389123694614) (leaf 79187223900077411688054791)))) (.fork (.fork (leaf 47834057990151) (.fork (leaf 91818818592899) (leaf 4260135))) (.fork (leaf 4260127) (.fork (leaf 4260103) (leaf 95509714816837451367415836))))) (.fork (.fork (.fork (leaf 55528357404677) (.fork (leaf 55528894275589) (leaf 107598678076773038304034852))) (.fork (leaf 66528440393817) (.fork (leaf 66528440164409) (leaf 112434676557187077582258228)))) (.fork (.fork (leaf 65426915254295) (.fork (leaf 64325255864341) (leaf 55530505150469))) (.fork (leaf 69826975162455) (.fork (leaf 4243813) (leaf 4243773)))))) (.fork (.fork (.fork (.fork (leaf 83418980732527781374738436) (.fork (leaf 93696104730988573316399126) (leaf 54430859288579))) (.fork (leaf 50033081294923) (.fork (leaf 103367511432038939215151174) (leaf 79791760605864921497911300)))) (.fork (.fork (leaf 43433863536647) (.fork (leaf 56630151012359) (leaf 11677687854))) (.fork (leaf 745491) (.fork (leaf 745483) (leaf 53332555800609))))) (.fork (.fork (.fork (leaf 1925211) (.fork (leaf 942147) (leaf 4496580611))) (.fork (leaf 25840603766799) (.fork (leaf 30238650327047) (leaf 4227389)))) (.fork (.fork (leaf 84022336846697872777953286) (.fork (leaf 69827243728959) (leaf 4210967))) (.fork (leaf 4292957) (.fork (leaf 39033669476355) (leaf 4211015))))))) (.fork (.fork (.fork (.fork (.fork (leaf 34636696870935) (leaf 56630687948871)) (.fork (leaf 54431396159491) (.fork (leaf 81604190059559036492267526) (leaf 103366625961301253300994070)))) (.fork (.fork (leaf 4260119) (.fork (leaf 106390194929471084095537184) (leaf 4243733))) (.fork (leaf 53332555800657) (.fork (leaf 81605370723237347941498886) (leaf 4358465))))) (.fork (.fork (.fork (leaf 4342113) (.fork (leaf 31337759285257) (leaf 93091568007182266614972436))) (.fork (leaf 106115557138589) (.fork (leaf 134702859460787) (leaf 4276533)))) (.fork (.fork (leaf 4292909) (.fork (leaf 134702859460773) (leaf 4309357))) (.fork (leaf 4325725) (.fork (leaf 112711552966797) (leaf 4440461)))))) (.fork (.fork (.fork (.fork (leaf 13087318147) (.fork (leaf 33538124898341) (leaf 4211063))) (.fork (leaf 40134926082057) (.fork (leaf 67627683438675) (leaf 13825171534)))) (.fork (.fork (leaf 11543470124) (.fork (leaf 37934560485379) (leaf 1946378251))) (.fork (leaf 4276567) (.fork (leaf 67626072694811) (leaf 113259361976336))))) (.fork (.fork (.fork (leaf 64328477483107) (.fork (leaf 139035177109789777520525452) (leaf 138430640403999518663131274))) (.fork (leaf 42333143932933) (.fork (leaf 4309257) (leaf 4325715)))) (.fork (.fork (leaf 128107132035269) (.fork (leaf 13745439023113) (leaf 4292895))) (.fork (leaf 4292879) (.fork (leaf 6107160603) (leaf 67623924949019)))))))))))) (leaf 698225385127853240133640929290))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.pairC 7 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.pairC 22 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.pairC 7 0 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.pairC 7 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.pairC 7 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 7 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 27] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), (sz.lift (by decide) (m.bitC 63 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [17, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 27 0 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [63, 51, 43] (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 43, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 43] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.bitC 38 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 3 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [27, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.bitC 53 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.pairC 7 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩

set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog :=
  (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd81028082e040202006b0d6882b4436a200d103c04008e148200230120408ce380204008117c3304042209410e808784200cf0a4103808019c38821d010ec0816041b020e010d10810843dc20cc10e1080b420457068100898764407220f510fa881242044f0a0105908734419a204a102008088e0542021f835083a8204370d8105c88044a041f070101808083c0a02010107004085e14020b210200870041d421921035086f840f4202a102688128431a208d08109c6d4401a21d41000f4083e0d021b010dc0806dc3a020d810fa886e441722049107a8876420417075102504081e04820cc106a086d4408c207808101c2504198101ff80c382d4203f70241034080d443a8204610ea881e041aa205510ca88254203b705a100ed8054202471e5100918158203ef19210550407ce178201ef8d088310203d70e5100f3c1044388101e3850081944352209910d28864843e021c0105288168403bf02510e288100203b70c5102004075e0e021c1107008114403a705810e8082142039f192100284072e1bc21f9080e3c3e440f2201c38700806fe09c20f8080ddc0a4437820a910348406de36021b810e808360437220b9100d9c044c072101af80898764203570f8106c881e02034f086106884068e0b22199102004067e1642099100c8864841bc208e10f488778409420be1065083a42033706910d488065e1522029080c9c1e0418c201168089c3b840d021c910648812420037001b05704059e0e020e0100b38044a031f1d0101c04044e04820ee103808380402ee1891057082d043c820d8107608224417021ae100488044a03170241077087c4418c20f1103c081c4436220b1080c3c37843bc10183809d83e0202ff0241077080e0406221d010f20827043a2207810ff08344202f705110250405de148207010c888244402e70f8100b7c380402d7030102808040202bf0a410120870441822018104608044433021d010f208360436021e1104e083d041c820e110ec08184402b60f8105a08057a02cf038100b1c74040b01015f87608710402ae1ae10d0881e0410221ec105088084202b70a41012083b8438220c1104308028c1d820c4107108104418c2081103c0800443fc20fe080abc09041dc20ec103f086b840dc2078080a9c76041881014f82508052e324208e080a3c700432421be080a1c0d8407c207c105f04011e008e0142804bc2904048205810570804043a020d81028080e0412820b8101808025a02870a41012082304330218c10e80836041a021b0104e0876040982009787c0833041a821e21004b404fe11820a60809dc6c04026f1d010460404ce07c21bc10097c778402570de102f04049e13c219210cf04048e13c2011f8c9080782013f0a4101208160415c201010e80836040a02038104a082e040602009e804bc1184012d011b852081c04128201410d10874043c820d810d80827040b020e410ec083e041c021ee100514045e04820ee104e083d0402270781037080d02021f0d4102c08042e3a0209408083c74041e81004784608011c02071d0104e0403fe04821a6105a0829841d8200d70d70803ee0b020ae10e808360412820b81007bc330401e71ec103c0402de016e0b208077c3984094100eb852080e043b0200170e8083604360205810d108660401ae0cc106a08298405c20ac107c04034e01a60b208073c2304030100e38eb08738201bf0ce102504036e09c20e00806bc1c041d0218e107004034e074219410db08033e0a8204a08065c280411c202a10c9081a8401c209210fb082a841d4203a10de0810041ec207610db082d8406c21d608063c2c8409420d610061c158432c2096100b0402fe3cc20026805dc2a84394100b78e5086f041cc206610250402ce34c20a608057c0e0401571d010d804029e164202610e3081282014702410430869041d820461063081e02013f0cc106a083e0408c20861004bc1e043f820ec08045c080400c200a08007c2804164201a10f508003c3f42008b004b81004380200810750864843e0206a107d081e8412420aa1078080a84011e009306e08170439421bc1004d86e84174203a0804dc2c8409421da106d081684334209a0804bc2804164201a10f508003c011604010e00802041d4219210f8081a8435420921055083c040542008f06e08170439421bc1002b83284012604a10c5082284009d00938100802843e420f2100004023e040207210d908000201170a01059080c843a420d2102908000c009e00878c908248201070a41004183504344204c106c0834043b020a210620804843b8100838520878841c4200738620801cc3b81007f81208310438821f81031081e0200f70a41003d83304344204c106c0834043b020a210e20808841841007b852080704384200778e208308400e71d810037c36040841006b83808208400420e008033c2904070209410e2080704198100638d8086e043a020d8101c0825041702005f86608350400b702410620871040d821fc103c04015e1f8207c10de04014e178203c10ee04013e1b8205c10ce04010e14820701002187404360209c102c083e04008e09810025c030435820e008023c2904048219810c60836041a021d810260833041a8201c10f6083b040d8207808021c2904128208c106608260403021ac10560800dc1f01003f816087304198201810260800ee1a0218c0801bc1c04360203010e80814041182010104c0803041c010033852086c043e820f4107c081d0436820b4101a0400ae00821d41001583502005f05410ca0400ae0e02094100a0874043c8205810720838040c821a408013c290404821c4106208110410820023802087e04003f0f8103c086e0400370d8105c04005e0e0203810ec0874041b0205810cc08260403021e8107408380200270701034086a04150202810e404003e140202010640812041102040100008020400171f0107804001e0e021b01058080c043a020d01028086404120201010f00838040c021a008001c280404021c010600810041002) (ReplayFast.packedGroup 6 0x8e10150864840d4207c907508122e37920a7105e481002090f0a01059082a841e6219210f808700411c203c90200812840b220d090ee486502090707010608837240b920bc1023186904009207e10ce48272407221cc904a4807243d920ec9036486b2208ff07010e088304408ce08110064811bc3e920ac90164873240fc21b090664411ee1482070104c08298402ee1911046481d241f0208490f2087ec4369204c90c64411de148203810ec0874041b021b010cc080afa08e707010233811ac11920a608237c29041dc20701006482444006e098107c0866043182042b0430836041a021f490ec0876241d820f490ec8411ae1482070102318119c13020a610c8881d241f021b490424879043f6104678e088044408561e4105a480d2208c7070100bb838041302013702c0410ae148208c10088866043a021e4106c086c043a221d8107c0821843222042a822fc29040e020681021b83e0436021d01046087524372209810530805dc1a92091102a4806dc0712194904a44116e014207310418879c402920457825887ac43c9104538050829241c92024903248648415220aa10d2480d8c3411044f85248648404910437812081a0410c2191104c080444086e1e410e24831243a220d108225c29040892191107c086c0410921d010f2080e0411220ec10223c02440681044384c08298400920176821bc2904118219810e8083604360209c10ec0810da087f1f89024483e2208771b010dc080c043a020d81028086e4417220101021d4073e014e19f104708073c3161043b838081a04036e011303c486e243b220e0107a8812420857042b0770410de1f0202d7043083b0208670a41038081a041fa207d105c480e2437221d890e8083404360218c1015fc0afc1f01042f87c0836241c01042b82c4866241d81042784c481224031104238e8086e42083f02d707604106e1dc21d310f4483a22082f040f03448068435110413877082a2405121c888207c3224091218888205c0284080f005101d1c648407450377810080284111203768201c1a84156103ff8d3083e0207f71e410e8840fde18620089020440fce324203a681f7c7c241e12070881f5c3b8436120b09053080f2c061103e38050879c407c503e7805080f8e3a1204b081efc280416420d0902848128411c202a10c9081a841ae20ea10f78815c4321203db84848100207af1e710758864843e020d71004080d2c0ae103c781e382c8207a701090e5040c6e140202010f0483824063503cf81dd802820797013707a040f1e0c121a09050480824094103c3805080efe394203bb8e04812c2076f02410770833c40d820d4081d9c0804316203af8604829c207570409040440e9e014203a38f38812c2073f00090200403de148202410fe8828843a020d010d8082704098200f707c040e6e14820241060886c0413821ff107f883e040f021c2103f8811c437e2055081cbc700401020ea10c9087c040d420aa1075880a84053d039385f880fc206bf0a010e00879c40802029f0c9880d7a071f1df106f880dda07170a410ed887884070f1dc106a0828841a0204c08155c0aac010103838fe8802ac1f01037f8590817c433e2037b84f8807c43ac10377800080dce0962036f855881a84396101df80ef8280206d7000101b3c002c056103638f58812c206bf1ef1077881a843ae1035b8350872c40961035781008028418021e7101a9c0c2c0001034f850081bc435e204008079c03cc1f01010385d88040c05ad034b850082bc405e2040081a3c73c419e2078081a1c7c041d6204b0819fc13c40961033b8e88879040221031380288648411c2020b018940cde3e0218f08199c660414c100838770823c401e2007b803d8020a065f00510db880cae32420a910470879c40d22029e8193c03441a8103238fe083302063f0a4104c0829840f221cc107c040c6e00021f71020040b0e05860ee0818bc29041ee2077107c040c4e16421a310db887c0415220a5103488168411a21bc10e5087684061f0b71025040c2e06e204b08183c75c405fd030385008080411c202b10150864843e0206a106b883c041d4202ff82b8865c412e20171013540bee14020b210e00823843ce2029f079887c0414a208d102d0839c431a2040103388128205ef020b014f40bce194206308177c000434e20a708175c71c414e102e787c08110408e208708171c100405bf02710e38831c205af0241016b83b8205b70241077080b3c088204710438801c43f621d010f2080e041f620027016bc1ec4376207808167c290404820ee101678009c0f621bb1001181e0413820b810e808360417621b8106d880b4e3b620f808167c2904070203110e8087904360203b107c080b2e3b62004106d84020e14820063004183e02058f0a4107708788405c202c382d8866c4136102bf8c888260205771bc10e5083284056f0b210050806c43d6202b3825080abe096202b10155c7c041d6102a7810081ac4356200008151c30041e020ab10c9087c040d420aa10158872c4053f0b21005086f0439420ca1014dc1284052f0cb1025840a4e174218b08147c22c4009d0287805887cc4050e1a908145c3f840f01028784c88694432421f0104708294404160150812fc097c1e6102838c908264204ff014b04c8409ee32420de1039887784366203608105c2c841662020a813bc3b84130203310e98834c204e70de10298409be326204008135c0004126204008133c073c11c102638098878c204bf1f0107184096e030e06308125c092c1dc102578f80868c204a70151051882342049f0ee10118810c43861024b8ff0830c2048f0ee1021882602048719210418800c2047f1dc10109c74043fa1023b8520809040e02068107e881f4437a20bd101e88774404760cc101098350204770a4107708250402820dd10e80879040a021b0102e8867441f0209d10ea0807443da10237811b825043a020581003583b42046f0a41066083504046e0f810ea081b4415a20207000dc006c00d50237812086e040602)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4ff827f812c20b2f0bc100414164e014e020b074c4163e1482070100298770418420e010ed881a641f01058b83c4838020aa7020b011182384056202a10c9087c040d420d71078083a840aa5058782488044c35320390809fc1c041c020463009f8160208f70241034082a64189202990e4c8036c08f605838d30815fe14c203cb01a0415ee0a120d090250415de3c8203b08111c082c0446034e82a9c154c0ae105738105832620adf05630590415ae014e1c61047080ac432421f010fb082a841d6203cf02b3c7584341105638fb082a84341202090eb04157e3ec21d6082adc124437120390806dc76040a86047706c081384066502bf838082704170202bf0e808360411820ae104c082984122200da81e9c126407a6055785508648438020c0101a78154e06361970820fc6844083d054f84e080afc027f1d010d30804fa0a87070101c0876043a020d8102c0866040a860e0082a5c6264092101b38e808340413d21d8900d94151e3a12046a82a1c24441301053f81e3872820a771eb100f487ba20a6f02410d0886b841132016903c0414ce3192026903d4817a40a5f02d700f9414ae17820c4081c7c0804071e00a08293c026418521f19028f4148e1e3207190d8c8147e05ae00be815fc290413820b810e808360411821b81015f4144e09b608f1058c810440631051b835886ac40ca200030c9086f8412421d19068c4134e09a604f301b9822240a3604fb02894146e196205178ef880dda0a270b2100508142c098602b70250814641bc20ba90287c13c4135104c383308130a0a1700a107d4813c4135204b105d4813fe1bc21ba881b9c2c840a0e0373027f8648418020249047080a9c149204a10c58819843232061901398686206e700a106588102c3162037301534140e123201188279c290404820ee102798141c0a0604e900d8805dc09b60981001b823040222198107c0874043c820d810430827043e8209e90e8887864099e18c90134871a4022602d7063081e043fc20f11070c834420a0f0aa103488648415220c010db880a9c316105038590813fc32420c01012482384054e0a490250862c40cc2061906f0814c4343202190de083ea409d504ff859087fa400a218b1063480a9c1e021be90f8082a44056206490250829240cc21a19010c86f0209e70a41059080284111204eb07d487ac4056e0453025880ddc0cc21e710dd4869241432192106f082a4400321fe9055087e4407521bc100a4808640b5203e90e7483fa414c2192900c14134e09ae04d302778132c316204f30444813ee154204f78c9080d5a099704cb0275413ce3162088901ab86484383204eb07d48682439420661060c413ae0ad20411020c413be09de18b10444813aa09df0b21002886dc432420a91047081a4409ce04a08275c0804164200a101ab86484154204e7025080ac43e020f01075880d4a09cf050903308738209a70a410590813a41032017704c0800dc1182011107c0874043c8219290430827043e8209e90e888134c324204df0c588138e1be2040a8265c3ea4099504cf812083b840d02041107288310433120d110624868a209bf088901ab4134e140202410770802840d0200190d50824843fd200510550862c411120fe90269812c406ee0eb10d2481fa43e020a9100408192408020a49026f82fa407d21f2902c480b0c38921fe10d148133c0f0104d385008080404820ee10340806a406e20001078086fa43e020a9100408192408020a49026f82fa407d21f2902694137e1a121dc90e70877a41bd104db82f48104433d104d78520809041dc200a10340831a4054e0c010558864840d420aa10e588682409261f290274812c402ee01a904c0800dc1182011107c0874043c8208610fa0827a43a2204d382c480b0c389203690d1481244099f04110c644132e00a2040b0c90807a40e62083100a487ba2098f0ee107a480b5c39920423821182702098705090de0411ee1dd2047a8233c31a4054e04ab0e50411ee14820701023d810dc08be0f810e1486c0410921b810e80879041b0208c1037486ba43a921b91057487ec4170202e905c88260414c2044300bb8352412221ce90464833a409d2054903a4863a408ce04bf809483f0412521c410d08805a405ad0467812083b84099204bb0233812de11d204b70074412ee04820ee10fb483da4096f0113016b83b0434221ae103b486da40f020f1106b486d2208cf04670d08824a41d821e61016b8132404d10467812083b840d021b6900458119c16d2194901b48724405ae0f110eb4835a4369204b38264815a2095f192103e4412ae03ee0c008233c119c32d2049b04b4819a408d20169024f8129e3a1204a38205862c43cd20376824fc704418221e290328871041cd208f104084126e022609490e644119e0482068102478119c090f06690243869a208cf068105348119c093601a902488127c04d1049b8590811ac092e04a1024d8127e3f520472824dc71a40f520fa9033086822092f02af00504124e16420c6901538682439420f01010487c04056204a08233c11bc08cd048f812081a0408d208690243c124405ae04730760801a408ff1ae103c04119e014204b102338100e396204030153411ae014203a305504119e014204b10dd483784175204670fd483ea408d6047f03d4411be0d0201a90f58866a40921047f81008028409621e710dd48692432420de10548801443f220ba901d4862c408ce014901bb876a41b5205a88233c1a04335209a900d48124208f70a41012083b840e0206810f5483aa40d521aa9055480aa439520ca90254862a4115200a9023d8120e118201110cc08630408561d010f20836041a021f290d8083ca43e820f41039486ca400e20b290194874a41c821d110694818440a521d8907c0864a410c21911049483b0402521e2907a4838a4331200f10688818a4345204830233811fc01920a29023787d2404520e510e148732434820c2902148121c091e08290da4800a43f91048f850082c8434121ce107e4834240942) (ReplayFast.packedGroup 6 0x20101118188c32e20643053c809aa0f9f0da9010041f2e32e208e103e3c64841ae10367859081484011e0367025041f0e0f2e056e83dfc1a0436021b810e80836041172027905c8868a409221c79061841eee18f20e0083dbc11e4092107b38050812c43ac21e710c9087d820f5f1bc1055081a4432420a910148811ac10f21a91003c80d5a0b6f068104f487ee40b6d07a3852083b8433120fb901a38270417021d0106c0822e4370207a281fdc0fec062107ab859081e4c11a20b7103b341e9e0f721a9083d1c3e043572058883cfc2fc43771079b85dc80b420bf71d0102fd41e5e067e00a08397c1cbc180105db855083cc432421f010e0082944079205da83c9c2c840f420aa10147c16843b421ca083a1c2c84054e04670600876840e8505db82ed80a3c0b41078f8ff081e020ecf0b21025081c0c0ece08e08147c2804164203b90edc80a3c0801078b812083b8418c2189903c087f841e210787830c81acc36e107838770808c401e21a1105e0807cc1b72077f82bb80c420ef703a10ca0822c41ec2040082ebc175c140102ab8100862c4055605b902ff872e40322077786f0866e2055702ab03b9c648403371e71010080284096203570278826e40372019b0e5040aae164202ab005041dbe04be03a68357c2804164203210e9087ae41bd20eb901e4837843e020839079881aba0ebf0313002c81d7a06f70b210fb082a8403c2037b0de040aae0f421f61055086f0439421d61027882dc4096202ab02ed4097e014204f1035c8728404be056083afc280400a203130c9081d7a0ed70df101d3811ac0ecf192102af86f0205870a41038080e0406221d010f2086c043e8205810e8883e0434520e010d5c82ae41b9202c283b1c2fc41da1075f851c808ca0e7f0051039f80c4a0eb7006b061041d5e0572020a83a9c72e432420cb883a7c7984342204b880adc3f6402b5074b81f9824820e8f19a10c5c81b420e87192103d0816820e7f19210e0080d3a0e771d01045c41cde01720f410f9c81f820e670b2105b8823440376072f8c9081e820e570b210159802820e4f1f01015841c8e17821ea106a0831040c37061b0d104006e38820c21000d80b5a0e3f0a01010083ce40e721b39059c41c6e148200630e2080e043b021d0106c0827043442071786608081c0e2702c107c041c0e14020b21055083cc432421f0104708294409420339046840a2e3a021e4104e083844051501bb85908028411c21e710258817fc03761a5105b887c0414a208d080a7c2c84029e07028387c64843ce1070b8d14830c20e0f1f310058808e20e0707a104c887d84154208d10d4886f043a721d60837fc2904048205810570804043a020d810280825041702030106a083304127201390375c1bac0f0106fb8f60834e40aa106f7829c810020457070104a0837443a02050102c0827a433a2011301c8808ac04b20e008379c0f041c0106ef8c9c838020b3f0d410660804e40b3e06eb823083e02064f024101c0876043a020d8104e086884064e0780830fc3c4406d2049082cfc290404820939009c81e040b3e0f808373c10a40dcd059f84e082e640b3e1d010280878e40c3d06e78e1c838e20dc70587070041b7e140219710321815c40c7204010d1c826a4341106db8034815420daf06cf010041b4e32421c008367c36a40ae105d7851c8175a00cf0ee10118839440106006b00108025c08820066834fc1a7c074106cb823883e020d8f0b8106c086e0415c205ef0361c012c057d06bf850083144087106bb811c870e418720438835bc28040b420c5100a841ace1bc20a91041c81a440d5f1d610de041aae3a021f408353c1d04061106a38490801441bd2069f8ef4862c20d370039020041a5e04220f808129c094c140106938f2887f620d1f1921060041a2e0af60b208343c3f640fb20f808341c62c40cff02570c78419ee37b20bd907c0419de07b21bc88339c77640231066f8520837640bb20f808331c67640cc5066b8fc4810fc0c2d066787708164c13b20ad08331c280404020b2100ec87b641db206d9000086b6415b21a5880ddc17fc041601ba832fc69c40801065b852083b840e021d3104c08298400921a6102174195e138207808329c0b640e521d5103644193e14821cd9066c83e020c971e69044480002068f024101a383b820c8f08f1026c4161e0d0219d101cc8161a0c8718d90cb8418fe0a0201010035418ee11b200b10d48418de12220e008025c012c0e0106338d8083e0200870a4103808010c130200d900608025c1c01062f80598110a0c570ee10fac83d640eb1062784a0837443a02050104f486744035d062381a7815c20c3f1fd10dc880e6432b201130dac80e420c370d810ec04185e1482070105ac80d643ab20d5902ac865640b8e061384ac8183e0a0201588305c32243d421e588303c09cc0bc106038534812c20bff02010050839640cb21a9082fdc27a4092105f78dd4869641bc20a5882f9c0964041d05c78770874c40b8d05ef85208716418b20f8082f5c116410b105e7804b8035a0bc700a1060082ac4324206a10550872c4077d05df805082384056219210f8082a841d6203be82edc280411a2015105188175e00b2040082e9c077c11a105cf8520809043f320f9903cc86e620b97070104a0813043a020d0102c0863041c02004905304171e36120a6082e1c1c043602030100db874040a0208c10080829840b7f054907004167e0e0209c105c082e643a020d81028086e4415c2039902cf416ee164204a1060c8238432421c1882dbc7664092105b386cc812240b3105af877087a240862199882cdc290402ee05ab001b8166a0b570981019d834420077061106c086602036708c100d98630206671d8102a183604009203328219c1c040d020fd102198266407121a610ec4800ec14c105a7816b86b841d81044785208090435c2078104e083ec417021d010f2083604118208910dc083e0434c204470224411ee08f6019882d1c71c43d31059f87008044c0f12039082cdc21841f01))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1850f4283464124203c90c9087c04018a1a3102b8865c431620da90cbc8000a123f0c010fa283c0432420de10f80835c419720aa105d4802040dbf06df0e5c4246e0a8a0ee1048d83d141db20745036c86d140b0a028504c2809140cf60b450dc087514036e021b06c080d1417220d4500898236c120d091b826c8091401160ee1048d8247c124709690d2283484148a03850e2281a2c0cf61d4504708086c32420c4504c8835140bfd091f815c8218e0142086303454246e01420c8104778218e05621f0107588218a11ff0c9902a2823fc121d09178ec280684070909138742806840d09090f847c8242e03421f78847fc280404021945047f823ee128a01450f2282a140f9707cb0345423fe11fe1d8506c2866141d0a0b39047d81a2211ff0ee105448391431d208fe8483c17cc0c8908ff8045823fc0bdf09690d2283484148a1b2102f7809140d161b810e22823841b02021b00db8648417220c4504c88044c0bfe08d902f98111211ff08ff026c40d9e014200a70e308098411c20303024b80d9c324204f10028815bc120708890c58423fe057208fb810080f7c0d1608e10158864843e020d71002883c0432e20da90007c0804000202938cbc80a4a11ef06b10d5881944093208eb0479823dc06d71f59042280684008908f78100823dc190208810fc283e1406d608ee847bc23dc001e0b3900d081e1211ef05f900d086e12001f000f015887c041e0208f700d082e14070a02a6847bc76141b0a02a68479c1614330a01a104c24003e140208ef020b81a2c030a1e8507428003c0d0908ef8302812040d1508eb83a882cc40b821a85054280a14390a0366833dc19ec148108e7820881d3a11c70ee1058283524340108df863880ecc190a0000846dc71c407b20806846bc0f6418e1068783438290211a71d79024283724310908cf81a3803ca1197088506104207e1dc2081f038041b8e1eb20a89074c4208e148202410770802143e0a0f05038286c143d120d490582816aa117f0ee1038083d241f72034704e082e043a020d81046086e4415c20981053080e440b7e1d90840fc230c1e92034704e082e0417321d0106c08140437220ae1040f4230e11860113045f8208c0e0209410dc8803cc3b220b8105cc875e406f20d81028082b840dc5021b8dc08086c117d02778520809040e020b5901ac80c143a0a0d050fc481414320a1df90482804143ab21e050443865643fa20a2104ac874041a02050104e0802e413d204c10ec480564068e01130660835043b2200d1070281e0436a202768211c7644084603468463c0c041f01059f82cf82902118709e905c880e643a020d8102808250437020b9900794208e3a0209c102c08208c01e70a410120833041a821d410068803ca117f07010d8080c043a0205010dc880404103f081f0ec8422ee082e060b03024208e1ba205010411422de1dc21a05050280814380a0c05020282f44086205968459c2014352108af8d5880e3a02870a01059080ce4000a1ff900a1422ae02c20ff88453c200c01c108a383fc805c406c104af825782382113f0863005041a9e3e820f4103534226e128204c10e8083404360218c1018f4225e16421e710dd483ac432420de10f8082a8437f202b10de087284194204a10449c3584111f18a105fc4222e07f204b08433c648410cd08878efc823c41bf1088382fc823c433f1087f859c823c413f1087b8437821de38820c41063082d0400450873806d807ca10df03810ec0874041b021b0102c0866040cb5086b815f8036c05ae0026840dc28040c46034f040d81cfa0c3f0ee103408230433021d0106c0827a43c320113030f4219e3ce2086386f8812c210bf085f05508141c324204de842fc028437821ca1033081fac10b70cb10258879c41d6201378c9087c0403f201e101588031a0daf0a01010083b840142083b0cec87be40dae085304278326437821ca10218813c43be2038f025880e9c06ee0c090cbc83ac432421f01067c81f243542008105bc809c408021929042b81dac056e0ef9037c8002410861af9057c867a405f20b090d84800cc026e1cf8842bc2c8437420b7100044214e014218b1028380144394219210f3880cfa109f080305504212e1be203a68423c2804040200a106f880e3c096203a70cbc83ac432421f01067c80204073d084387708122436320419027c863e40b8e0b09009b800ca107f0827041dc191c11f108378500808043ee21b790200803e416f106d7836b820ce3ef2082f86f880e9c08d619210de0835c4197207ff0cb841b5e140202010c58801440c321a310db880cbc32420de10f8082a4438020c010f48863c412f21f790cb881b5c1056000107bc81de402f20b788415c280404021f710dbc810040def027105bc4034e01a606f70ca04209e16420df103a5811ac328203a10de08728431421ba103f54208e0e020627040fc0de43af206e2840dc368431720d7902bc4205e0f9203b301c74204e1642076f0c9082a8403c21bc10e50827c40ac201f106b081faa101f00a10f388116c101701e902584201e18e207c90401c37c407e506d78100829e40dae000083ffc080432f206390e5c41fee140200510d1886dc432421f0105488700431e20979053880b7c32e207f780bc810020b7f1e7902df40bfe1f220ce9070040c1e14020201018180c1c053e1e710758872c432421f010350835c401020ab1017f40c1e14020201055083bc4324206a10e0083004060d0087804386502052f02970e5040f6e1cf203da83f9c2c8401421bc10e508130c0fd607ef8658862840962070f035141fae014204f1039541f9e3612067883f1c68a41a21007782388110400ed029b833080a6a009f088901c74176e14020b21055083cc432421f010e008238414a203c902eb816840bb604a10338869e408020761002741f7e04a6040083ebc090411721d110e80879041382031103eb4181e3782060701f441f6e04821dc1003987f4408421ae10e808360413821d8103ebc1e040fa708410e20409ae1402) (ReplayFast.packedGroup 6 0x237040f424be060e0a0105908213c125e1ca10de0801440c321b710c908378415221c0101d2823843b4a09790cb88246c3ee2009b02008206416e21a39040d428de0f420a510c9087c043ce20f310519c1e5c39410a2f805080c4c3162019b04dd802ee324204f1005d4043e00d61ea10087408de00d60581011b87404058202028515c29440792077b8468816840ef60a0082dfc280431e20a51034dc29c418e208d102d0830e40d35016384a08058c0b7d0a27837f810ec0b3e05bf83808250409820dd10313874041a02050104f48630433a2011304c0829840b7e039080e3c2904038e07008511c36941bd10a1f8728801ea14370a0102d2822820e2f0717052040f6e07b60a00817fc1c04141e051f012380bfc14c1051f8460866043a020d8104e0876040a3d091f81008247c00010a17812083b840d021b010dc080c043a020d81028081ba437220b8105c8804040f0202d700898012c194a1cc90509c3c443ea219a5024840cde0402033703fbc000418020f010c9087c041ae207c90040865c40fee091a819bc0804190a0da9019b4068e03460a008361c2e041b021b810570819ec0d850a0f82c082b8414171d0106c080e041702051e8503c2f0413e50a038f7c8054213e70a410770810c4091200d702c082b8402021d0106c08140407020b81018080b5c00ff0c41003f827ca13ff09a5015283c1213f70a410770808c418821c410430818841f0109f785e080b440a5f1fd10210874041b0209c10ec0814ba13e7004107c04006e0482006b02c082b843a020d8101c082e04003609ef842081e020fa707d30120427ae1dc21e590ea286ee213cf0a4103808091c14c209e3848886444038509df80d2805420fa71fd10210874041b0209c10ec081e0405ae07d284edc0b5c0e9d09d7838081a041fa207d101c4409fe040200a104e9862c4102609b900dc8029c04fe1a9084e9c028400a21a310db8864843e020a910470838c40d2200a702b08273e3d4a1ca08465c39441195098f8050817c4055e098e84e5c29041dc2070102188091c138f0a61067487304085d09c38f3883ac432421f010cf083a940a0509bf877081a94068109bb8050812c43ce20eb10c9087c04154202b1010581e4c378207330395426be36721aa50d484266e35f2002484c3c261c0be219d906f88266a0dbf0d09028481b7a080f0c29055280a943949099b84cd82714384a040704d7426de048209c10ff8815440f0109b3812083b841382072903c08329409490407805080c94080e092e84d7c15140685099b85908266c1c4a0d2501a1426ae16421a090c5286f02068700a10e388269c125e034301a54269e00a21b710c9082a443802097901a5820da133700a10e3881514080e00a10264824bc05e208a5025886ea41d620de10f808029437f21f25079281c94364a0b2505fc4261e14020b2104c380ce403b200050f6c80c943a4a0d2504cd825ee344a0525052887c0434621c7104bd4268e118201110e808790405b205d10f008238a133f1c190550830643941099b8100871c4114e08a304cd81b4e12f61a310db887c04152218f104bc829c436f2197084cdc709409c602010425862c432420c0900dc822240ed607c90cf08706403f201e10de4804641832192504554261e0142098704bf8266c38e2097b01a58262e1be2034381a18020213370b21005082494024a1e2507128189413361a2504c5425fe00a2097f0c90870040695099b84cd81b4c1832099f01a58262a133f1c010512864841bc20d7104c882a8417521ca10100871c4099218b104d4865e403721ef1011286a420da719f104bd83fe4069606d300f04266e138a1c2504bd4261e38320c250212864843e020a910e0080314104a034b04c34265e0872002484c9c29e411121fc484c7c67c4014e081284c5c71c40d0509878100865c413061b790d9c4260e14021971048d87dc401f2040084bfc2804040200510d1886dc432421f0105488700431e209790cb88246c3ee21b790200803e4367106838341825ee040218b101d9865e431e219710f8080312128f09530e388251c12ef194504b9c326412df04890fbc4251e19320bc502448193c128e1f79010d824bc0ff707fb06a286f1211af0a0101008082c11c202b10150864843e0206a106b881f2413220eb107508235c328a091b0cb883f14128e07c504b7866843df208f90de28086c062d096f8050825ae352209b902584235e11ae0967847c87a843ef108d78f7c8235a0cbf065f05384235e38e20a7105e282804128e02e38d3880b8a12c70b390f7c81c7a128f020104a38254c3be2095b8000830041e0219210f80835c40f92008104ad8255c38e21b8100db8086c1b020b910089817cc12c6048901e28235c3b89096386e28171411af0d45046b4256e328a091b0cb88256c370201b7010d8360438e20b910089817cc0fee095f8cec835140da107f78500831c414e200f903fb4256e0c9e0c9884abc193c0cde1e58819bc246c18e2033700624254e11f20c89064c4253e0c16094b820b87a62128f0201010580ac43e020f0104954250e062e066f0c4440c2e061600a0847fc23dc11fe093382e0813621237194502b8423fe11fe091b0ca2824cc09b10683802886dc432420a910e00825e4106f020102b8865c4106e19790341424fe338a093103fb82de212670a010100814241a1209c5049981f2e128a01450f22807140f9509338500808040a8a008b0499824ee3d8a0ec5079c81ce416f20937825781a2a12670927036f4115e38121eb1026241b7e140202010590802840dbe06c502dc824bc10570051030c868c436e2192106f087c0415221c010d62820c43ce20ac50c7880f2412f205710cb8820ac3ee20a790dbc80764000a02c50450829c41a321cc506628115c0989092f8100862c41be219790cb880fcc1ae106df805080e3c1db218c50345823840a3202a10c90837840d420d71065c8014415420ba90750862c4099206de8495c77c400010927850080804164203210e90823141a42)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7e9000042cee1402190902d280fa2166f0b81015f8360415c200d68599c09041dc20b0506a483c4439f206e1008a829ac0f0100ab82eb82c8a1137089b018f8271c118200ab007942cbe11821b8105708035c0cb50b2b8f0a869620c470201031180d3c1b5219710cbc80002164f0ee103a78684411ce08410d148007c04961fe10535837241c290a6f877081a9414dd0b2386e082c7e0b82083e858dc068c11bd0a2b82e08175c14550b17830a8714417c21a148589c23c411850b0f87708281c13b201c785308071c13010a0b8d808282c37010b0b8d088133a160f006b047882bfa099f0a41077081c0405ae1bb104e082e04142a07d30e80836041a020381045c86e04042a092902208133c1f020ab90ed883804160719390e0a42bfe1dc20a87005f80b5c37620b8103e9836043702058e8513c22fc144d0afb82088169a15ef0381006d82bce3a020581002540a4e040203db0149865c215df0225060a409fe164200a1025080ac43e020eb1013f812c215d7020106b881b3a066f0683019b42b9e082a0245029042b8e008a1a85024482112158f0a41012083b840d021c1106088036c138e05c7016b82304022219810e80879041b021b01016c81ca40ca61d110f0c820543aa20679056383b0403820c6107c081e0432221fe102c483c44002a05e50ff241aee0d760a00842bc3f94078a07e5015f8215a15b70201044482b6a15bf0201008c8302415b7072b01b8800020b7f01df02df42b5e32421f010e0082384079200d280b5c035c02d6064e8569c3a0401ae18e102c08039e02ce1d01007342b3e0e021c1104e083ec417021d010f2083604118208510df282f9415c201810ea88035c07ca06c90ef28379202df020f00b742b2e0e0206810e088380415960a4103808218435c20ac707c0826cc168219c900ab42b2e0b1205e501a442b1e14820241043086b841f0219e503c042b0e378209ab02dd4271e1482070104e082e043a020d81046086e0415c209c704c0405be04560716818fc1c0413020a61018f83e4419d2016e855fc1d04068100d3806982802019708e10065864840a7206d78490865020a2f0489017f420ce11e2081e842bc0b5c10e5082f851781194109e08270e5086f041dc2082f04c78215c04ca1f1900c487e24080a09e5057c830a40c0a0d990ea2820cc0132066103f58212c1962192100288145c3161083387708212c324207c90028862c4071e04c901d9820cc11ca05e90cec83514086206d7017c8039403ca004b050b819ec141d085782718280404020ee10c5880e3c1096079706048222432f219210758833e40f921f0101d982de401021fa507d28676404e204010c948215c0ed602b7037c83b4410660c9905d281e94374a043101528210a131f083b0f72420be1dc2085f03eb862c40992082f06f88263c063208130c448252c1dca1b990372837e41cd21ae50f4c82b940c5206890172839443f4a04e504b0810c413e61c89017f87392037705f104f8428be19ca04650413820ec109e1ca10de087ca41da2085f040987e941f4a04e504b081f5c316218e50417822ec0f0507d785908028400a21a310197864843e0207870f38838c403e204b101fc865820f070ee10050813241be2038f025880e9c11ca0eb10c9087c0403f201e101588031c194218f9027c81e0c3e320c29004c8181401ca05e90d4487d940b5e1e61007882c141a921a1103eb816220f070c9905d283d9436320ee902b487de40f4a1ba5038c86f141e3205af03c181d9405fd08df846f80802107f02010050820fc38520a2f051fc6d9412d20b6501b283b64348a1d6506b2829140aca18c5051f806ec3f4a1c650cd0862e4388a0c45055582e8436410a2f85178022c01350abb8e8083d0408110ab78f94830c2020f08e700838102206c70363005042ace03e60bc1054342abe174204048555c24bc09f10aa7838081a0435020a810125427de1dc202310f50827da154704710cb24162e0e0206ff0035810ec0b3e09410260837440c4e1d0106808140413d20a210ce88044c32b2039104b28162a00cf0ee1007883d6400cd075b81c0876043a020d8102c0810840eb5001b83e98006c18410a9f87e881f4413a103ab838081a0402ca0a8101d54007e1482001f012042a6e13820a9b0e808218407020c40854dc290413820b810e808360407021b810e20811041f010a9785e082a3a15271c71047c42a3e150e01f3016b82a2e13820b810e80836043fa21b81057082a0a150f03810ec0874041b021b0102c0810841507006b02c7429fe11a20a7b82d0879941cca0226817dc028414ce02fb04688648431a20aa103c98728400ae072b03328053a14ef0bf10d32429ce3e620a670468429be082204b88535c3b8404621ae106884026e01360a5f8fd2871943df219a10c5c8297a14cf07a105288298e32421f010470879c41e62029e852fc1c6414a50a5b8dc88299413a10a538d8c83e9431f20a52852bc2e8404c90a5383d2823e409f20ba105234293e1722039906c08140437020b9901474276e11721d110e80879041382031104ed4292e16421d6102508052c3ec10a47826c86e94174a0ee90768824bc37890a4380c78239a020f010701c04026e1be209ba8517c28041642033900ec81b641b420a37840181e82107f0a010590820fc067201d9076c81b64146e0da0841fc0284107e008b051786314388a1c6500dd428be145e1c650768420fe18ca083f004d428fe014218c50ec287be40375009b82328026a14770a41012083b8431220ae10080879041b020501043282e040602078107c0832940df5009b853480e3a125f063f018b8207c00d605810570874041b02094105c080a3e068e0716831fc0c040c7e021a80ddc2c840bfe09910d2880a4432421f0105488238403760a51034880a3c0941083f8100816e400ca0a2f0fd287be4334218b907d2820fc146e092f047c408de0b0209e90035806ba125f0719077483b84104e092f026c81e9436321ba505d286f1431f204f90fbc8259c01e2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5890788868a438f2054a85ebc2c84014200510db886484152208e10f3881a443782029b0e5040eae1dc20701034082a0410aa0655040486844017e041101c08276c3a020c3107a08022407550bd38520809041882006301c083e043a020461032b42f1e17820ba505e382f3e151e0f6482cfc10ec0b3d0bcb81b187282151f0ee1011882a3a178f0ed1064c82f0e17e207aa85dfc014436e219210548879c40d2203c28037c760400de02d085ddc0b841c2907ab8e328204a16e70d950f5082dcc107e0b1f0202823fa16e71c05045d823fc176f0ba10413423fe152a08fe85d9c78a409321a550153830041e020ab10c9087c040d4207a105508020405621cb105d982a5439421bc101e180a7c06c60bb706ca81d0c18aa0a550f2c8095438aa1e610d0882dcc0d0d0bb785db83154040a0455042a801540f52074302eb8026400ce07db034a42ede3ef20bb7064c81eac09b10bb785e082e941dd20ee103ed83d94061f0231054783b420fb70bf101bd42ece17660c990105872843782029f01b181d0c1b2a05d7078c829041dc20419026c87de40ad20f65035282f040fb60077050580b4a0e870b21046881d0c061d07ab82eb81eaa1767057301e142ebe1e020bab83938082a174f1d01068087624046d0ba385f88204a114f008101588229a173f03a300f042e6e151200f1050f42e5e3f2a017a85afc098438c21d09039542e4e18020f010558864843e0206a1055080ac4396200a701e14199e380208e10453c082c114d085783d283b441dc21d45077486e941eca0b7f078c40bfe04c21c6106f881caa06af0357026c425be3852082e81abc2c8401420df10258879c4324219e104c882a8439421bc107ca80adc3e52066100f882dc406ae079502d782e9412de1f79010080e3c31f201b9060481c641dd20241077081a0405fe1c49062486e54172a0d050e4c805a4072a1d450d088279c186102ff87d281e941da20ee10ea280bfc374a0856817fc6a44004a07b9017f4215e1a8a19d9042b815a206af0c990453c077c107d0b83805087004010219210f8082a841d620b828339c71c40ce6038f010082c840372197904278229c0c621a09015d87654056d075383a980d5a0ce702010050832840f8202b70493836540ce605950e62828640f7201e901d3812c40e56046b0c9083ac4396202bb0cf0807e43e0206a1013082cc41d4a02b105588246400020c09026481164387218f9038c8199c174a0b930d8c82d7a17270a0505c94199e1dc206670cca875143b890b938d8c83ba405fd0b5f85d283e9405ff07a50dd287de40ad20c99027c83c6405fe1bc48339c19cc16be0df1050082c84014204b1039586ea4192a0de1024a87e44006204c905c7c64c431290673810082c84014206c501ab86484154202bb06d480dc40962072b0dd4832541bc21f9100184247e0a8a0b8b85c58247c0b5e099503428213c0575091f848f8106c032a0673041bc20dc0141091f815c80a8c0ce50837860082ac4324206a10550872c417070b83025842e2e05720b8a834bc290436021e11034b42e2e164200a105c5830041e0219210f80835c400a200810c5887de40696092702b882bac106e18a5027880424123d0b8b8fbc819ce040200a106f8812c407ae0da90339424fe00a21a310db8864843e020a910e00863c412f2034b049f40cde040200a1019b80d2c01021f01078083ac4096203710339c261c00010663877087e94051209d9032280d140cc60079033942e1e03d21e4885c1c3ea43d621ca084f3c22e43a221d010f2086c040b020111033d8279a16ff0489043982dee0d8602d681a1c059c0301037f8fb082a8403c2037f0e704262e131600a08027c013c3161099f850082c8406421d2106f44210e080e084304cf809943d2a1c99074a8269417a203f10efc810540d2a0a0701a586ee2133f0ee1038080a94358200c104f2806240a421f890202836643e320af902f4802641c02034b0d44810c416d50927828b87e941f921cc50d4a87be40be219d90271862c4124e0a9505af4210e168a02a501424249e174a0c9903d2863e436320ee1049380a5408620843026c8280404020b2104278229c10961df106f8872843242074b01bb834240a12038f02b782d5c0e561979019c8001406c10843852081c04112a048907d28210c16b20359028281324392a038f0728823940fa61c148421c0ae414020201059080284109e04c90425877c41be21ca10d048648406ee020901c781f243832056f025883064181206f90dd483ac41a4a0c9505bc837843e020271024a87e44010204010c4a864a4006208428493c2c84124e08950fbc81b7c3d72009504018267a157f08490dc0879041b020891013c82afa0dbf098701c74249e124e06df014286a241be2034301c741b7e0dbe098504318209a0dbf06df05afc213c3941092783428249c0a41093f850080804106e091b0cb8824fc0001001b8437807aa0a2f02b90c748145a11970a41077082214059208cb03ad8006c3fa21bb10e80801dc16be0c4085bbc28041642033900ec816143f420524828bc201c0ef20271028b80bbe140202010028868c432421f010e008300431e202ef02004145e10961921040b4215e1dc21d45042b813e40a2e0f1885b9c02bc14dd0b6f825087c5409610b6b80808283c0a020301033d42d8e3f420b63018982384056219210f8081f241e0208de819bc3c54066d0b6780538158216c71fa10105820fa16bf0d9103194215e10ae00e485adc1c3c00a10b1f8fd082c7a05ff0ee1021880bfa16af0a01059080c843a420d1885a9c218c32820da5059080284328218a10278826a40e2a192103e48014411bd0b4f81e486c543e020a910d188209411bd0b4b860882c5208970a41038081a04062a1d15068a8145408e2049107008112c1f021915048a8218418610b478520821bc057e062f04608044433021d010f208360436020e4107088184402b60f8105a0869841d8205a700af80244022d015b8c888056a1687040103b083462167f) (ReplayFast.packedGroup 6 0xa6104f18260218671c01004083a8432421f01035082a840e270eb1015081dae3782029b0e5040cae1322032b014842f7e17be0bd7002742f7e17be0bf7037c80cbc3162039703b581c4c174a04c9061981e541f4a015302cc837541f120b8b00cd4054e1dc2043100a98101c13fe06730152872643d2a1df90417427fe13fe0af880a9c63e40e32067302448054c172a0d0500cd419ce3f120d9900cd4054e14820ee1038081e9403360b5901ac81754392a1e610e0a810840fa60d810dd887e0402a5019b8fbc81c643632082f826c81224105e0bd1034a86754140e0a0b05b58147c1be20b0f0568835140336192103398205a105f02a506f883ba4105d0aff85b582bfa105f0753033982394105e0569078c82ee414160b6b03e98163a0ce702010050819cc096207530f3886ea41d6206c500dc864841bc21f0104c8875541e4a0b25044b8229407b20c150d4842e2e1dc204310e9882e2a0e27034b018341dae0346082682a1c1c04125203810ec0874041b02007102c08660400960a6102a1823240e92087085fbc2c8417ee18e903b58206411f20bdf038981bda09c70701034083f440fa20c0501028275413320bd10263802fc0a3e07978059811da0def04c9037b830cc0f2a079704938213c16421bc10dd082dc409c602010423802820f2f084f0e508138c014218b1027881e5c37520eb106f087c041752008104d48210c06ad0c33864c8199c114e0a338c9087c0415420eb1051941bde104e098b84c58068a108f18b103a9813c4181203a70c908211c0f9206f68389c1c4c136718b103d1c01440d1e093e85dbc2bdc16f600be851dc2bdc12510bfb8244813620e27098703a942fde19ca18e905174302e11e2092e8517c3b8407a60a2f06ca8302c3f4a0f59040983b421837049100ea87b5432ca0ed506dc4300e1dc206d5044c8632435aa0ad5057b803c411cd0bf3877080b5401e203aa83c1c09041dc20681004487f8406d207810248801a43b31074b852086c041e820f810d3081f8210a708b90e88874043c82058100888012c1301061b8520809041dc21f9907cc8735419aa0989026a8635401e2023104738186c16210c0b8c7c83d940f4a1ba507d28302c10760ed103d58214a18170c230429c3ba40e320c990d8c83b843d120853060582e940e960ed10fbc82bdc0d860523025941d2e164200a1042786f040e961ca08605c20ec1da2084f04098302c09ca1bc10e5087ca40fae18b10c7281e0a10a70a0101008214c0ea606c504728302432f201b905f98300c3de21931060d820ec109e1bc10e508305c3e520829022b80e9c0f661921051486f84132208d50c9487ea402120bef011286a44174a0ed1078c8139417ee00d5038982fec166e1bc5027c815a43a02034706a48230414760bb68389c1c0401ca02f902f4835240e260ce903d141c4e148201810460874043602071304d941d2e1096076b027886484374201f103a58078432c21f5506f4428be107e0a2e81e9c3e9431f21b19038c80f4a15670ee10078808c415650bb7806b826021837098b01ed40f4e374a03d28609c1dfc1b6103d383d280f4c18260c1b06ca820fc176e08ba860dc29041dc20701060d82a240b5e0ee907b286f14174a0f190fbc8352401e200470123806043d020043001583b44102604e50264800fe09f20569001f8282c1f010c2f87c0868a435720d10860dc3ba4193207ab061182e9418360c2b826c83c643ef20ed10613c2f04151d0c2384c5802aa05570eb103cb42dce1dc20f5907aa82b4218270ee106058304c16e602ab060fc3d641da10b7386ca820fc12160b730f2c40aae17fe07950cd080aac1dd204d9078c82f1c3ef10c1b8fb280154178e19988155c1d7c05550bff877483264174a08b38770816bc1eca0f190fbc83b440ad200f1057b802fa18270201059080284177e05470c5886f043942075301f1813c4181201b9060981e5a07a70a01010082c8410a6075303628302432f201b905f98300c32e21ef106ca864c407a608b305ff8302c182e0aa102f081a440a8e046b0c908378415220bef0e0080e940eaa080f0daa80554052201e9020086a4418a208d90f2a82464103205ea860bc2c8401421bc10e508115c074e04b10609c1ecc32420eb105b8807c433c20c0f8f8082164004a0ea505f54302e12c2081285ffc2ffc181604e504094302e109e029380508728408ae03a70258864841d6200510f8080204052604d9077482e9419321bc5076880a94103d08b3877087e941eb20a89040983a6217ff0ee105ff87e941eb20b55040986b4207a7034f05c180f4c17dd0bff805082ffc11660aef8e508115c074e04b10c9086ea406aa099106f0820143aaa0aef0d48422ce1e62069102a3811ac3e020a9105f783554052201e9045942ffe040206c50472865e417e60c0305ff8700401020b830c9087c0417de0c07855083ac407850c0386b8875c4324206a10f3883bc414650bff8500802843de219710c988365407b604010c9482fdc17fe1ca1035c811aa17ff0ee1059081c0408ae0d61023581fac37820a290f94813243f520bff04f287d94080a0605017c803940bd200990f4483524051e031f00c087a040f471cc1070081e8c1475028f8460863043a020d010d80827040982028e85ffc3ba4174a0ee105ff83ee4068e09c105c0874041b0208c1057083264166e00d707f280c7c0aa90bff8770832641eca1bc5027c815a43d12089b051d8035a17f70a41038086c040b02195507c08380401ae069902708255217ef0b2105fb86f043942045701d381ecc324201f100f08658217ef0b210550817841e6205470c90837843e020bef01d2805541c62080f0cb0879541032016085f9c6b14092a192106f082a8437520a3285f7c28043de219710c988131217d708d9048c42f9e1dc206e5072a80b943dca1889011882a5c17c70d95041f8252a11270b210e5080f0c06c6089304d442f7e0be20812814dc2c84053600a08579c250415e6016285edc012c0cb5054b877081a041a22))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x192861dc30043e8a0f010c90837843e0207a1052c802041d4a1e15035b42cae0eaa09e1059541ade140205a1035b869640bae0bc9061d4322e132201910d28864841bc21f010e0081cc40eaa1de10daa82944190d07b7812083b840d0209c104f481edc0f010c87850087cc402a202530468810041e6a1909042180d8412320e350d984320e0ff2038e813dc3654096a027a863fc69c40001027b8f98802c411a207a1013d82d4202ff02410d088239c0702017f0e80804c4022d028783dc838d4050d0c7b8e3882d8a18ef02b10f8083ac4113d0c73814d86f0216c7020b0f7c82d8c043f02a1010f8077a188f0c4704384224e1be208928347c267c1242068f05a741b5e13160807042586484016a06d685a1c0804164200a10c5a87c841e421a85045a837043be20c6f05a18240e03461c010040864843e02005107808240a16870a01016f831c405de08df005a830041e0219210f808248401020b428637c08040f9218f10c9087c0418021a310481c240c0001055b871a81ee403c50383803780e0a0b170a010f9a81f24132201e1063886f2435220f35039a86cd40e561c6104f84167e0e02068102cf8162c12820dd1031382cd43a0205010700827a433a20f5102ad431ae100609208633c200c1321051b824c8146a11370879025842f1e1782007a83d7c01ac0b2d08438f988046217c70ca1019a818c200ff007f05204079e3cc201e68389c2e84109e07f282edc02041d4205db0f8081a840e250be781208225417ce07bb0e9a82f8c0c510be78120834d417c60e6883ddc1eec11f10b8f85c78280205a70a4102c0804043a0205010fe880c0405a602d0827dc13ec1dc10817877087e943faa08170632866543a8a05350e4487a6439ca083f012d8395417ce04c9018c8394415360843043bc01ac0b0201010e80814040702030104fd4096e04b6082f0172838d417820a87043b82c62102f0ba30f7241eee04820ee1007881eec026208e5062f8205c174a0a2f03d782a241eb20ee905e341ebe189e0aa7855381d8a09f7023104fd42a9e1eca0ee1011886b8401060c4101c0874040b020ee900354205e1dc20c4f02598205c07f71c81011886b84188203fb05534205e102e0bc387b283ba400cd0bc7840b82f1c17850c5f83d28317c09f61f788295c7e040a5504fb826c813ec109e0056827dc3b84174a0c63078c87e0417820ee90dd2813ec083206a5062081c8c01d6032705e982d040e3607ae827dc13ec05750c63878c87e0417820c63077083ba4374a0ed104b08719409ca1bc5064c813e408620a07044d4318e1dc20ee90dd282a1c18ae0c4106a0810c401a20c990cd086f1218bf0ee10fd282a241eaa0b5503d74316e0d4a01ea81e9c2fc407a6013784278227c37821ca1042583ac41942013685f1c63e40f770fa5044b4043e0e02010f00898308400a607bb01c84225e0e32089683d5c3b84046201f30d0880c440aee19348623c063c00e103838520801dc07060c20844bc225c09b10c4b816086d44003d08978520809041dc20701044b82d6406b20935068283e24189600f1016887f4414421d0106808270400e204c103c08311c3f4a0f5905d1877e2188f0241066087f04026a1d1506234225e3ef20ee100788313c112e1e3505d281eac3f4a0a8907ac82d5417c60763051742f8e17460b73074c86b4401621f31041782f8c02670e350de0804cc15421b310c9081cc20f5707ab02594315e128204c10e808340436020581051082a0a0f570ee90d8c829040f5603b7854380edc01ee075b07c0811c41842010f00358160415c21d0106c0818d412820b810079868d20eb71b01031f874040c6a09410d1a83502076f02410020876c4186a084103c08270417021d0106c087f4415c2006b0ee0419ce02561ca083d5c3b840ec603d3042780aec1da2041903d58296e0d4a01eb007583262112f0897078c42f0e1dc20a8907ac8315417860694844bc12cc174a08968173c29043602007101734225e1dd208968031c3b84360200630e808296a112f1b1907708225c0ce603b70629c290418a600d90238811041da20067003581d6c0b020c350e80828d404690c538520809041da2010f00358160415c201010e80836040a02038105c080c040f020f8104208788418690c4f8728812ca18970e510623c132439290c4385908151c01df1bc10e508177c194200ee861fc7f4408421d0106c086c0413821d8104fd401be17821db10020801bc18810c3b850081004028e04d0861bc3884386907af827c86f14193207af05f1c20bc19421cd1005d40c8e08021a410d7c8094a071702410fe881084144200f70e80836041a02038b04e08760409820c35019181e02076f04c901db41bde0dee0be2805dc2c84014204a10395802ec11c107df850082a841e6219210f808700414a207de81abc1c0407ca1ee10d204210e076e04d8812dc20bc39a2025a8423c1244086a0835001a876620def0d95041f822ea076f09ff01db83654107e094e81dbc1e9431f21b19077480edc3ef106078de08181c089e0aa081dbc23e41dc200f107d286e941dc203b702b48287c112f0f59040bc3b440ec6085e812dc299c3e620253012d420be14ce1f3100a84096e1402005703e087cc40162021702f08642404b503b7877087f54046206a507d28280419320f65020c820fc14ce0397002b81f04154205e10c908378404920531052482cec08020fd503398017e1da20b130de287cc43342015084ffc105c36320a41077081c0413fe07d50dea82f5415ca059901ea82a24086200f107288091c118219810c60874041b020d0104e0876040982005e84ffc63e43ef20a41077081c04086209ff05ac80d643a0a0df90e4a86564151200f10728828840fa60073068081304076d09ff8770823e4151200f107d2827fa0ce70bf1042f427fe143e056880cdc3b840e021dd50502830140dca09d505c5c10c41735047f8e3882f7a13f702410620827ec08fd0c078e008020432421f0106034054e0b02015904f1c29040e02) (ReplayFast.packedGroup 6 0x1f95025087c540a2204b1017a879c436121921032982a843a021ce1045c82ada1047082303828035c1a920581039d834421a670b21041483584081204a1044887e543c8208230c488035a1a1f001306978343c1a571b850695873d21a5f0385067a834ae09120d27859b80b5a0027070103408059415021c81040480b54091202d704e083ec40a9e1d010f20822e411220013027a80c221a1f0d0f06ca81224081e051783c28145a1a1f0b21005082cbc05ae034703c2826543332188906878206403e20d1b0691c64843ce20d1f835c812c21a370aa1068bc73841a2704c902854343e14020241059080284094204e90f8a835840a22051701bfc1714361204b10f3883ac432421f0107d08678400a20aa100fc802041d4a06bf0c5880dfc39c20161048c8046406ee1f290c7a83cd40fd20653020081e043a0208f5007a822e402ee05888597c270417020b370e8083604165e0e8882e3c0a3c0b8d0d0b8500831443212036081f7c0fbc14010d078503821ca1a0700d702e3433fe0d1600a701324288e164201f10fba8288c39c10cfb81528656219ef0f75006a873a40ee90c47820887984188e01ee8679c6dd4016208428677c17c41745096386ca8122412c60f848517c20ec1da1067385ba80dd408d21d750154835d40aea09f90e4281e1432ea0513043442f9e0d121ae5059c8622437320ae506fc81bdc17cd0c5f86788317a14971d61052581ecc10720cb103394336e19b601a502c98220418ed0cdb80458204c0be21c650fc283e143d320cdb009b828ba17c7020105908028409620753035c865e432c20be300b0433ae37821ca100f88031a19cf0a010100879141f8a1ef081c3c29041a82038704a0813043b621d01068086c0414420f8102388308219c7097505fc4277e38ca09de856dc2b6c31610c738153830041e020ab10c9087c040d420aa10158872c418e502e7852081a0418220f8101738110408e21d1500ba8075219bf193906104336e1f82085e82dbc3b840e021c1100a0868843c820d8107208384407620b490ec080d5c1fc200bf061a838043daa0a650f3a877941cea067502db869d41b610cd78ed880b2c14ea1c1480d5c2904048209f3006b81ea40b020ae10080874041b02050101c082e0406021c41062081104108201aa8669c634419420151065a809d407c10cab81a7820fa01570dc10ca286a2203ff0b2100d8871d418ea04a10c6880f8403fe0150835bc12c409421eb10650832d216570201005081ee41c6a0c3b0649864843802083103aa827843ce20b2b0f0a81adc14a21f010d2886a440ff200010258867143d6200308649c1e8413220aa10649805420e170241077081e040f6e06e10e3c81c2a04970ee1034087f841e220b09023a868a409221c79012541ebe10ea07af07e0802ac08fe06f7041d82f9c09b107af861181ebc09b20cab060dc6ad40ad10cab823f81bdc0f77083b03dd41ebe32d207af0102802641ca20cab0645c0154050e0c8b003a816d408220b07037dc29040e021c4101c0876043a020d81005c87d041e8205810e94827a408421fb503a080d040812006b00898328c1f6a07b5068a8232c1c020cc90e0a8259439910cab8289832ac05c905138f50823c400cd07af8f3083ba419560cb68583c365414fe07a10528864843e021e710d288226c1ec90cb786678365414fe07a10528864843e021e710d288226c137e0cb70343c1a240d0e07d907ec86c0437021d0106c080e040d6a08b9013c82c9a196f09430f5086c04031e0cb6844dc02841136063a84dfc39543d421f648667c3b84141e00bf050580e0406221d810dda874043c820d81068083ca413821ff1005c87d041e82007107f8827a43f720bb5070880ed43a2203b10eda8688408420db500898333c0e8209bf0788816d419160e55058387d92191700b10645818ea137f0ee1038080224137e006b054181ebc0a260e5484dfc29041dc20681034487d94050e19e9026d8328c081209bf006c83454158204910588866d434690ccf812083b840d021a11054781a24199e008901b487f84092207810420801a40df60783016181cde1a2a073683c1c00d4353207828667c3b840142068107888152c35f20bbb0d14867a418620e350e3c80544092207a100d480e8a17770a41012083b840d0206e10c4c81e0409221ed50e3c826d41fc20f5105dd42a3e04820ee103408304400d60a8f046581ebc199e07810ff083c440a960b0300da868a408221eb50c4c8306a199f0ee1038081a0410820ccf004480da40922006902a883ad408e21c150cb280f04006a0e008667c3b841e220b030370868a2102f0ee10fea814d4332a0f59065983b9439ca1c8906fc81b94102e02e5065b80e043a021b0106118332e0d120943044a82f04131e0a868289c0a1c16320513065181bce08120471028a81bcc38290cc7859081c0439d21cd103f0812840a2a0a29070042c0e148207010618834441b920b02840bc3f04107e0d95005581a24131e08168055c176c01550cb7865b81a241b820b2300558330e1b2a0c07005f80c62196f089505e0832dc1caa01f3037b832fe0bb20dd9033786ad4360203190e80832bc197706b5045c82c9a196f0287058c809ec06321ab50621409ee004e027b0537432ce09f20cab0de2432be3e8202790e808360407021b8103378009a19570a7b0ef88327a07e70d150248426be0bb2001e864fc080400021dd9003c8327c135e0e650f328089c0b4201e303d0821e407e50c9f864f80282135f08d105a882944156a0de10f8082a4436aa1a510412826bc02310ca7815a821c214f70c010780864843e0207a100408174c03be0a7a8651c328c137d0abf855f8328e081205150f9c4327e03be1c010040864843e02099107588226c35210b03870a83804396a0b0280f7c798403dd0c7387e0831cc08cd0c93864986a4218770e35061d4195e048208b904ed8740410820656864dc3b840d4a0193064bc063c03d50c938c68874e4056e0cb48647c1684171e05a880c9c09041382)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3c30cc68348c10320df104d442b3e0bfe008b04094343e109a0fa9002687e841e2a0c690fc683e341f920d0f05678356c10060d6305ba81e3406ca1b8d00c48783414460b530c908158438020c010718836343e0206a10d188763431620b1b01f1835ac09be1b9900d08186a10070b6505c68200c15f10d6386b18022c14d20b53030282a141b321f890e4287d941abe00e30f38872c41b2a04170c9081a840f92005105588237a16a70d5f03878288a1ac7056100f08648401160d6286adc2e14070a08030d4442b3e12d2038d040187c6201c70a6905e28038c0f921d8d0c9081a843ce20d8d004582b1e1abe05608691c2c84094208a10c50837a203a707010e08804fc1c0201d306f24038e14020201077082c8401c60f39039c86fd40b1a02a90cc682634390a0bf506ab86f24151200f102518348c13e20d5f068bc79c41d6219210f8086f84124202b10e8c8650407420e8d0fba812821a4701e10c90879c41abd04a382b080784051a192106f08278436aa018d02fa86c2402be1af906a48046436e900e3835187a34100604048351c02840d46072104f2830a433d200e3006a8128c1a460b210550807e403c209f106a18058403e20d168251c09041dc200a10c7a8357c3ce20eb10c9087c0400a20aa100fc80784056218b104f881ae43f2a072b00638144439c202f903d98128c05120b090d8482b1c06ee04db05678194c0fd21d0103c080e040b4d00e382b080784051a0e310c90837843e02075504f0879c436aa19b9041c868c41e6218b101f18137c0bd20099028f8038c1dc21e150072827641a9201810e7486c243ca202f88351c022c100708030511c2c84014209210550807e403c2056104f881ae409620eb10f8080ac414461f9502508031c1d1a1ce1035181eca14470b2106a180584144601f102858738216df0b21005087e5416dd0d6b850083b84151209d90144835ac32421c010600879c41ab601a30538831c4169e0d67834686a34151a0d6685a7c2d3c16a6092686adc361408261ce506b780a341c620de10f8086d54337208390d1883cc4316203e3026f8038e164200a102588038c10321f9506ad435be014205610cfa812c21ad700a10028807840116056104f881ae409620eb10e5887c040d420081055882c6c08261ce5028887e540e550d678e46810021a1f00a1044a8343c11c202b10c9087c0403c20eb10045815840d7206028687c022c1a1e01e10c908358e14d2084a81d5c6a0407550d5f868f802821ab702010590872e40a160c090e7082dc4004900e38050813c401c50d578500808041e7207390de482ce21a0706bf05384343e04820ee1059081a040ac209f1006a832341a1e05f7854c81234172a0d050c4682234053219a901ca80664091205f704ec80a24011a0b970f86417de164205f7004687e54094205110f8686c240d9207290df2874043c8208c10c488340a1a1f0a41077081c041a1e0d4f83ea83c340e1a1bd505ea86c34161a030d0e868166409120d4f06a9c0604032708c10088874043c8201930e8887f8414d50d4f877082c8413b20289068682e5c0a190d0f8520809041dc20b2106878037e321a090d0086828143c1a0cd504c48109c01be09d9014481834172e0e0c806fc2c840bee00df0306417de11c60d490c80817443a021e4102c08044401ae02468687c32640e320ee1038081a041a1e1bd10d06868140aea056505c482664180a048902fb80f4413b20d49058286804320205d10e808790413820311016b807ac03e609d50253808120bef0ee10590802843f2a04a10f8a835840a2204b10ee8879c405120b090d8481b24324207290df287d8415421d010f208738407020fb10eb08128c05ae01eb04ea4343e16420d0f050680c143aea1d650106835641f12043f02fb8151e01be1e0482fbc3b8413b20d49058281cec0bee0517816b8270417021d0106c08230432020be5028b41cee070203110ec0874043c820d81016c81744330205178d008060436121e0082fbc07ac03e61c950253817521a1f0d0f041182adc174a05f706ca81224081e1b8501c28145a0bef0b210597817dc14d2073b06a5c037c1b89073b859081cec1a3700df0e06434fe060204fa839dc2c840e760d3787f28037e3f2a00de839dc341c01ce073b069b834fc1a8f01eb04378005c1d0218e1027a8059a1a7f0b21069f87e540942051106a383fd21a7f0c0d025381f9201cf0ee1058486c24158e065307408638401cd05f78c7a87de414d20a01010082c840bee1e4502068203439ea0d4906838005c001a01eb0d34834fc03e21f7501f180fa432421fe8869fc2c841a7e04a082fbc3b8416420d430250828a403e205f7068d8352c16121b0905658151c0f2200330e8080e04118201eb018f87fd4140e04a7002a4151e002e018100f5823043fea1d0102a381a9e0d4e08290e7042b2e1dc20d4905828341c002e0aca86a5c09041d120d4906838005c00ea04a704f7c71a41ca20c410e2086b8413dd0d1b877081c041a360e8906a482c141a0e09a3000b801d40302024702538001e3d021c6900038394413f50d1b868d815541a920d07000b83fd403d60d47825381fd21a3700a10cfa812c43ce21921068d417de140202010770802840e721bf50cba82fd41a920b0506838005c159609a302fa8060433ea1ce902fb812c215970ee1058486c24030208c10088866043a021e4106c086c041e8205810e8882d243c320acb07884350e16420819069fc7c541a7700a100b0812c40e1e01f8855bc3b8413b20289055b82c84188a0b970222434de164203f505cb877d2156f0ab705908358409421f9506fa81b420e770b210dba82e5c0be90ab785908338409421f9500f881b4439c219f502354208e148202410770802140dea1f050d7a86c1415ea0dd5024483b04070203110e80879041e8205810e888035c066609f500fa80d043dea0d108687c290404820ee10590802841c521989077a8343c1a670085037a87c1416ca1af50d8282bd41baa048906998208c31ea) (ReplayFast.packedGroup 6 0xf30812fc097c19421bc10045829a4109d0713838982fda04bf025f055081a4432420a910db88022c31620a69026f82fda04bf04c30232829a417ed0acf85678119414d20ee105908097c109a0fa9002687e841e2a0c690155820641452061f033487b3408d21b9505ca83414311a088d0e4c80664072a02990cd4875140dae0d13026480cfe1cd201690134803c4067d061f864c8187c19ca06e306a983b341806098906ea83e2435aa1b85016a830140f0a0d1302648262e131608b28601c3b84034200f10601828ec16ea078d0689813240c350c03852081c0416b209350506875d4041a0d59068981324182705d50e4a817ec3cc201e70d08871e418250a3b8635828ec329a0aa900a68683433f2080d0e7a81b1c09920bf3808d869a214770ee10380830441a2604c902a1c150c14760bf3060182f440d2a06cd0d328074c33aa1e61005f82d1c00920e750d66810440702015f0e808644400e20ff103a586594313206e100ea4300e18060bf307748027c0316005485f9c1c0417e606808689c344c09dd0d53852083b840e0207d5078681c3437aa0bd50d8682c340b321d0d00d08354a18d71b4d01ff4187e0c3e0c6b028581b5c1bf218890dcc829aa0a17078d0506829ac37090c6b85ba875d414d60784830fc253406ea06d70572429ae1dc20a6b0c8c819840c3e0ee5031487b940dca0b19072a86b943a8a0b7b0361813240632011b06ca831ac0741061f8500808041dc204c9030f8142c15f7194d0f22810341552014d0cfc8203439ea1a6901f48751416f606c30208814c415f60de106ca83ae40741050b836b8355c31e21f01028583cc409cd0a6b8770829ac3a8a19f904fc81b5c3dc90a6b85358187c099200bb036b802be369a02a906ba827e417ea19750566821a416f608e7005780eaa0c3f1a0d02ba81b5a14d70241077083b940c521ee5037282c641caa1ae5017282dec0d86078f02648290a0f1f0af7020f8214e10a60c6103c74214e1482024105a0831840f0208530c888060c0685085387708214c14d60e190166806043302061f06c0832443c32078a851dc1b541a9a0aa502a68632411320a3b056a40eae07561c8105ed40eae0e02068101d582bda02ff0a4100bf81c020a870a41012083b84399a0ccd004281bd4099a1af50d0282694319a1b0506ea823343a8a054280bfc1f541e1a070d0d8682c34019a1d0d01ea8104402fd05fb834081414320a1f4d02ea83564392a0c4700f3834540bf6038080c5c7fd417b70bdb07444027e0d860af7004f81ea400ea011b820882bea013f01ef020f871a416820b47002586b040b021891004f805dc3a021e4107a68046c02be06e903a686c240315002f859080144346219210f80823840792002f02504262e3ef20a43877080684063202e50772818a41bf21ee5037282c641caa0ae5033d8751436020b7b052140aae0556098b00438347c178a0b5a857dc09041dc20af7057d83b040f020861037080d0c1182061f0e80834540e9503438520818bc00961ac1006080404068605010d308231a1a3f0a010100802840e72064d06ab81f2432421e71068f8033a010f06e300438253406ea0b5a8043c021c10260d5f00718068416a60a0d0eba82d6a01c71f8507c282d6a1abf194d0da682d6a10271b8503c282d6a16a70a410770803c407fe0b5b00adc2aa4029a1a0d0cfc8203402b61cf481ffc290405520d7502ba827e417ea197500adc2d1c0d8e0af7002586b04018205810080874040a020b4d01a68230435d2030100ad80ffc068500878334811a416b506e3837183b8216b700a101c7837c4111204b105ad862c213170a41012083b843a9a190d05ba87e641f32078d0086828141d2a0989066a863543c1a1d4504c582d3e034200f105888250409821d010680816043182004b0123824440b95098b8dcc8262c1642092705a781fac31420087060040aae109e0b210050837c40e5604b103d9879c439c219210c5086a8412420de9050d8650214771e610d0881044147505438f308150a17e71a8105f94300e1a9a054d060187292067f033f047341dce140204010450877241bd100bb8770865340f1a094d0334828341552014d0d06867e4101a1cf50fc286e14001a1a690ea28104417b60b7b03a7802be015e067a812fc097c178a0e4501ad802ec154207730283402ee16421bc10e5081fcc1ac20bf70650802ea06b700a101538119c15621ea501ad42fce17e61c8085edc2dac0a3e0a0b05ed4143e1dc20651015386e6415620f590350872c406c603c3030d4311e14820ee1038080d64126a05d5010683564392a0f890f268311a067f01a1057b4033e16420e4d04708033c17f10297859080284124203c90c9087c0411c21e71079880a5c0941088f844782c8204bf00a1012f820de10ce0aa0812fc2804040200a10de087284178a025f041b831cc0986073903268292c05621f01075880cfa14970b21014d81284375218a106f086fe417f108378590802841c8a02a70fa28178c0546083706f08292c1752081902874097e0fe6025f015887c040555025f805080cfc04021e710d2486484152200e10d50824841972005101d4862c439721a4d00dc82fdc194202bb069186cc41a1608268567c280404020b2106328343c159e0a4d0126871341006056100f080a341c62044d0c90837843e020a91047081c543ce20ac5079886c5437821ca101e180d8c05360d23040c8097c1351080380508200c154219210f388222a10070b21005086f0439421ea506b0802840962072b0f388130c194208028567c2c84159e056104f88022c16a6081306b5c17fc1322019106ad80a4216a702010590802841ac60c4d04278288e37821ca100f887a941ac2072a86b1c29a4054e0c73060080a8c1007192101bd4356e32420de105488238402aa0691067542b3e040200a100f080a341c62044d0c90837843e020a910600823840e2a1e710562869441e621b150de087284159e006105348356a0ef705d703bd4356e14020b21014d80a9c06c6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa010f3883ac4138619210f80864b40f9200810245408fe03f201e102b083fe438c2016080b9c1c04327204710700805cc047e0580841bc1d5413c21e1500c6412ce0966192100f082d9c0a32092d06f082a4414b2012d041b412ce0eaa09e1041bc78543ca101bb83e487634324206a10470879c41b1a00a700dd82dbc0ac10173852081c043b6203c100b942cfe167e078085adc7de40a6f0a410380812240a6605370217801520a6705330ffa4070e10f602d704e082e043a020d81046086e0415c2065a8299c036c057e05328217c2dac1416051f0217829843b6203c100e1410be1482070105b58282c0a3e0981029587054327204710217414ae1dc2042103e98360437621d8102954286e05620e310053806ea18ff0a01010080ac405421f01035083c041d420c7f02004227e3b02007e829bc036c057e04bf069383104108205368093c049c34b10ba385d18227c14361e3505ad870a4106e0a9285d3c1c040c5e013f04608630412ca0ba6841bc3b841912076306328289c117e0e450425820dc0f82066107b287a2402a60af306a083304085203d3046080444330218c10147806cc3a021e4106c08340409f21b0102c0874a413d2062d0f0c8762411b20113011b8323409660c37852083b840e0200a10340830dc0192096506648656403521e2d0238812c41e220f810f38838b43252192107d086784132d0837877081c040992056905c587de4106e0ac387b287a2402a60af306a08330407a608c1008880a3c03661d010f20816043a52062d061b8032414520cc900d4811ac15850c378520830dc0e0108378058820dc052d0b8b85c583b82106f07cd0d16820dc08320a4f021480c2c1a810c378700864e4186e1958841bc2c840142083702dd808640b3e012b8c90809243ce20a49025880fa43d620531009586822106f00a1041b826aa0b3f1fe904c980e3a052f0297018342d6e1c8a0b5a8005c029c38c2026101588002c15b50a1b87228286a144f08bf051383b8214370a1b023f813240b3d03d385208260414c21911048882b040b860f8082cfc167c07a6040f05f3825bc07df03ef0df08298c14590be7812083b8417ce089700988239418bd059f85fb805be385208f9064483b841eca0f1902b487a241772015300b74289e144e06ff05328167a02df1dc1061080f04327204710231404de17e21ee481e9c0c1c065602a306ca80b4c07a61c29009b40f4e07a608f88633c7f4412b21d01028086c040b020159032d40b4e145e08f9078c815a41da2084b040f822fc045604f9031d81ee411f2020102e383c640ad20ed104258207c117e00b1011586a4409f21ad900cb8000214370a1b064480b4c05fe07f304f1813241e32056907688212c103e08bf0115813e418ce063b03dc8065c071d0a4f8ef880e3c02e2022d0e16830b432420de10d62810b417dd01978100802840d8a017100cb864841ae2099105f7818ec092a0879027f4065e358a03a705f7821e412f20197031d408ae1dc2028f01158293c198201130160805bc3cea020e82e3c212c083208d902e3813e202df09c70530833a402dd09e38fbc8183c1e31030b84a0813043a020d010d80816043182065a8307c3b840862060e8137c080404de030b0000409be14020201036281fe402e20bef0d4887bc4105a026e8169c0bfc05a5060f807882f1a05a70241077081c04099207f3078c815a41da20f6505dc822fc3d1202bf057983304071e0613847281e043d8206130064864e40b860c210169825640c1e09e28309c118c02ee03c104c08184c3b81084b8de28207c1da10947842c82fac00490753816b801fa14370a1b06ca8193c091208490f2087ec412a6075304a3870a4005a1fcd0493820a43ef204c90425815a43f5219210cb2835c41f9a091a84a3c251c1da107538cf881d4a14370a1b063381b7c05fe098e836fc1b7c0992091e83a9c17c404ff1c6101308073c04fe0752848fc3b841e321f7902b48247c08620a0b028f82dac0cb60b0f04e58106412be07a7027c4247e1dc20f190fbc815a408620bc104358147c16d60a0b07b282c3c01621bc480a9c7f4412b21d01028086c0402a50a1b817f83b44143606df047c4286e1dc20a1b0218874c43d1218890e388247a14371f79078c82f0415fe04b2844fc08040d621ab1072280004156206a10e588227a0fe708f1076842e8e152a02a5006b805ac0b020ae10080874041b02050104a082e0406020ba303f98286c19df0651024c82ce431120c73050380b9214370a1b067782ce214370bf103b940a5e140204c90303c015c0f8207cd030382a840b4a1921047080d7a185f0d4905828060436121cc10617409be1a16026e83f9c7b9413f20651023f42e8e068e0ed105d1870a4379a0e45038981dce10be0c43809b82fda0e270ee1024c831cc054e1f7905c9810c403550ba3838b813e409ca0ba28109c2f34042500cb85d08097a04270245012f4083e1772020f0c9c8096419d20c2101098194a041f0a410107805bc1f0209c10ed8808fa04bf0acf0fd283f2434aa1cc50d4a82f141c8a025f00458032c14d20b21005081c4c072e032f01ed862c4188607730e5081fcc09e207eb0c5080a5c09620de90f388648435420a1a83b9c080416420aa102f083cc432420de10f8086b140e62083104708137c3bc20ac501e4812841436077306f4869e41a1618a10d98800c41b520b8e8065c20fc01960827010083b840142096900e682d9406ca1a450eb283594148a056502dc833d419021e89056b86f043942084f00178648412420051034f400be14020b210e0080f341c9a08e10250802dc31420d6100d88773432820dcd001783ae407921b150c58837843e020a910ef4818e40b9a1da500aa80314089a0b250063865c4111e1c4501c282dec0d86011b048b83514339a027104e680e7a0197020100508209c039a05b9056b8728400ae084f85908213c324209210ca086284019604a08427c2c8411c204a10c50865041d72002f06f0862c433721cb8856bc2a8415ae) (ReplayFast.packedGroup 6 0x19d507288104403d6085701c080c443b021e350e80879041b021b0103d6801c40b0209e90e888660436d21fa90225434fe1a4e0d0706a381a5402af04a70cea403fe1dc20a890078803fc165e0157006b82b4c379a0101027a81404002e0d3e80abc21bc0c5e08c10088874043c821b010f0883d041c8209fb0dd682eb402ae191100514055e14820f810d3082d040422015707608169c022e1ec10f5a8111a0cc702b90045829a40cc500ff8023803ac0c5e00ff02f34198e31d202ff817f8343a051702410d08807cc0702028b018841a4e04020241077082b5c109e002f034983bd413ea01f505448276405120ac702998149c0f4e0b1b033181a24050a04050fb280394037606a3013087184075a00a700e78249c11c202b104968639432421f01054887ea41f4219e1065c801441e02012d035f8002c16be0adf004c817a409b60c5f0d08802fc153603810188874043c820e11036d8251c08520c0907f082cfa0db71dad0e5c86f2411ca0f7504db4198e14020b2100508084c02470245019c807643db2198503228048c09621e710dd4872c432420de103508678414b20ab103314149e0a4e06db01324149e179a19f1034442b1e082a052105e682b1a0d270a57056381a4c148a0565029341a4e0f4e0693029381cb4042604048349c6d14042609e48563c3484082a0521057382b1c133d05278293814ce1db21c45010986c820a4f07a7058d863a404261f65068782a54014e02bf006d8238432420051000582d7c0a4e053283d3c2d140f4d0ac7849086c5432420a910f3881134158d0b1b84c28084c3511064b877082c8401420dad0c5a816b4124a01250cd687c841e4201c504d6806b43d5a1e2503ac83ab40d5a004505f883fe403c2028d07188363432420de10f8081a8438020c0104f08769436aa1a310ec681aec31620e3904ec835240c961a85058d87d6401e2015f0e7486c240d25064b81008349c1a0e001700f5822d40c960f6883b7c1dbc0a8a0ed102328310c0966083705e2828041dc20a6901c783b140aea09f30531420de355a0aad01c7412ce141a1d7501c7427ce3f4a0a8904ec82ce436ea06510cf8806ec1aad0c4380a6835d4071f0a6901c7878a40d621ab1032881264055a1cad0d2a80a9c18021f45078082ac432420de10f8081a84003200e10550812543f2202b10e588310c04df0fc1065680ae4174a026f06814310e1886095f84af80ae4174a026f05c94257e1dc2095f0256862b4115a00e9074281a14015a0e5104f94257e174a095f0137c3b841e5a072d0cc28261402860b2d0f9682a2408620d068621c28041dc20b210264808fe0572076b00ec800141e5a1b45039680b14330a098500a186cb4165a18950544810c40b520d47019641dae014e076a81c7c0e3c047d048b824580bfc1885023f8c74808fc057202ff05f88310a0f8707c3013780c0a047f02b905f88122e10be02b902c5c029c04ce000a8447c7ac4170d038f809486ad41f821945015c82e94071e0997877086e94132e0a89047c4265e1dd2099684f9c27cc1512042f8218810ba071f19f102f8863a4040204df068180e3c0d8a037104478162c3521038f810082c840142000101c78122c10f219f50d48801e40ff2023f02598648409e21ac501d281cc4106208e1041b80524014e0b6705468167c1c621d2d0f80820641e6207b3065a40e3e0142048b050dc12c43ce20eb10c9087c0403c202b106fa82d9a1a070c01078082ac432421f01035082a8403c202b10e5880a5a0917020100508122c04c21c61005381cac11c202b10c9087c041e0203710000826e40d721a91003c808fa09170201024586a441a0606c501b88162e04020b210050812c43ce20eb10c9087c04190a07c902c58286c379208190d9a834ea1a070d03003c80e3a1a0702010050837c409621e710e58864840d4207c9011f82ac400020d2d0c9286f2209bf09910d288137c0521048b805081654111e09b9063bc0804014204b10f3886ea41d621cb10c90837843e0206a103e483e8401c2099105508755414360ab1060a83234000208e5063b87e543bb2048b06818270a18ef0b21063b834ec03e20335065a8293c0b5e1ba5038081a04132e1bd106028081413aa03d10ee882e2411c6065703a98282c320206ab061741eae1482070105ac824d41f1205d50106868440f5601030c9a4223e3b5202008357c014434621b71026fc64843e020a910470879c41c620691014b431de1dc209d9014481b420edf0545056b8213c005e0a6903b782d14082a089683b7c2c8414ae076f05738091404c21c610142831dc0941076f83b7813620f671d6103d9820e43e2a0de10146815820d3f1a550153830041e020ab10c9087c040d420aa100f080ac43962069e83b7c370431d20a0105908084c06421d2100c287a14133e051b049080f2432421f010d1881dbc31621a9504b08137c0d5d069f814281484052d0827813283704104d002f836c820040e42021302964213e14021ec505f14295e17e20a56856bc2804128a014505428084c33f10be3850083b14390a021304fc41abe0a4206af04cf824841d7203c90d8a864841bc21f010548879c43bc201550d188113417c618b08413c10540f4f00cb01324048e10f219f5009141b6e138a1ee483dbc1a04092207b7036d41b7e0e021e81036f4257e18020f010558864843e0206a105508078405621cb105f880a5a161f044d014b41b7e359a02108109c3704042508db8cec8236a041f1c2905178032e10c6025e844bc225c09b20dc100654317e01321e6102f44225e10c604d88531c22541746096f809486ad41f82194504cb414de0356053682cfc28043d62053b05c3835e43129029785908028416ce00a704f8812c43e2a1ea50250807c41969099784cb8035c02d60ae106c082e04052e1f788527c6a4418ea03e08617c2904185e0ee0814bc3b84086202d700d54265e1dc21f790218812241e32042f02b441d4e118219810e8083604360209c10ec081d4a085f0a41021781c020917)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5b70cf8817c403ae0d0304db824ac19c70ce3064c4076e0f9218f10ec6864843e0206a10470879c41e6201da8671c2804198e1f01079883ac419c607b701658077c0cbd07b78e0083a84324206a100f080a84052d0ce383e487634324206a104708076e1b1a02968663c02040b7d02cb812880b7a0b6f0bf1042f816dc05960bf7066d8328e328a1f788165c0a541f4a02cb044a8328c191f1c65064c4328e1dc209b7065180b9e01e208f884dbc069419310ca380eb8336c02521ab502b482e9409be0d0300378326413ee08f9007686e941dd20f1905008080404820ee1049581b1411ca0ca3032bc3d943422023100f78195c15360caf05078282c07021d8103c0874041b0208410f0887fc41e8209e90d10826dc09f202e702b080784089a1921054886b140e62083101e68393411c20ab5064782c94083206e106638076c19c605a084dbc29041dc20ca50da8826dc0f6e0b11003480da438f20c3102c4868a405c20f8101cd86d0404210ca3837c81fe4194603238d48810640b6a01e903b5813e4064609c3061a812d4192618d10179401be01c2006f0ef04270e14820241038081a04070203110ec0874043c820d810d80827043fe2058104f482ed4344207810da881edc16220b6904e183e0410ce039b034b868d413e21f6d0c7a8380414520d3a8191c090410820441019181e04003e09c10c94876c413861d01012780e04004d0ca3812083b840d4a01eb0208814ac195e0a0f01c080c44376a07410e80879041a0209c10ff8802e41e8202d90394874a413d20e4106da807ec12560c9b8173823940ac20c9b03c0873a40dc201db047a8328a03f70a41077081c040d020b09001980d04081200d90020876c41eda0d1500fd838040922035703cd870540eda02ce8649c1cac3ada01b106708158403c201db0c9086db416da036c8121c75b403620243064940c8e1082044100114323e0ed607b9071a80524191d092b84958080213ef0ee10fea823e414020ee105aa835b40ada1ba5078c8282c004e03810188874043c820e4104fb80784089a1921054887004156a08670c94801043b6203228433c29041f0208f50220811c403b61ce9034b427de0ac202e786fa813e205970213026c41e6e1dc206810cb6817941e2101db850080784089a1921054887004156a01da8127c1c0413820fb105c0874043c820d8105a681ad412da1be505f282b8434821af903ef8093c02da0e0102748085c04a60b9f83d082ad432420a910470879c4161d024f838080284049e1d510064879b40d9200d505cf815820b6f05b7066d8075e3f420c9882dbc04a4356a0dc10ca2832643f4201a50e328137c1a060ba507d286e940b6e1f788671c29b419c505b7878c83b840e0205b703e9c3ee401e21bb103d880b5c0d1206e5018c81f4c13820fb105078282c3a021e4102c780e0417621fb100eb81e6c07821db107008007c1cea04410438839b4125101d7852081c043272047100eb83e040046066d0165829d4125105b7826c83b340b6d006f8c908378411c21e7102f080a34052d05b7877483c643ef21ba5047c828041dc2056902db80a2e3faa01f505aa83d5414160027027c86f1407020df50e808158400e20ff100f086484380203cd0726879c4164a089b07b280a2c3252006f0200869b414da0bf88145c290404060f810136811c43d82028b0173827da0b6f00a102db80b6c09f20df502b08219c03c105b7810083b84336206a50118810641eca076b027c817ec04060c4b0472824aa0bf702410ed8801040bf61b5104e180e1c1a8209410e80827040b0205b703c04270e014204290ea086f143e6200b10d488270c101505fb8120817ec1a7e0cc1023087404344209c106c081e043b020841061a40b6e0e36084102208008c17a607228173c71b405cd0203852083b840e02020307c0811c408820d3f0e80878440b0202db0fea80e0c0a5606df016887b841c0102db8660813041a020a21016d830821a7f0ee101c082504004e1fd506604080e1dc21b010505874043faa020282fdc29041dc2070106368250402821a210260874043c820d81068086c040b020e410ec082884004e058f0fea80b6c32720471070083e0400820356816dc29040e0202d10f70876c41c020f810f4081104045d0c5b862d83b8203df0ee10118807ba17ef1fa1078a87962188f00a1027f829620ed70287059542e4e3c520651024c831a4054e064b060083c0415621c290656864843e0206a105c982a8405621cb102c981dac053e0bcb0233820a4188e0fa505d9804da0edf079507d281dba066f0f150ca280cda1a1f0d0f05fb4217e1f82058b06878217a0017085f03578002a0c971a5506348340c054d076f83b7821341f52004d078a831a43f1a0f8d07e48192c0f5701290d5a83f041b8207ab0fbc83d9409b20ee1038081a0405b605fb04cc801d438d20d3f029b806ac3422052b05b58282c03e60caf0236827d403ea0a8902c780e0406221d810d14874043c820d8104f487ee43a22086d0688830c4169609110e3c8211c1c0105fb82fd83b841dd200ff069f814dc03560c3f04fa815a40e020c110208807ac07021d810e8083604360205810cc0821b40e960b150430801cc18421e39037740b6e0e0206810d408059400da0855016d819520bf70ee90770834fc187e053700d5827d40bf6041102b4417ee388203810e80816040bf5074b852081c041f02074b0d30814540c6e044882fdc1c041e3205690442870543b6203c103a5814541c0107ab852081c040d020b59049a83e24041a0d590e4a817543f1204110d0881eac125203810188874043c8209c101d880b5c1b621fad02fd4192e0c960693025683cb43aca0fad0efc80bfe17e202fe8349c1a4c0cc603938e3880e4c14ee085703cf40e4e17e206cc842bc04dc10ae0393007f4215e17e20bd0869fc3b841dea0d268331c3b840cc61c4504fc814b433f203f105e886ee434ca06cd069f83bd413ea01f5042b8281c01ae069502c087404070201eb00ab4215e0992) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x35381008028411c202b10c9087c0413220f01075880d4c352104d38100816d40b2a04d30175c27b4041608e1015880a8432421f010350800640f9200e106f683a84366201df01f083a441ce20be10dbc80baa09a70ee1020c81a9408220a0f029581bcc38e206fb066387c0434a20f3107588014c0a07096b0de2401ce3ef20ee100398140c063204d30e3441bce1dc20701016b81ec413820fb1050a874043c820d0101c082244042a092903a081bcc00450073877080b9400ea04d383528020a00a70701062d8079c070203110414814543a021e41065a83804006605ed0f9480f0400a506978c44820cc1b890a0384478280c3ef20537032887be405720b8f07228320c03c70b210d488078c132201910d2880a443ada192106f087c04152208e10ef0829440d22069685c7c165419a701e90050812c43ce20eb10c9087c040f4200e1055080ac419a60b8f00ff414de1e32050302b4418ce1dc20a6507a4802fa171f00a10e628286403d204b10395879c437521d6d0c90837840f4204950fc8805440b4219ed05c78324a00a71d7900b68621214070b3103a88280c18af1f79062b81d5e10d20acd01c582ce218af0f19062b80a9c1e021f01015881d5a18af0c570281c0e2c11f10c57877082c8401d203190250823c4103e00f10470824b418ae0c0d0c9082a441a8219a1005887cc4050e19e10096810a40a050a03832887be41c8a02b9010082c84014204a1047080ac432421f0104c883c041d62035304054223e14020b21019c80764000a02c50f9682614365a088f01c5866143df20a0305bb827b403da0b170c9086b1410621e490c768286431290b17800c8038407c207f9058b42cae14020ee1059082a5400d605810570804043a020d81028080e0412820b81018082cac0ba7033900ec800141db21f2d04c286cb4141e02d7035280cb4111e01510501862e4330a0645047881c5a111f00a103d08648410621e710447812c216570201077080284187602b905958067e1cb2065900e687bb40b720eed01c2877343b0a0a0f027d819443df206a5067a817fc03c60dcd04c8869443ada19210f808067c38020a5107388174a16570e45059541ade164200a1012181ada165708f9032887be4165501ff80ff832d212d700a10058825aa16571f79016b813ec38e20cc70f8083c0434a20eb107b2801fc070701270405c202c35210127810080d4c0141080b84058028200ff007f03d48316c00e9007f8770801fc0d4a04188339c08040142055b01a9c1fe406a50c3b8672823c4068e039b0660835040e2e0f75021481d1c187606ed069081a1401d21aed0576813ec18b601950276802c43e6207b9071a805440f420a510c9087c0418021a51015386a4218771f790500808041dc204fb05348016c0d4a0c3b0dfa819cc0bea0bf50dba802c40f720e3500938210a18770c3b01c18648416560555074481ee41c6a045a8595c2cac09f20287020c40e0e0f4209910fb082a8407060b2b005886a4409f207b9020c42cae0da20b2b0e0640e0e1fca05550744838d402a21e65015b8758419690c3b815680a9c18020f010df4864843e020a9103d08038433c20081075280ea41876038307b2430ee0da20c3b0e0640e2e14820ee10478803c40716005305438315c070e1f810fe88330408c20c350e80807040c65038380588321a108f0ee103ca87514054a07190633878d408ca0a01010083b840142084701c18213408621d31029b8313e1f8a0ced052680714370a080d024c8313c19cd038381c180a541782075305bf8070c14c21ce9029f829a409a6074b87d4801341d11053f850080804128a014507e2833b4081a01c50217873d4101a004d07ca863b410621f910176864841bc206a105508146439da053e81c1c2f140dbe05368423c04a4356a194501f1810bc108e0b5b84268013416b5042f877086e14085e1a688423c29a4108e0383061fc10bc1dc108478d96803a414c503e3877080114085e0f688633c3b8418ce084d0218874c4011603e305a5c3f04328a045481f1c0f8c0932004504c281a14370a038505d140f8e06ae053785348134e0a8a04d281abc2804040200a10f2283f1419da0a4d00e286e14101a1ef10627c35c4324208310f38814ee0a7604b08633c319c02520c4f02a282f1408ca0a690269c0ae431d20ba28127c17e41b0a1d8501274313e1e2a0c4f0fbc4319e14d20c6702328134c0a8a0cdf01ab814dc0dbf0f150fbc414de0a6e06df01f1806ae05720ba281f1c6e1419ce07c701f1414de09921b2c836fc03a434d20ba2866fc6ad41f8207a881abc0d5c02770fa9002682cbc1eca0419057b818bc027604fa8269c78a40ca204990634801ec09a600378fac8020c008904d381278020c07050c678cb48119418cd001f84208007a18cf05450633870a406ae0fa9002683c54165e1f79016b8006c09da080d0196801d417ea0e8907e082bdc38820fcd02208134a18cf0c6701ab801de1f52004d059780b5c003600770744800dc02a60cde8633c0d5c174f0fa9002683c54174d035785e280d5a174f099505d38319c19bd038383428261414c5007b844186e1400f605f8801bc3ea4009a0f15059782e9c05ae001b074482bdc02ee0037027d42e9e3332099500a982e9c3b8103578c7480ae414c5024f87428661414c504fb816b813ea1a77071903b740bce04260c2883b7c1dbc08ca0a69017941a5e19a604a08179c0bcc1da10867847080ac4054219210f8081a841ae20f010750809aa1577083f0619c30cc069d01e7877081a94082201e7065780e040e820aba81c5c0e2c00a70c210029805ca17bf1ee505b1c2d8c17bd02f382a280ae405e50aa3822082a8a05e70a010590816dc13bf033900ec816143f4201a50e328277c0f420ab50c9082a44089a0bf102b080fe4074d05b785e2816da192701b10eb6863b2138718d106508685207370ee107aa803ca0b6f0e4502db4197e16420f310f80829441c6208d102d0827c40ac20335047681c0a125706510de4416de1726) (ReplayFast.packedGroup 6 0x1fd10510825643a020d010280874a413d204c10ec48056402260cc1053080e441eea1ce9006a833240eea01a906234188e1482024107708188c0ee71f9907cc804343c1a098900c4803c411e20af305884188e174a08fe85efc1c040d021dd503e882814380a04050478810ca0fd7089502e08097a11ff01ab015c81dbe10c601d703b78319419b5076f83b782b6e15b604d90659c3b84175e1fa5029a83d64332a0cb2856dc365419320ee1041f8082c16c60b3103a882a5411c202b10c9087c0413220051078083ac410760adb047f8235c0a6a0f590cca87394391207eb044d815ba0edf076f074c809941b2a083f010582f7c11c202b1015087a8432421f01035086ee41ae20051078083a840c4618b080d5c1e54158e01ab03b7836540572086303b98209c17460489064487e9413d603370f7241dce08fe041703b98162c014e0367047081464056202a1018182e8c32420de10f8081a840ad61fa506b88038413220495078083ac41d4207c281b3c0d9c19fe014b0575411fe0be2047f0005809fa10c708950065406ae1dc21d4504038225403550807815c8225a158f0ee1042683ea4009a0f1507e482b1c18ca1d45040381a3c14660863001dc7d9433d2003b0d44428ce0d0a01950276800ee0d860b7b0429c2bdc02360853001d41a3e112a08468429c090410a60ee08403c3654100e091303428249c091203ad034781482100f0807044a8218e10c60ace8403c105c12e60ee10fb2867a43512067b036182dec360208490dc082c0406021d010f20836041a0205010460822e40dd21be505c88240402020113002582ccc3aa208db040381f9e0fce02f88563c1dbc1b2a0ac7051986ee4091207a68519c28cc10bd0ac785638343e09120684842fc217c1a1d0a33812280eb4124e041683f3c3dd4161207e681a1c17cc036d003b8e088304438820ec1020f821841022003b01a141f3e108e02848659c23e4040200a105dd8018419650bbb840e87bb41a420c1d064087e84177605fe855dc2384056219210f80826441d62089a8659c0ae419321fa102a283914178a0cb30655c082c11c202a10c9081a840f920ea101658077c3be20c7f863f829c2175f046500e58326218f7052b05058283c150501cb8fd08151416570b2b00e5863a418f6073783288126414d20a2f05e280ae40e6e0e45015382ebc18e50737861382ecc32ea0785055982b32184f0e550c448309c05c90c7b853483914178a02b9063d4013e38e2004e863dc31ec0e6e083b065582aec11f208cf03e782a54146507cf83e7828ce107e034f0e00828cc010107cf8500829040402020b011182384056202a1078c864843e0206a106b883c041d42197102b8812d41eca056903e7805ce1772000100b987dc43fa2041d02108288412b204010e80879041b020d010280823d434721b0104e087d0413d20e1101da874443b6a1e19026083e040832034700898081c0b0d0abb855d8219e10ce020a8655c154c180e0caa839bc23e411e204c90033c7de41eca006702b44072e31d201cb039b8194419e6081d0f76834840bfe02830333433ce1c8a0bc5015c831ee18f6047e839bc29a405720bab050180bdc0e6e087f859c821fc119e0cf2839bc1cdc10760be70313c17e4119e03f485f3c0a9c1386039705f380bea0e6f00b10f9881c1c10760737047c41c1e140202010f22833b406c102f7807080bdc3bc1073787708152c0e6e0843854a8082c11c202b10496864843e020a9104c883ac4025a089b048c8210c0e0e042906468189c1a820f49021141cde072e0a7305f3c0d3c17cd0cf38500808041e721bf506794233e103e063f00358160415c21d0106c082504170208ce82a5c280404021e290e5680a9c1e721bf5042186dd41186063f00358160415c21d0106c0825041702053a8501c678436aa02f78c908378411c21e7102f080bda17570f0105d580a8a03971a550f7c862e43342012f00ff81eec039606b782228761418160c4483ddc220c0bf21df5049780fd2039701cb014a81eec13870a95047c823c4103e1bc480ffc2ce436ea05f5043f824ba039701cb0649c2a540416001d018181a5a03970397041f80d3c311208f105f3404be1d0a1aed060582bb20a770b390dba821fc07350b2b809486ad41f82194505e282caa048700a101218146405620de10f8087e441d62053a8121c02840416024302ca807a4025e0ca1025881cac375201cb0649404be1d22012f00ff4090e1642024302508270c01c21de10c90837843ce205e1035b42cae16560a69050142eee13221a510c9087c0411c2020b06634280e140604ce82c3c3b843c9a0587004482eec0a9505878520809041dc20681078887f8406d200f703c08161c092200d90ff681cda02e71dc1061080f0402e504cf826787de41dc20f19020c815a41eca06a50507814ac08221a1104ed82c2c12520caf054d80e0406221bb50e80879041a020f290ff8801c41fe209e90fdc80ed407621db506da8044c09a504cf87f687de40ad20f1907b2809041dc20681011886844141e0a0b02958133c195e00bf054d868a4070203110dda874043c820d01079487fc40fda007107f8827a43f7203b50e8880ec41b6a01130385802243fc20369058281e0409220a8f0420801a40aa219e503c180b0a0e170a41012083b840d020f1102a581c2c16060131012586fb43ad20f8105f680fb4154504d3877081a0409a600890c4c82c240e160491054787b5406f21c7904da4134e04820ee1034083c443fc20369058281e0409220a8f0034834543ea21d988501c1be414061ded003987be41c8a0a01077082c840e0206810fbc8134c067201d9000287cb4365a032d020881a94141e052b051b8079e0b6a06f300f3802fa146f0a3700a8827b4190601878d4880f84030e01908269c3c640ad202b902694079e03ce06fb01c080c44376a0d15028a874043c820d010700827a4006603b106da80f04092200410e0a81e6c0eda0db08269c134c06a6020b064181bbe35221a510f80871c4198d)))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbfb0eac812040b0a030d014c83e143f0a088103028715404aa0f050f06872941902094f0305819bc36021b810e808360407020b81016b871c419fe08478d5a83f0414aa08e7062a4129e374a025f05ba80aa4094e08470e12809da094f0ee103ca86894123a0b390e4283d64175d025f812f81e54344a091d07d281c641dc204d905d78261e1eb208f8812fc097c108d027781008097c16ea0c4d0154826b404ee0b38812fc0f6c1d4206a101508097a0b9f0af302e74097e0a8a025e8423c211c130e011d00d686a140d1e08448423c2dd43aea1c85034783e12130f1ba507d2829a41dc209870ea28211c18520a6284c3c3b84394a02c7030282ebc0b470f5902d14236e08ca08da812fc1a2c1742025e846dc2f140a8a18e90367c29a41c8a06ce813bc3b8404ee0f848367c1b3c057208db03d28261a034f0ee10ea282a243d2a19f105724261e1dc209870ea282a24104e047b8e38804da130f09870413811ec05ff0bf1074c411ee107e08a780d283b42130f0ee107ac823e404020987000083c0419321f0104534236e31f208db0e1481e94374a1b19077481c64174a0fa5047f4236e1dd21b1903d286e940e3208db03ca82c8c107e0a9500d282e9409b20fa5023d83b4211b70fa5046d411ee11ae0bae846dc2e9414c60c98827bc298c1d3106cf810081b14040206cf027b835c2184f0c27020a834ec08ff0bcd064481482184f0c6505d0814841912068e842fc78a40ca204990d2a80ae407cd01cb80e58148207cf0241077081a0407ce079503bf8217c020f0a990624811a4033202a7060083c0415620bab0c9087c040d420395055080ac439620231010580f0c18e6046705e5809a402d208290cd481044020d077f812083b840d021e1d035480aa435aa02a7060083c0415620bab0c9087c040d42054d055080ac439620231010580f0c18e61bc105e58632411321f29056a8798434220e1d03bf8239a10bf085f0d02815d4140a06e50153830041e0219210f8081e841542008101588082c18e61bc103a1836540bae0be3069d4217e1482024107708217c054e0c01078082ac4175619210f8081a840f420aa1004080ac43962020b01e1831cc08ce1bc105e5820a43e52074306ca8175c174a0c270311c02140dea1f05057c8375415ea08cd0d828793403d603810188874043c820f410e8880fda184f0d3b0287c143c17c60689041d8309a17c7064705d94217e16ea1b4d06ba82ce40f0a085f069d87a8417c5085f8770831941eb2085f044a8072e3d4201ca842fc721406cf0ba103f540f9e1dc203e705ba86d3408d202a906ba815d41f0a0b39013bc2a2414c70a63044b40f9e054e0c01078082ac432421f01035082a8405621cb10d8c80f9c0c3a1a1d036a835340c521ad50e52806841a760c650347809dc185103e78770809dc049e08bb01f3834ec13371a05057c826941e0a0dd50053810c4179602a3041140f9e148202410770831941eb203e704cd8319e3f320f9900868783413120189058880a94086208f100b140f9e340a1c05020280a9411e203e700cd4266e31f2099b0f1a831cc07ce0a95044b823c418ce020f8e0e80b54171606548633c319c175d099b85d28266c11e2020e84cdc2ecc0d1e08968127c3b8435ca1b99037283b943d32068904a58093c3a8a0d3a813bc2e8410c508878fc48221c054a0cfb013b87f44144209590e80834040a0209e902608762402b2011306a087644048e042906468266a09171ba5038c83ba4174a01aa844fc6e443f6a1d0106c086c041382089e8413c209c09161c988413c336c10c60827057c80d9c10bd0827869d80d9c03121f8904134336e19b609a505e883a5407e20aa50efc81dba06cf0c8901b38188c08fe0bd1074a80fc4154a1df900d54188e1bf2062281b3c269408fe1ae4842fc34ec091609a48439c29040e02084d07d4801343f420f150fc683f2410e607d5078681c3437aa0bd505ca86c340b321d0d018682c340326085f0431816ca10bf0ee1022480604152a1d45042f87a52032701930770421ce10e603670dd28236a0a5f0bc102978705211b70241077081a0431f208db0e2483124372a188d044680a64033203950cd48218c3e32047b0ea280bfa08f7047b017fc0bfc3931047b852083194054a047b04f3c279c0c5e0b4104608740436020f810c888069a11b70d3b063280b1c10c6004f07708188c3a8a08da8027c0624104d08db815283ba40e320fa5038081a04108e0165054080b543902080901f58153c143a02d7046d8013c0f2f085505e0807cc0ea607968027c2804009e00510d18864843e021c010c78819dc1e6a0401047a811dc03d604a7032a40d9e1b2a036700a5833fc1e0a0dd50d7281224124e0af901d68097a02971d590431810fa19ff02c70623c188c124e03ad012f8109c104e04890d6a80b54180a08fe8413c2794080a0826812fc225404bd0623837286e641dca062900d540d9e05320199073481224124e1f1901d68097a10e70ce50431821ca058f1c050e0e87834394a076e8439c29041dc208bb043980cde199a1a05057c83c141baa00f10411421ce1dc20873019b83d64058e036703118311c0f871c05020280a9417bd06238282875640c461f8881b3c0904043a1e0d00c48188e054a06228163c6e541a0a088d016340cde1a76085f0e4c40b1e14820241077081c040d021c11063283d64188e1c4906248623432921f19014c80664072a19a9047880a9401e20ab30317811ec0b3709e70185835041182011105a0874043c82059b0d8082d2401920f8101a480b1a188f0c4704f28209e185208fe8623c1c640c4608ff02c5c0a9438390873854a821cc0e3206228439c290404820ee103408712418921b95068286234111a1f19014c80664072a19a90544803c40616062f04398230402d21d0102c586c043932047b02d5c23c416820d4107c08788405c205aa8311c29041dc20701069d831941eb20bdf0311819ae16b203590c82804143ab20f890fc48221c0cd61959007883b3410ea) (ReplayFast.packedGroup 6 0xb428575c2bac15b5080787708339401e20f5902a282f140e02068100458201c3d4208f100d583f440fa20575039681594115a006303b78185c152a02a503d7870120c2f0a41030b81b2e18421db1036541ebe1dc20ba500f780e043b021d0106c08270434421fb5038b803cc13a21dd101e8829940f5d01ef80f7818cc18b60b8904e882664372219d103b5874040a021dd104e0837440e2d08078c74829a4100d0cf78f1481ac4356206510e568119419ed0a2b8515800ba19ef0a69067b428ae3d420d3a867bc3b84164200a105d281dec38520cf70315c36b4316a05ad049280494335a01c504d687d6401260c010780864843e0219e100f0802041ff207590315823c4350a0dc105158211406d6043105b58012c1416075304c08071c35f20239071c433de14020cf7063282c2c128a0145044182a141b8208628585c2c2c11e208730556822ba1617014b04edc37041075077b83bd833dc18ca0bc504ed41dee164200a106d6862d40b5a09250092866b4038a09ad0fac8024c18020f010c9087c040f4219e10490807840102077b03ac834ec0dcf189d00d280daa0ef70ee1063283d64035608c38d4283704118608eb05d081dea11870ee105d28211406d6043105b582bcc00960d41046181b9a13b70a01010083b84164209db019c80764155a072d0cc2800041eb20c0100d582ede3242001903d080384176e08eb00a84276e10be0dc1026c823e41dc21ea107ac8108e1dd20bae867bc08041a760d95067b87a8403420ad70427800041802192103d082ddc10be0be786e0832b40d3e0264867bc052c110f198502fc87b9416720e850325c32b40c950617877081c040d020f590f50806ac06cf1dc107e881f440edd048b85d18253c049e08b705d7421ce10be0aeb86e082baa03571ea105d742ede1dc20ba503968050c0b0a08f30596810c4176d002383708008a0edf0ee10510814ac1a020a650ec48274216570ee105d282cac18f71fd5063d4097e374a0ee9012f834ec026f1ea1009b4097e18ca08f903d3c3b843d420f5903d34161e328a06cf06ca8161a0b6f0ba502db820fc3ef219450dd281b3c1b2a0ee9012f42d8e174a19450dd281b3c15b60d9503728097a107f1bb9069d865141b2a06ce82dbc31940b6e01a506ca8328c107d07b78500867c4198e01db032f82e7c3e020a7106388168411a20eb1061c800e40f6e04008613c29041dc20701042683ea4009a1fa1078a87e341f1a0fc9061383d140faa0f0d038686f5417aa1a450d8680c340b321d0d05868064c16c60d9906e081dbc19ff0a8906a942d8e1dc208950244806041dea0a8900d382d8c02ff1ab507e0805fa184f0fa50534863a4057218f907708309c141a0aa90d0687e14370a080d0e7a80b1c15ae1d45067f40b1e174a02c6867fc2e94150a0ad706e0833fc10a706c305bd8068410a50c2786138365404ee078504b9802ac03561a888613c3b841a760c6506138224e3a8a0c988613c1c040d020c270eea81f44113a05750e0282e241126040506e0821cc15b61c290245810ca112708930152870a410e604e38d5a83f0409c50c27852083b840e020ba5061382d6406b21d750282875641f12020d01b382254054a052f02ea83f0410e60adb067dc70a41bf20cfb030b803c43fa20a2104ac8221c3a020d0102808678413d204c10ec4805643242011306608298413c20cf701c840d9e3f120dc100d542ebe174a0895034782eba184f0c27064c4032e1b8200ca8611c7e841846036705424308e18461c8501b3c370406cd0127866387c041e020eb10093833ce19a601e282c3c34ec18ca04a68611c308c09b107eb86e082e840fd5020785ba81e341a3a0365028e8783403121fa1061141e9e112a0ba507d281c64175d04a785d28129a04ff0fa506134129e094e06ce8613c6c64184d000b84398209a184f0ba5069d831940d1e07cf06e082d0c08ca0a6905d2863a40196009d0613823fa01970ba1006541f3e174a07cf039086c8415d70521044b42e8e1dc21d4507ac87a620917048b05028701411260aae8245c173c31f2048a82e7c0904174a021d02e78783209170c9905d281a3c080f0ba10203800ea03570ba1043942b6e19ca0b430d8c871c416c707a500274224e1dc20701034081f44340a0c050244834ec19b71d450152810ca009f0bc5050080804009e07950fd086e9411fe0cdb039c8193416721ef906ab81f2431e219210f808393411c207150f3883cc404160892866dc2e9419b60b63063286b940dca1b99031482b6a11ff0ba5018e81bb40a3a0ca90456823fa009f0ba50027812b4063a06ed028e832a4115a01ab02404013e174a004f078a821cc0f0a0b750da6875d40aea0f850e4280b1e09120d3b063281a3a009f1ba50027863e414020201077082e94058e048b05ba83ce40e7202a902ba82ce41746092b8fd287514125601db04fc4122e1f4a048a8163c3e14058d004f857c87214009d0b43844a81dba029706510634817e41bf219850ec28361415ca085e83b7c022c19fd07eb815c863a40fd50cff8534833fc057218e90065433fe138a1985074287614112d0277813b822541b820cff03b783d14129a03750d2287c741e3a071d0186821cc188f01a104e282b9219ff09690334811a40e8a08e901c687da4053208730563c0684138a0e6883b7c1dbc17b21bd900d082b1c19fe01ad02548311a19ff0cff025683cb43aca0fad06fc8271402950cff862386c74155202a90e548359419520cff031442b1e329a1b4d058e82d94063a0b8d0e8e86b94138a08728623c311c158e0b7503c68347406ca051d0dc68047437320cff84e2833fa158f0a4107c086c0437021d0106c080e04170202d705634311e0b5a1a0d02ba81cb40aca08ad0f4681b94138a0c468017c6474005d0ac785d08022c14d20bc5059082b1c1b5a09ad0fac83ab40d5a0b4302648249e11ce0f688563c2e9431d20e45056341dbe174a1d59024081614380a0f850fc2822041e0a08450f068729419020ba103b7409de15c6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfc106e08735403121ea1069d8043e1eb208f105888250409820dd10e80834040a02058104f48288433a2010e842fc217c00160e95058f81e9c04fe07950103409fe04fe1e0c83d3c09fc0f4d0b1f86ca87a8403420189058f8783200170c65069d8002c09ef1ea105e680622035701ab069d8365409ee084d07d4801343f420f15063483f2404ee0bae827bc63a409ee009d06908200419520415036786ad41f8219450074802b4164606848367c217c0d9e08ff0515c1a14179a1ea10290413de09ee052d0e2282a9413f219f905158217c104e083f0e148068401360e988515c6ad41f8219450cea81a5416461bb8827bc13dc052a0a2b0f50806840a660ad704278084c05e606050403806940dee01290d5a83f040bd20cf7004c41bde10be06f6827bc13dc0f9e0b84827bc13dc1b821945020b822ec070a07850dc286b540c9605b6827bc13dc070a07850dc286b541636085f0644816dc0c1504f7824c8236a0f9f04990ca28236a03570ee1063283d641dd201ab05d7863a40f9e04f685d7c3c54170a0c26827bc0ae4011604f70ca2802ac12ce0bae827bc080409ee0a4d0dc28126411b60d9505d78308c04fe1f84827bc1fac070a04f70531879620fd7049903f5413de10be0c2305d78365411b61f7883e7c6c7415520ca90d6a8309c0932194503f5c1b3c1b2a04a680d5c3b84052a00f1038c806aa184f0c690613406ae035607eb03e7813dc18d204650613413de31d202b9027b83204110200ca827bc1194178a0a6385d2829a414c507eb859082e940f2a1fa103f581ac435621cad0d2a823ac09ee08c5004e83484100201cb06e08217a09ef0a010590813dc07ce072f819c80764355a0aad076c805440e5e02a681f3c0f9c08460a8481f3c0f9c356a0fc106e086c84013205e9058581dea07cf03e7056786c8209ef06d903908108e1b820acf85d082b3a164719690f3082c8a0fd7008b0c7481fac36420521061141f3e117607cf030242c8e3c6a0cf70fd28695408ca0b22844bc0b1c11010b23853480ae4178a05450c7482e94100e0b23067287be4112e042305e8813da0847070103408108c0c2e04c787e881f44380a02a502634108e113e04228591c2c8c1a7e024f044b822540356048b03f1c0a943809024f85a18093a1a7f0ba50c5c8668418460895069f81b9439ca0baf040bc19bc1076063e869fc3b840e020681007887a840356023b847881f4437a2023b0ee880b0405b60d3f0f3a874040e520d508591c2e941a7609f905e887b941b2a04f70f5082c8c04c908078632871940be20d3b04038225404250807845d8093a19ef0cf70403834ec1b2a0817044a812243d42066f02ec86c0410921b810e80879041b020381045c8224417020279016b832ec0fc60cab06c2817e41d0a025e8655c0804014219f100308280405720cab04a28071414020201077082e941956024b8f2283f1419da1f850125806940cbe0b9f04688168435f21ce9047383b84174a07410e7a8090c101a041105378008c068107e382968105433f2025e865dc3b643b0a1c450cf882eea04bf0cab0e388097a19570a010590802841956069b8c5a82494024a09ad03ac821143eb20ff900d280784089a0d8d0c9082a440d421c01055a876340d350cab877082e9403b60cab010bc661412961ee500d28197c173e08d102d086be439d2021701188239e342208e7065d82c140fc50217877082e940e820e550c68839c4042e0227058c872240d4a0411058480d0203b70a010f62827e403b609628655c25cc31d20cab03dbc1edc1da10817815c8205c03420aea840bc1514109e0ad70c748205c1d32021303024205e164604d88403c3194100e0aeb044a82f14102e0ee9030b4205e0a8a02b90c748205c024e089f852083b840e0206810e0882e941fa207d10de8836740b3a199d04ce870143a8a0431015281224195e0a0b005f81d4c113e052b076680e04062209810530873243a021e4100ce807441e5200b907a081ca400e20ff1019482ed4076a1d1102e880ec43d3a0b49066b8684408ee044103da86984382a1a290d4e8329c18610cd785208090438220c1105d281d040cea0cd707c080b3c396a004106a8836e404c60e9c866bc290404821c11060882e9401b2044103da869840d3a1a9d0f6886594153a013100ea40b3e14820f810167834c4396a0cd7020481db43829012781638326219770ba506ec819bc0bb21b010e8080e041975042384b982eba102f0ee103ca8205c14ca1fd5011881a941656008b047c8391408461c29065583d94024e04188211c108c174a0d95033786c0406021d01028086e4402021c71046b82a7c0c7e006b01a18140a153f0701054f81a0211af0ba5054a8275c11ad0817810080284195e0061040b82cac1dd20ba505d7836541bb2066f02ec86c0410921b810180874043c820d81028080e040d6a08b9037480a7412da08910e4e82e44020201130035832dc3852002d064e819cc0e9e0ba503a0823e41c8a0cab066387c041e021a51075883d941dc2068105d280e0c12d604eb8de28106409d603f2810bc3f543ada021681f9c2c241e2204090cd280fca0ce70ba5046981d0411f20e4506558331c3e020f01075883d9409f20673055fc3b84174a0419027582afa11a70ee1038081a04174a1a11059382c1411a608e7078881efc1c02049d05f6878b412a90abf85378008c157d0cb785d2818fc06860e45059382a4c11ae05030e44832dc39c90503866387c0434a20eb1028182c1e0aaa0b0707f242cae3b0a1c7105dd4205e1dc205350cca8205c3dda056502ff87614088a0c4505dd8264434a21c290c9087c041656001f8470829441b2a020b053f4205e1dd20ba507228205c0416001f0e1482aec1965001f85d282cac15770dd903378176436021d0101c081ad411720b27027c83d9415761bc48125c3b84046206a50e7a8090c1019074f8d0881d3c0496001e830bc3b841dea1bb103d882ebc135f0dd904d742bae0a8a0b43039081a2436420285057542d0e1b82) (ReplayFast.packedGroup 6 0x9d0690823a4100204ed057680b5c1f2a07b90760871043422081104788126c1d09048b82458684412520ec10f3080b5c12d20669023480e3433521f0d013481ee41f2a04aa8245c09041dc206810db48122c091e0b690ca480da4392202d7076083c4435c205b50eb4868d41ad201dd058886d24178a0a6902b48116c17ea0b3907ca8126e0ca2049a822dc29a40956049f87ca810620957049b01538124c0955049b80508335c0f3a00510c9081cc410621f5d00a4821740b0e1b5d0f6e4123e382203490247865a4093609690334866a43e1a0fa903dc8127c0856045a8247c09040d02048f0243809040d020c110534811bc080601a902488712418920edd0cd4809a402d20c3107d4807a408e608710728812d403aa1f19036e8113c0ca20e688201c028408d60493066b411be08de00a10258811dc0805048b810080284073a1add01c682b7405ba02d70245812d41d81047780508335e096200238f38810ae32420127802881e7209070a41012083b840e0206810d8e87aa41d5206a90d5482aa405521ca906b2832a4095218a90454802a409060a4103808260414c2044300bb8644439d20ce9046481d240a920ad507c0873741f5207b90d808212437021d010f208360411721b910fd8809e436921a290c6486ad41f2a01270d088226408561a090550864840e62083100114049e1dc20ec10f1483d24331203910618870a43e521a090575c1a440fd70a9103f54089e00a21d9c8215c2c843e52066102158260414c2044300bb873a419d20ad50274873741f5207b901134258e01420a6f81dd86822089f0b2102278114c08b61921053781984044f04a1015b8146405620de10f8087e441bda002380a48792214df1fe9002882a8407d2079d066e86f02089f1d9d024580144089d048b8590801440c32192106f0823840a6204a1033083e7204e70f9d013981862035f0ee102a680e541caa0b890078806ba07ef03f702458090e1c1208e7810082c843b3a08890000830043e8a0f010c90837843e021c1905508297405621a090053808241c920c190655c282432b9048b877082c84014202d502188122409161d9d0444812c40f3a0cab01048392404be19210e0c8197c03d20879040482874051203ea832fc197c173f0b210250830640a3204dd06f08637410b9065f85908282400ba03cb042e82374152200dc812fc2c8408ba08e1067b8657219570201077086824154219210600823843eba0001005383d740eba03f10404821743a8a03eb0dae8287209170b210f3886ea41d62192106f087c0415420a5d015886824041204a1050480f2c3b3902b38d4a816540ee903cb87248657207ef0a010520808041dc20b21005083e541cc21c0905ae80d7410121d9d0e988222409621e710758872c432421f01035087fa4010202b105588029c0942000101f8808643aba0e090ea280fa4080202d5025a864a41aba04890e4080fdc07960f808127c2c841a1205090250823840a32192106f08014415420a5d0127870240565024f8d04876741c920d3f83ce8157432b9061785008782406360401073c865c207ef0ee10d80821243a021e41045c8224407ed0acf802886dc432420a9103488298a0ef7095d072e40ace164200a1028480aca1617005d042e4108e0b2a022c81f3c02841802015d022e879c4096201cb810081e743b3a065d04448000404ba1e5d072e4032e164202090250828240cb90a6381248117411c21b9d01e34308e00a21b710c9082a440492045d047081a44373a03c7058dc7024074d05b785008028437c20d7102b88235412ea1d9d0d2e812c4173a1ba906f08297215af0ad7055041f3e04ba085c867bc2824094106f7810080f0c39621d9d0350865e4156200008403c280438020249022e81004373a097505ce40bce1f2a1c5c81e5c698418ba0a6101e54084e1ae21d710c9081a843ce20ef101e14213e38e2079c8299c14cc32e10ad78c90811720a6719310f784026e3d62085c847fc014436e219210548823843ce20691047f420fe321204008413c1994352108ff805380a7a0d9f0a09002e87e7204ef08e500004081e0a721940813fc013c328107a78c9081e8411a10b1f8ef0837840859000b80288186432420de10124814c414920f9c8333c01440cce1b7083f5c6dc40f390d3b8e0083a84324206a1055080a84016d0b6385b1805440f420a510c9087c0411c20f31005b42d8e14020b63005b8238405421921035081e841d420d3a85b1c280415420f310c9087c0438020a51069dc100418a205a08333c6484152208e10348802da058f050101804042e1482070100d78380415820581008583302035f0a41038081a3c11e20981004b838041b121e7907c086c0437021d0106c086e44172201ae8347c23c4008d0adb864a8792202f70b2104f0823843ca2017a8027c7c040791085f86f086d52028f0a01020087464028d008b8024838020b0f0fa907ca87922164704a1044bc07c439c10baf850082c840742194105d78628408021b61025042d0e373a0b9c85d7c2c8438020ea10c9081a8412420aa101508650439421bc10c5086e84094100b387c0802ca184f0201005080e743b39014b852080904010a06f507608375203571b1903d2863e4374a054500d58052c3f420c2705d782d0c371a1e8d044b81c820297014b0d5a83f04328a1f7907d281c641e320b2302b44052e02960b430c748161c01160201042f829340bf21c7100274217e10be0adb069081a3a15b70adb0f76815943b0a1b210163832040cce08db8f7c86484132205fe856dc2b6c11f1058782c38236c1b2a0d3b0690820040d1f0adb07424161e170a038502c3434ee1a760c65042f81a3c01160b628347c2e94341a1b8502fc82a1411b6068f0253c68943f090b6385b181594094e038485b1c161c16c6057503f54161e15b61888842fc0d94371a0adb0dcc406ae148202410672806ac16ea1f9907cc808740f1a0d1d01b281474371a0a0506138217c1312049902c34217e1dc20ba500788217c0252))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa70d324072e14020b2103e086824154205e10798864841bc21f010e008300402ba0731022e87d743bc20c2500e5821741eba1d5d002e86cc408020b9f06ae876543429058f812080afc01b606f7005382a9439321bb9016b83b0411ce1ae103f481e020b07058300cc434fe1a7e058e8121c02841802015d022e879c40962024300e54032e140202010590801440c321b710205864841bc20a910e008300408ba08e10fae830b412f206910d0480824019604a1012f878241c12031b002e83924080200010cb8821741e6a04228113c7024044e00510c9082c6a07af0bc9072e4089e014203a70c90835c4044e03770258838243de203d70c6c816da0ae703bb037b4163e0b1e1c090157c0284055e0572837bc23840a3202b10c90837843e020aa103ce8297431ba0f01075881bdc3411058f82b9823840a3202b10c90837843e02005105508297431ba0f010758868240f3a056f037bc0804014204b10ece8222407960001012e81bda09ff04a105048080401421d9d047381e74078e0e4903ae865740cbe0a5d027f434fe164200a1015680a9c18021f45078082ac432420de10f8081a84154218dd0158872c404160c5504b18198416ba04b10585812820abf1e3502af834fc0b1e02a7060087d1437d20ab10c9083784152206a10550829740c921cb10dce82c84079e0cab02494163e06761a11026c82f04125203810ec08036c3a020d810d80816040842058f0e1481e74093e0050819dc0cec0e320276819dc09040d021c49054c8312403320553014c80cec027e004902bf40cee1b92091104c080cec05010277813b87de419320552813bc7de404ee040302b187024092d040385908029c0806026502398128414120567012481174373a195c8239c280414820201012083b8416420a290104804fc34120049055081a441de20a610c9082a440d4208c10e008300436e21d710e80811cc0f3a1b0107048782406361c2900008100432e208e50c9480d2c0f020f810f7281a6439e2022e813bc080404820ee1059081c040806056f0c90830040492045d0dce8097c38ba0a29010483824027e1a090000801240d2208e5053082a440f0208c10c6086dc40dc21d01068081e741e8209e90ec4870a40fc201130ce480e42080700a10414870241cc202af0100809041dc20b210050812841452013f00248298411821d01025883d043ce21cb103f0864840d4206e1020182ac40f020e09013b434fe1642050906848128411c205190158864841bc21f010028829741e0203dd075880a9c373a0d3e80dfc06fc14c2011304608740413d10d3f805080eec1a7d0583812081a0415320c49014c8726401b6048302c14157e1642055f0227866a41f2a0adb02b18082c053200db020f806643422092905e087c640af5056385908158c11c1055f812081a043c3a06a9056a83e5415b6055f0e528170404160c290470814640562192106f087c0415420a5d01ee86824373a1f29017981f7435aa1a11030b82f0406220e1d02bb4157e01b606170d6a8107e0fba04030c90811cc14c5061785908684412520bc10614814241a12061702504113e089e04d9020f810641f2a056f024fc648411c20572856dc2c84055a02a7060087d1415b61be8820fc2c8401b6041f024f8157c093202ad01538265418021f450df483e5415b7192106f082a4415421f9101d48124c02920ada82afc157c194e06cd02b54329e1f2a07dd0ddc8029c38c2061784708159e32421f6105508159a0abf0b2102af8014436e21921054887004180202490470879c412f206910dce8185c1f2a1a0901048097a0c2f0b210050826540636197101a582c6411e2061702748128404120a6e830bc2c840c2e0a2902508398404bd055f82af81f740831022f8f60808ba0c2f0a41077081c041c02046302c082b843a020d810460822e43fa21d490dc8809e4172209810530868a402260d4903da8764432b20c2102e486f741292036906184157e1642099507ca8157c0ac7192102b14157e0492045d0fae86e740f3a03a70cae807a40def0bdd042e4127e093e0aa10c90830040492045d015386e7408e606f6824fc2c84093e099507ca8682414c602090c908157a093f0499020186484093e0a6280dfc2904072201b70ec48340431820981053086444037d0403800c835c400a204028227c2c840b82050906848128411c20519015880a8432420de10f8081a841ae20051052e83c0407ba0ea1015386e74089e00db020f8185c07be06f78e2e83e5413290617830b81bdc1329044f8e2a81bde1f2a0d3e82abc12641c12055701e1879c41d6219210f8080144010206f701a7865c20f9f0f950e5082a8432420249022e86e7405e5040385008100c040103c7859080284341208e7010483924094203c7002e8297411ba0de1054886ea401ba07cf0258411ce1402020102f081a441de20de1054881a843d221b710eb88100e0ae21ef10c8483de408df19790ece4201e1542192104034121e07861e710e58864840d4200510558805da08871ac102214116e01420249022e879c4373a048f82588702438b904b7865c80144096d04ab82f081a441bc20a910cdc86dc4096f1cb90ece4122e3bba0e5c824dc79043a220588825dc1de41cba0ddd0d6c86c9206e700a704f883f24078504f383bc8397209af04d7027980dcc111204bb02658126c154219210600805da097700a1065880ddc096206b100114126e164204cb022f8130c094202b10f80812fe1e020177815381e7208bf0c6903ce4132e14020b210028818643462192106f087c04049208e10f48814c407920a490250819840a12191901f480e8432120fe8826bc135c0f3a04ca821bc17741cb904838774829040e020483021b8117c1f021c290d808212437021d010f20836040c6a09410460822e40dd21ae90cee8752437220ae90fd882774170202e905c88260414c2044300bb8352412221ce90464833a409d2054903a4863a4097e024107708126c0976048b025b4126e32d205450e08830440916) (ReplayFast.packedGroup 6 0x6a10550872c412c503f781fc82172016f1cbd05384199e0cce0619005b83784043205310d0c412ee164a04ba8247c028408ba1e710247433de00a205c306ee417ae040200a102f580e740a8a0cf68473c682415ae195c809fc2fc40f390cf7853482f1414de02b907228177a14df0a6f0050402ce014202af0028864840777045d0f3880eec32b904ff85d083314055e0cbd00288170e32420e4c80c1c39c41cca1e3c8537c29bc00a102af85d081e7216c71a5902fa4072e3c7a1a9082c3c280415420ef10c9081a8438021d710200878240ae1060383338177a0bd718e902f5415ce1dc20f59054482d14034a058482f5c17ac0ae502438f988090a0bd703cb06f0814c4375201f702a282c84014205eb010c86864097a1d9d0db882a440d221a090e048180a0bd71d9d005bc2c8400a21b710c9082a4411c20691005b429be32421b710f3882a440d220a6e81e5c18643b39048b859087fa40a62192106f0823840bc200b7825083984341105738de081a4415221b710ece434ee117a0804837bc26b4012501f7850082c84064218bd0d0c40efe14021a1905b083e72049f0a01010087914081a0f9c82efc1e74385205df0c748093a0bbf05df01df8178c03ee18e9037b407de01421fa50e6286a5403ee0d3b02b9802dc38ca19a105508178432420de100ae811743ce21f5d079e8055409620a01010082c843812085d0ece822243a7a00010245810040e7a0bdd025080f2c367a03b90c9e407de14020b21019c80764000a1ed903a2872a4368a072d0ffc80b143a4a0bf105a28213c330a05cb01008028400021d9d05d080a1403ee064502f5836840b0e04b10f388648437c20d7105508134437820e09031c87bc20b0f1c090e5082a841e6219210f80805743eba0a2d042e81344067a0e09072e417ae1dc200a102c2817ac054a0c890c90820c43ce21f5d02c3812c4065a1c090e9886c2410ba0a61006a806ca03ef00a10c5c8236412ba058501a280a94191201f702588702436ba01ca80fbc79c43752192106f082a840c7a0a59002b83974117a0b2d0704803541a92098500d98091a0bd71f350cf080d5403f200bd0402817aa077f00a103d08294432421f010f3883cc4077d06f7810082c841a760573005b82a8432420c0100ae80e9408ba1f5d037b812841cc201f702e58000203ef0b2100fb809740916085d047682d8a0def02010590820640b96000100fb8702404ba048b042e82d8c36ba033d02bc83d741cb905cb8444876720ae701f705008080416421c0902ef872843b3a0aa102f083cc40d2208890c90837843e020a9106008057408ba1f5d02e687cf41e7a015505168355405220001012e821740916040102b9819841c9204a10746865720ae7057304278172a0ae70b210f8a81284367a057282e5c2804164205cb07b086d740e7a04a1049e820140dee1a9082e5c172c3522073d059081284367a193d037b86cd4055d05cb859081cf409421b3d0c9e874f4167a02af85d080cf417ba0e5d0cae8382434ba0709000441bde3a7a1e3d009e864f20ae70d3d029e86a44327a093d009e878f209170a010eae8122c0cb901f780508177c096200b700fb879c203971ca1042e82a8432421f5c8127c0284152a024f00e58082c05621f010758815ca039701cb07ca870241cc20b5d011381e74385206f703d280aba0def00a1025883ac43e0202b1005383b42055f0ee105908028418ca05bb0514808643b2a03a70c90833e437c200e10ece80ddc096207e90dd483ac434920de10f8082a441c7a063d0d1e86fe401020f2501d482c94366202af0ea286e9414820241077081bdc3f320f99008682814131204270c6a810c40b960799042786e620def06f705d287de41dc2043100c14090e016203e080c1c280414820ee10c7c8060c04861f190cf4830a40b861c71027f81a24080200f10023864a40165024380c18213c14020a410770813fc080207090c948090c19ee0ad50314815340666013f00788012414c208c10c60874041a021b01026083e041a820b41021483b04096a0008867bc33dc11ce03f701ca4239e1482024102e183e0411ce00db015f8169a11cf0ee107448395434c208e680c1c28040e02068103e8810cc38e204ff01218100219ef0a010520813fc080219290121833dc072a19a9009f82d0403060442867bc29041dc205c307c082d04147a0b190473c298401e2068e827fc28041e121d5d011e817743e121c3d061e83974087a083c8121c3574342906f7837b8090c0c0a1ea1042787a620def1e590121c213c082d01cb85908072c048619210e0c82a8434120209037b813fa03971d9d059080284039606f700538239c09621e710dd4864841bc20aa1052e8682404120cf701e54239e14020a41077082c840f3a08e70e1481fa404ba03c707e683d743aba065f0c90870043eba0401042e864a401aa005d0250828a41a7e020d0d8283354161a1c81012a82e24173e1f6502a680e5433320e89020d87514091201b700d9802ca1a7f0d3f020d8163c38e2041682c7c29040482070102c78022c16b203590182874141a0a1f89028283e2432b21fd10210874041b0209c10ec08169e0b4e078082c7c29041dc2070103ea83c34172a1b0d001e87f743d2a04490ea2806ca0117024107708022c0b1e0fdd010e80434140a0e950c6a8751403660a610d8486d741c19008b8520809041dc21f050d7a86814134a0af50ea28022c029603328045c3b840e020f49071480e4437221d0107a0816040116034082c7c3b840b1e1d4502198120c037e188d01fbc160c33510483877081b5415aa1ad5006d804fc09060fb505308630438e21b5d0680818a439ba04c1007880b04198101bf838081a04037e1a8100b282a0407ee09e480dfc2904048202bf00db8036c0f020f8102d382654027e1a6100df4163e1dc20bd101f88163c05121b5d0d684197e16421c190550868240412065e81e3c0f1c1542192101f34072e014207c10d0482a840f3a19210f388239c0962025d00e542e7e0dee)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x18a5065e837743bba0724824bc280404020b21024b82a54034a1c610130809140ace05b7035886ac40ca204990e56808bc00020c010fa283c0432420de10f808006401c2027d0dfc80ac4028604a10e90811f43d0a1c7d0239837d40779022f85008080401421ec5076281ce40c9a00a7028c8378437f2088b06ee416de140205b70117815cc3d8a0ec50061415ce163e079d0028818643462192106f087c04358a0c01072687d7402aa0e3102b9802841116047282b9c28041dc20b2100508030c1e8a0339000282c741a3a07450796872a4368a072d0162816140ae60563025880cb407f21d31043780ecc04ba085d05ae80f84352a00b1045540ece04020ee1000081fe4114603e104c2831f40f8200f1022d87cb4017e1b2c858fc77841bc2061903ce408be330a0e850061416de0be204af015c810ac14020b210600805743f7a0e4d04708029c067200050ffc80b140b6e079d0100802840c321a3106f087c043bc20a2d0e5e812c407f208a3000081de404ba0e5d0fce838240e4905b7810081c7c0ef2000103fc81e740c321a3106f087c043bc218f101b086de414e104af85008080416421ec5076283ce40e7204a1025786f220acf0a01010082c841b2a056702db808bc163e1ec5076283ce40e720b39025082de4095d0b1f850082c84163e08c500c287a141d0a052102f8812240e3e068503bc80ecc0006192106b8832e400a219710c5881f34397103b380b8865c4018a09790f8082a4431e21b7101d9408be0ca20499020781a22163f0a01010082c8401860339000280a14330a048902f8826140e3e07790093864841802000103fc805c432e20b1f01b04030e11fe079c82dbc080416421e9907c2816140902065102f88128411fe071f047080ac40ef219210f8081f241e0205b682b3c2c8419ca0567030283e140b0a048100618182a0acf0b2106448105c0a4202850e428030e0932030302504125e01420e45024b82bac37820ca1025880fe40f3a06190d18837843e02015507188030a0b8703f902b0837740b8601e08239c280416421d21023e832f2092f00a10d2a80a9c1802192100f0815841115056380508014432421e710fae812c407f21eb100f48217201b70b21025087584314a1a088199c0ccc1cd206290f4c8622406320e5501728105c01b600be8199c23c40c160e990cea86ee40d9a1a650552872640d2a0333005f41b3e0d9e0b20841fc20fc040104038730821f432b9083f8ce2801f4107e0570842dc2bac01421bc10e508198407ce085a82bfc2bac3942049f83ce8014432421fbd01e6839343ce203c3024f42ebe140205dd072e83ef43f39020783ce8014434621b710c9087c04152208e101e481a443942020705d74127e01420b25024f812c204ef18a106b0832f2093f00a10f52832c4197a0ddd013881c92195719210600800020b6f03b300004108e3e02014a83f7c2c8401421bc10e508130c0fde03e7859081284037f042b04704120e0b7a010b0ece411ae3782046b043c8199e04020691025582a4405221b71033386a42029702010d2881ef434621a9101df876720ecf00a1025880804014206650d48812dc0ccf01b90ece41cce04020b21005086f0439420b710399823440cca0a510ece87c040ccd06b3805081acc0ece1d6102ff832c407461f6085cfc2e840e41008b8c588141c0c321bc106f0820e43ac1010b8100802840ade09a903328042a058f02c707c041c7e18e2067f833f81e720b1f0a01059082a841e6206910c9087c0415221bbd01d280f341c9a08e10c788294436e208d102d08309c0672058f02a280e9a0b1f00a1031282ef404ba01e9043c81e740b1e071f05908022c09421a790338871c4173d008b850082c841032008a82c7c280419ca058f0045c15e4131a08b1001c834fa0b1f0b210d3c819c41402020105cf81ce40c9a0c3c85cfc0ef41a7f0b25061e4197e14020201059080ce4062604a10ece823840a3202b101508222432420de10f8081a840f421dbd04c8818f41e020ea102d086a44000201830200835e400720e5c81e3c0804164206610de082a840bc20f310348864841bc21f010548809243e7a0531052880a44149208d10d48876e43cca03e903e2878f20ccf1a510085c6a44077f01b90e5c407de19a20dbd03ba433de19ee079c837bc28041ae20aa10cb88190c0ae2063902de824c40dee1a088221c3944054a0082837bc26a408020ba906f082892107f0a01002886dc432420a9100ae825e41cba1ef105e4820fa03970b510528837843e021f3d0d288072a0d670191014881aca049f0a790cb84239e0bd61e29035886ac40ca204990e568239c37820aa10c9083004049e01c5037b4093e1402024f04a280514029a04428127c093c155a0ed9036c80a9a049f0a01012781bb41a4201850f428000a049f024f05228110a11cf0a690245c28041642048b0cde80ce4000a1aad055681b64064a1ff90e9280a9c18021921000c8038435421fe9002882a8407c21a0907f48702406ee1fc5047380b7209170a010245802740dda080104de806143d0a00030c9087fa4154201f70d048702406ed048b824580534038a04428245c1514049f044306ba806f412c504438221868340aea05650f468258a08870a6902214169e0ec204008221c08041dc20b2100508110c38521ebd02d386c7435ba0ebd05c681af4371a0f1d01c683eb41b0a0b85012786f0434120a9507ca83984357a06a50245814b41eb203bf010581a2c094208810390828a40342068f053080124021503bf85908238432421aa10ff480efc343202190473c337417d1048b805382f3438c208e1024586484077e1a190d5082fa2049f0b2105508178432420de103988117411c21e910ef0814c4077e0f9d0d0c8000c1fd2024f0d9880f843b7204a1073082af411cd024f87ca80af438b905a782d38280404020fc502068093a08870443010082c840142039d0d6e8199c05b9044385e28169a049f024f0ff486484091d05a787228258e04020001060082ac43242) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e3502ef80f1a13770b2104dd812ac04ba1ca10de08163c0d660b71046841c0e19621f15042e40f1e164209bb012e80f1c0e061ca106588197a0e070b21055083cc40e0619210f80832c43eba0a51042e823b40b4107a78e04872820cbf04a1032f81e9c11c1058f8211829420f270c010558864840d420aa10e58872840f261bc0852fc297c040200a10189876740372088902c7826ec39420665065886a44029e019103bb81cca0b1f088902c741e4e164200a103d081e4c11a20b7100e5819940cbe06b280e5c12c40141064f81008193c01410827850082c841e8a033900ec87b64163a0d1d03a283cb40db21ca90da281cb43ff21d2506d081e8416a20a510c90837843e021e710d3e86d543372083900aa8694434620f310e5086f0417e20b450413871c4330908278770833941eb20827005e8072c334218b901a281914125e05ca80e5c02843b3a1cb902588116400ae06650cbe8072a104f082702e5c2e840509082784138668431720345049781912104f082702e587582104f00a103fc8209c096109cf850082c84139e033900ec825ec1b410baf8613814b438ca031284e7c119414d209ce84abc3614184e1ef901894273e16420aeb0e5081e7400a203130c90862e4079a0e4d0470879c4139e0b25013b81282139f0b21005082064139e04b08237c79c40785097b82db82942139f00a105758273c14020b210575872843782079d0f5882dc400a21a310c9087c04074a03cd052882c941b420cf7001c815e20ff70d71065c82a8432e21bc103ff8767209370a31020041fde040207f7010081e740e3e1b710ce282a4412f2091a8127c25d40e49078783bc833da0b4f0a01063880e843bba05a6858fc177c1e3109a782ef87cb20b1f058f03334335e0f3a09d284bfc028412fe1fa50d4a817c43df20d45066b81894134e09c50e1282c7c0a120906858fc280416420b1f03ce8081c36e20339000287494152208a303c3825e4049d09a784d38126c0ff602a505a2825ea0ff7028504bd4126e0b0a097a84d3c28041dc20b210e3882c7c15d6079d00288186434621b7104d3864841bc21f01054880ce4000a02c50e92834940b0a03450d62830b4184a0979045183064165a1ca103c386f04160a1e8906a48115c11121f29024d8246a0da708c10c60874041a0209e90ec48044c3991058781098161c3ee2197084bdc71c40f3a09a6866bc028438e20545066b4126e1b2a097d04c0808b4022204b5024d425fe14020b2104bf80ce403b20005019280b143a4a0d2504bd8080438e20b1f05758228c0da602010e1281e7400a206190d1886dc402fa192106f087c04152206a10d6287d74185a083900aa830941c6209790f3e80e9c0ff6059503e287bc408ae1ca1042e80fe4183107fb805086a440cca0bbd0e508682418321d6107fc829e41112022d0eec8058212ff084f04bf4086e33e2079c8327c06e4104e03a684bbc254c38e20977064c82f140912064f0fbc8086c0f3a07fa8171c28040402020b047080a84324206a106b881f2400a20ea10171865141236197107e2811bc121d02e384b387be438e20a7105e28280405c6090f850080804121e00510d1886dc432421f01054887004180208e10c78825e40002020b04ab86514123619710ce2824c408020179064c8322411f21c7105bc4255e0c16094b04ab81de438e2021b063883514175d090f81008243c12a6095b02f9835140e8e0957010d82ebe078a048906e240c5e04121a0882f9c17cc0c9e03170337879643d3207478ca28213a0be71b8100db8360401aa0b910089817cc12a61c7103a381de40f3a0c710d5a81f243242015d0fde83934175e1dc50244817120e8f194503ce4243e04020b310105823840a3202b10150864841bc21f010350835c40f421dbd04c8832e4092a063d052c82ea431ba0f01075883a840002090f03a38767414fa19450e388250a0e8f1b8100db8086c1b0200d505c88044c0be607470ece807b403ee0595005082174096101f7805086a4404ba04b08487c243c1f821cb88487c28040142090f0dc0806dc04360d81006a82e44022605f303a3813e435b21a9100fb81004096201830292821741c6a1c0903bd80c0c04d6010a83bdc39f40ef5090f818b819bc121e084f0c444243e04d604b6847bc23dc121e093281d7c08040cfa03ae8487c243c11de1945026c828040402050904e281f2c1402020102a28003c127604730483c280404020b2100508241c0d8a05b903ce820aa120f0907076c81a2c11c21921002880aba120f0a01010081e7400a206190d1886dc432420de10f8082a4418021a7d0c78825e4000205710483865c208e70a01059080c843a420d190117c0f240b6f1f010d1881e72001f06d902b34241e338a071f05bc8351402f207348477c1514178a0ee1047783d140e8a1b4502c280a14130a0dc10122819ec168a1b810ea2806dc04360d8101a282e441a8a011302cb8241a11df08ef026c4248e39720a7c85d7c6b64175e1f9d036781c9211df0dc10122814241a1209c502b3823bc06ea046906ba83e14095e078504fc87e941a8a067b010d86dd211df0ee104778248c057208fb825f81a2a11df0c81025f823ba121f0c9902a28243c140202010ca2823ec001e1d8506c2866141d0a0b3901ef81a22001f0ee105448391431d2000e82f7c080436f207c5042c4003e0ace000f02f74159e1002072106138099c0d15000f800781362028704bf00534003e057203df85008080407be068b047080ac4054219210f8081a841ae20cb9002883c041d421971000781b1412621d9d02008190c397105978e3880f640e3d04438770810c40886059703d4402fe1dc20e990ddc80fc40d2a19d50218803ac017d04bf847080ac432421f010028812fa06df02a701b78050a16170b210c5282c2a028706b10d5881264395a02a7060087d141e02192106f087c04003200e1065c80144154200a50dfc83c9405620143015c80a7c0d1600a1016e812c439720a010590802840f8209630d0482c943d4a) (ReplayFast.packedGroup 6 0xd95051f822ea13ff09ff053383654147e094e8533c1e9431f21b19077487de411f20ee1007883e94374a0ee10533815a4143e0c2b87ac8017e1da20763042d4299e1dc21fd5011881a941f4a0a01064c83d9408320a3f053380e5c00ae07c105508178432420de10124814c414920b3b020083f5400be057f85f88216a13671c7105c14273e3c6a060284bfc25fc0401021381008084c195607fa85c1c2e0c17af0bd703ce42e0e0a0e032f042741b4e0da603a30f4c82e0c139d05078283863a411f209b302bf4148e15420eb103b38728213670207018fc0c7c034506d38369826ca0faf01a30ca041b4e040206d304bfc1b1412fd05078672863a4074506eb8100800040b7a031281d1c3b840aae03a306ca81bac3f4a0f59047f83b420dd718f907b281e94374a0fa50375820ec1da201f7028341bae182e05078774832641dc21e89028381bac174a07d7076887de415ee06c30291830ac0ad106eb841d83b440faf0aeb03eb86f020a0f0a0101008141c0da606c50cbc81bac0fd61ef10c9882bac39420457023b4155e1f4a18f902ab42e0e1706020082abc6c640e32055685c1c141c0da606c50cbc81bac0fd60b830f784155e374a07a502ab80a4c027e0d95051f817cc1175013f852083b840e02013f0544816bc1dd20f650de282e941e321f7906a4803c4008e024700c087a040086002b0768823fc09ca003f05758121a027f0ee9009f8326218570bbf0157404fe03ee0c1705d2804fc18550c17818f8294a05270ee101498305c12160bff060f4242e1b2a0a3f048581d1c3cb10bff85ff81e5433420aef0774813641e320bcf0fbc404fe3eca005505e78666215df075f03ce4305e177e079c85abc3d941e321f7905bf83b420aaf0a0101008141c0da606c50604865e4037206eb03f5865c43de20d950c9882e0c0aae0b5705758305a05270961047f42d5e16ae02930272823fa05270aeb014942fbe068e0b3707b24155e1dc21fa507ac82a2411fe0e9885c1c0d3c1706055705f742d5e01420b57057582bba16af02010362865e40dd60b5703f5c1fac12f10b57850087bc432e2193105ab8115c074e19210028804fa0dd7042b0d624141e164200a10c588141c00a206190d1886dc402fa0bbf0de08728432420de10f8082a440d421c010d6283004074a075504f0879c43d221a7d0daa87cf414a20d550718825e43cfa036303758206c011604b100f887a9432c1081b850080804164200a10045812c410320b7100f887a940cca081b041f81b1417de07c50fb886a44080205ef04028260c3c2a08bd06bc828c40ae1083f8100800040626083f0498874b41a761a9103ba8255c3c790d3b8d4a834ec17d608588189c0c4c14010d3b8f0a834ea13070a0105e48260a0bdf05ef05f541bae14020201037581004017a1b79029941bae14020f0900bc81bac3de10a97877081b941caa02e50f7282a5c311103138f7880c4c0ae10a97811882a5c06070d95051f8252a0dd70a010200839f41e6a01790cb8410ee04820ee1034081b843f820135078881f8406d21ce9024881dd401aa1d9883e7c1f740f9d06ff837f8012c02c60cc106a08290404820939009c810ec0dd5077b87be86ae434690bcf85e082e94179e0ed1064c8060e17e201f78e32823fa061f0bc107b280c3c1dc1074786ca87a840e8e0a3f05cf8101411ed07478e02822ec11ee05f385d08081a11ef0a95047b40c5e17e208fe84adc02040562095a85cdc3b8417350a178e008238412b7020b04ad4036e164200a10e5c812ac096e077d0c9082a4411c21e710dbe8036c09620209050b4203e164200a1002886dc432420a910470879c4101e06910258832543d620317025040dee3852037a8069c068c01a5095b80ef828fa0da71cb903ce866e41bc206188509c286403d2037701d38271e324204b6850bc7ac43411034b815c824fe127e042b0600424fe3ef2079d049f41a0e0d06031f01a54241e07f20560818fc10ac3801040b82e587e941f921cc50f7c817c41a8a19d9020581e7216af0aeb0e504102e164200510d1886dc432421f010548820c411c21f5d01e4830940d221ca10d0482a540412040b004a82d5c1831040b850083b841642040b07a280764000a0b1d068e81d141e5a1ca90da281cb41a4a058505a281914068a1e49060c80cb416121b090e9880c7c120e0984818fc3b84063e067b0d8086e043a020d81046081ba417020b910e7c80b5c02260f1102be82df4142d031f877081a04063e09c704608660405ae1d0106c081ca413d21e1900898284c0da5040b8590812841616040a84bdc3f34388105cb815c863a40e6502ef856c82a3405dd092f83e0868220e67071f03bc809c40eef079d01774053e097e065e8341c3c540d05065f8fd08082c147d0b9f8fd082e7a0d670b090d8481292046708fb059080e84328218a1050082c840f3a04bf038f8014409421ddd0c9086d840465027f813f868c20b6f05b707184294e0bae079386e082e7e0b820a3e82c7c09041dc207e903c08163c14f90aab81be87c043af903138c8483de2175f0b2104008309c04ce04a084abc246432f906bf85008080437c20d7107d08678400a21d9d0604865e4004a19710f7881afc325a1931046a41fde177a0cbc866bc2c84014204a1015887c041d620cd7025841a0e0d0607f6824fc271411f505bf8c9087c04380205be8369c3b840d0206d301bc8124408ea0f1106be81b2206f703a3023282bac040e1ca10de080dec093e098e8413c17c40ac10277813b82c8207470ce502328081c10760aeb0de083b4406f7085b03ebc1e740fad08ff805081e7411fe037b04e9c274c07450a3f810080284139e1c29051f83b84104e0a5f0d8e82e34371a0f1d01c683eb4037a1e8d06138255c175e031307ac8668431721a8d055582e7a14bf0a5f038c81e4c3f4a1c650f7c8668431720a5282c7c63943f02057d006883f82078f1a65048dc6f141555021387048084c123509bb8255812dc0e1e03c283c9c0804062602fb03c9800041376))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1701b9827ba1a5f0ee10380834bc1d120d4905828268c002e0181012380dcc000d0d2f8697815541a92001700f5834ae06e607f48697c028433ea04b10009c79c432420b368699c290404820ee10590802841c521989077a834cc00260d2f069580dfc1b2a048902078325e0f0a05ca81bfc2c8401420b2f016b80d1c0f0a09950ccc8622406fe01f1059b864843ce200c7825887a9415d61ce0859bc014408bd037f850080904164200a10250813a43e2a0d6102888172c06fd0b97810080284363a039d0d6e82e34371a0f1d01c683eb4037a1e8d0d5e80bf411020b8506138122400a206190d18864841bc21f01022e814c402aa0e3102b0827c401aa0b97059b80b5c018d0b97877082c8413b202890d4682e5c0d1900c785908341c15ba00c700f887dd4343100c7877082c84094201610063814441d1a18f503468657416121b090e7e8325c0ca507038444808b206e70b21005081e7415d600510d18864843e0208e10f3887d741c6203730258870240e060b22860dc2fc4092d064382f882fc413a5025b834486b94167218890dcc82b941bf20a67012d4126e19e2049a859dc2cec0c85059386de824c41cb90ceb8675806940b261f85044083e14097d0ceb86758274c0be21c650fc283e143d320c1b056b80e8a0e4f0aa100fc8078437821ca1024b832841d62072700634274e0f3a00a104e98014219d70b2106138220400a206190d1886dc438ca192106f087c04152208e100aa838c40d2209f106754093e049e0a00808fc047c18010c1b87e08216a0bb7034f051f42f3e10ea0bcf07e08176c13660a67041d8096c09b10bcf860b82f3c09b20c1b04d98299c0fd7083b03f542f3e32d20bcf0102802641ca20c8b01008144c05ca0a7b064f42f3e3cc20ee905e7429fe04021a91003c8397400010bcf85e78333e199e0d95053f81e8414a219210f80879c434a2089b04df81a1c12861ea10d808063c050d0457877087f540a6a199507ac810dc1dca1ce50e44837e40dca0457017280a1c07021d010d808332c182f0dc105d08305a08af0fc1051f836540bb6068904c78115a0bb705db052940a1e3c6a02870344837040f260a53066140a1e112a0bc101438395403e60a67065f40a1e050e0b19013d80c64356a06670533825ec076d043784d9810dc356a0fc1027c86f14179f0a7b01008327e193e06c5056c871c4179d0cab865581e8204a70a010f98802c43522099100c88694432420de10f80870043bc21b5500aa8294411a20253020083cd43212002503188328408b1090383fc871c40b7d021f8e388053e0416014f010f431be045e099e8399c0c7c0e650787810082c84014218b50092833f43e420f210d42822d41b82078706378240c05be0776825dc34240a1203e6821bc370409fa0b9e82dfc0a4c0b7e092383de868c412450bcf850082f3c052619210fde80f341c9a0b25043b81c94086e0fbd012e812ea179f0bcf0c9080a4a0977015d01e68393431fa04ba85e7c2c84079a0e4d0592821dc1d1a0ddc821bc28040526192100ae87ef40e4a0fbd021b40a4e1972005104914232e1ca208ca81ddc0eec014106ff836e81bfa10ef07790e3e4287e3cfa06a100be81e7215370b210fba82282152f07b9031d4016e15d607ee812dc0904112a025b03f5874d400b60628812dc09041a6a005b073441fae0fd608f8822bc3b843f4a1fd5022b83194332a1d45029a872243d321ce5051f8096c1caa0a9704e780c641ca20a9b050f821da08af08ff0f7241fae04820ee1007881fac026208e5024d8115c174a03a3014982a241eb20ee905e740a4e05260aa6822bc78d41dc20293022b80fec00be0bc285e7c017c179e0182824dc0804065e02a301cb80004065607a5024d87de41dc204d906318273c0f82005705508178432420de10418809243ce20531052481f7c174a0ee90dd2815a4143e0e510235810c419321c650cd0862e4148e04f883efc2e94143e0a010770802841dd21ba502b48394408d6043103528326408320a3f050c82cec3522040103ef823f4146218d1015b82e1c0961046b8520811ac01ae02c7006c8025a08d70a01064c828fc16760401047a81e74012e006b03b14318e1dc20ba5063183c643f020bc1077486e9408d604190352831040e4600eb019382f4c1682071b0181411ae095602ba824dc3b843f4a0a8907ac83d5416aa049b0f1a80c0a0937049b062a83fd408d607e4824dc273c0f82005705508178432420de103aa809240a620a49024d815fc1d31049b8500828fc1676040103ef8126c146218d105b981b443c2a1ad900bd4199e37820ca1033340ede15421921022d4199e39421c09073081caa0aaf0bf102ab4016e31f207eb87d2830ae0e320c2a8163c290401d600d70e2080404088202c68615c136414820241077081c0418560b5901ac8341401fa0f8903f5803c405a21fd1020e8108414421d010f20836041a0209c10fbe8760409820781002d87e941eb21df9047fc2fc411fd005b812083b8419820d41002d86d443f820431011881a940ab20c350eac808341ab202350c5c80aec0f721e350333430ae18561f78847fc15fc11fd0c2b8770803c405260c2b0f1a82e94076e1fa5054483d6416aa031703b180e8a062f031705b983a6435a200b10f98820bc0846013281dbc0edc1dd21b19007b81d8c0aaf0557056bc0cbc0f3900f7850083b84150e00f70c9480104186a0c4107e6810c40d4a0bcf01cb810040ad20419011e80aec1f2a0ad7032e403de14820241007b81d6c1f0200fb054140ede1dd21b19052080edc1dc2076302ab82bac05760ed1020c807dc14b50c2b861583c6203070ee1054483d6418aa0183034a430ae08ae0ba5077486c641dc20c2b02bf827fc18a5029385e08394408af0f1904e7815a20fd70bc1072881754139e1c948077c2c8415d600ee8181c13e4378a0c990235c11ac08470b2104178328439a2072b0250821e4084602b084ffc273c13fd0a67853380c0a09370a0101cb8126c105d0a1f84ff8136214cf) (ReplayFast.packedGroup 6 0xe45010080284098607ef077e8309c175e00510db88648415220e4d0348809dc394107ef853481fba098704c3065082bac378104c385758130c08ca0a6902834225e112e0465053483b84164202bb042683ea4009a1fa1078a831a4169e081905148034c0cd21ecd023486e54172a0d050c46822343932019901ca80a6433521d4503998117c055e033e8069c326401a60ce503718354c1d9a0c1304c4837541f121ad50dc280b54180a0785022f80abc13150c1387708068401e20c13063582dd40f1a045f01578186a18270a41038082d64126a0a0d0eba808341ab2045f01578304a18d70a010100831ac0a86194d020682aa4029a1a0d0cfc8203439ea06c7005982fca0a870ee103808304408be05430157c2804055e0cc5013f8013c00a21b610c908051c0492045d0c9882d0a08bf191903308013c08be0051030c8132c32420de10444809240a620a490d0c4034e01a6011b052181ccc1bf218890dcc81e3a1487078d050681e3c3709011b85ba875d40f1e07848069c253406ea0733057241e3e1dc2078f0c8c8198401a60ee5031487b940dca0b19072a86b943a8a0b7b03618013c0632011b06ca808bc0741004f8157833143462004f06f44034e1402020107708034c14860afb010081ccc349a04cb022f41e3e1dc2078f0ea2867e413f207330f7241e3e0f1e0a430069802ec0e6600ae8069c2804040202af066280144346219210f808700408ba08e10c7880f241aae00d307e28103417390a438d06815d40e65078f812083b841dca06290f7281b9416320e550d7280b9416f606c303c7836541486027f81578331404fd0b4f85a7808cc095e0bc5018f402ce198a00b28257c28040402073903268355c167204af03e48150432420e4d0e3e408ce0dc6023304a680dd4063d023381198056c06b60ad700d080ffc141a1d75018f42b5e3f0a0f85018f40d6e329a1b4d018f4056e370a0785018f40ffe14820ee1007880ffc063e015a8119c19a408d2031f8590802840f3a04bf0028812843242054101e6839343ce20b25025881cf419790b4f8520809041dc21d4d0c8682dd43f320f9903c680434140a0e9504c48335431aa1e0d0ea282d3c3732031f011940aee05760bc5072280d6c0fdf0aeb03f782b5c0a0d02bb805080aec154205e10348864841bc20a9106008393411c21e710fae814c433721b71025880a6c0f3a1ab106ad40a6e14020201014d8348c02ee0a01010082c843c8a040d01f48646409420cb1002d40a6e0536005b802d80ab410b902bb85008080437821ca105e280aec3562076706398130c0e72064d0525814641bc21bf906ee41d9e1c8a02a70600864841972005106ad40aee0fde02bb047080ac432421f0104c8801441d620766815dc2804040200a1015d812c4053e066500a587c040dfa05070691c1ce40c9a0ddc815dc08043ce21a490c9082a4401c21aa10490832e400a203a90c58872e4349a01b902838328405760d230d988342c040d0897810083194172e089705268093435fa080302b080784051a0e310c90837843e0208e10f38866e434620f310de08728405360d5b8e5c80b72112f0b21044b8158413e20d5b06b18274c1ad50d63850080804164200a106b181ce40c9a0c4d051182a8432421e7102e18072a1ab70201059080284073a02dd00288186436e20d5a844bc0804014201e10146838c4089a192106f087c0415220c01047081c543ce20ac50d28868c41e621b150de087284112e04a301ce80b7209470a690500808041642029b015380d8c078607390326866341a46081902e1826a2112f05ff06138274a172f084d07d4801343f420f15063487e341f1a0fc905cb8225c0946088b001180d94371a001303eb4222e16ca0b8d04454008e0fae0023075e81af41e3a0fad017e82204184e0721006f801440342192106c2870040345002385348008a034706190d18837843e020ac50c7880f241c6201a304f84008e00460b6e8009c004c16dd04a385c280e141115089784b480e3411150b6f85b7816dc13e100df853482f1401be07c90c788763432421f010350879c434620d8d06138158413e20b6f83ce801440c321b710c9083784152208e100aa81a4416de0b210050812c402c21ea5044b4037e14020201077082c8401be0f39039c86fd40b1a02a90cc682634390a0bf506ab86f24151200f10251816dc13e20d1702158278411c20b6f0dba8352402be1ce90d8482d8a01bf04130f468222a08270b2100508104c0e4200df00b382cdc324208e10f38816dc13e20d430250807c4018d01678011816dc13e204bf05b74037e01be05608209c104c02ce088b859b864843ce2088b03ebc16dc0ac1088b84458028202cf0ee10d8e806f4357a0c270028818643462192106f087c0438020ac501e4838c40ac209f100d18361401e20df5034686c2402be0d4904888059c351a04e90fca82eba03470a0100d181f5c14e205a701d082bf415350413850083b84151209d901448049c32421c010f388104c03460a7106388359c0467022f01198102a08270d850209835bc01bf0e310f80868c408bd0b97844a806fc172d05f7850082a3418e20a310d2c42e5e172e05b702fb4353e0b8604b082fbc09041dc20b2103408158413e200d50646817dc14820ee103808353c14820241077082c8401be0c99038c83b840e020681069986f44340a056505c482664180a0489023b80f4413b20d49058286804320205d10e808790413820311016b807ac06e609d4823bc2c843f2a04a10f8a811da1a670b21069980c143aca020d06ac83e24087e05470770827641a920b05039d8145c03d603730e4a434ce1a660823055b82e941a5e0d9502448103c370a0385064b434be16420b2f0697829a41a960b21068d82c841a6e00e706a382c8413de1f950250814441a5509ef81b9830321a5f18f50fbc829a41dc20b2106a181284145201f10697827bc16121b09056581a9c0f2200330e8080e0403d603730ffa41a9e030208c10e8082bac0d4d09ef812083a241a92)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcc1021480f4c118201110cc086304008e028f00d9874043c820d81068087de409f21b0102c0874a413d2062d0f0c8762411b20113011b83234186e0569058f8273c044e00ca82f5c3b840e0205eb02b482e2c3ef20ac300588180c164207cd00058171c13260b0b0229818640b760de1010c814c407d105c78590810640b8e030b06a08330408520f750555816ec00ba0a0904d582a84324203cd0726834fa0017000b0ece4264e164200a10585816ec04320993009542c2e014209ab0550864843ce21f5d0258807a416150aab8590807f43b2a00250555818c213270a01005086f841ae21fe905508264c34121eb10ece812c408a60a1301bb86ea4167606f702de8378411aa063d01eb4180e0c06030685ebc2f5c1c8a087b005081e7400a21b7100be86484152206a10600805743f7a03cd0726823843ce206910f3e82c94014e04b105178203c11f20a010050832241da208bf0425810640b8e030b066083dd40d9e1c7d06ee83ef4177a0a7e8407c203c3d62092e843dc28040f3a0051030c868c410f6192106f087c041e120c010fde80f341c9a08e10f3887d74185a05310c7882c94140202010590802840d9e04b103bc80004111205fd0d38808b4352a0595053882c2c0b4a04a1010487f1210f70a0100508014432421c0101e6839343ce204010592812c404e21c7d067b825d43d4a040a8367c2c840d9e1c7d0250821ec0e49034b872280d2c1366016f0cb482efc180e00ef0e1480a8c1b2a0213053340a8e054605af047c82fbc0ec60f19058982bcc19820d4103bd8054c1ec9077b852081c041eca1d9d0c7280f4c1182011100d9874043c8207ad05da80ec433fa077b04dd8656413fa1c21063c8372408c509bb8ed8868d411ca09ba82d7c16bc0f9e041a8151c2804040202a3012d8199c060e0aa102f083bc432420de1035081cc411c21de10eb880d7c12e20c510f7881f741c121b3104518000206bf035f018d8201a01df00ef0283405be02de032b02078096c06f603ee812dc09041dc2025b0615804c411ca049a80b7c141c02dd032b818380cac0546032f06ca80b4c0aae1c2903ce4155e0aae08f881a5c0d2c19ca0c8905ab8306c0fe609e3053783c640ad20ed104258207c117e00b10115813e41402020101d38065c096e19210e008300402ba0731000086cc435b20593031d81004032209710c96837843bc2036081d3c1ee40c7609910c9087d74074e1b5d004d429be14de060f02e381f74184601710f7881f1c08b5060f830782c84109600b101e5816ec314a09770c90807e418460459035f40f2e164202090eca8308c0ff201710318803843bc2192106f0806440bc203cb0327868220c1f0b1f030787de2183700a7015887c041d620c1a85abc287c04820ee1038082d5c127e07f3042583c640ad20ed107b282ee4117e1e89015f80e1c15e60429066083dd40c260201025580004138e0c008255c0804164204ab0ece801440c321b710c908378415220c0101d2827843d220979018981bac1262075d020c818bc051e01b3027c8035412a60c950e96412ae164200a1038780974096e04ab0e5c8086c01b6192103de816ec0832015d01d281d5413c21f0101048765403fa062f072e875f43412028f04988251c3d4a04f90e9680aca127f093f0100829bc0f3a1c2905ab80a5418460c0f0cbc80f3c32420d7102b787bc41f2a0fcd020d82cbc1e320f65019d81062079f02490f3887d74074e045b0dce80f3c1f9a07dd01dd8106c165e0bdd042e821e4078e091b02af81a5216af05af05ab4303e181e0c2382558308a181f020105908302400f219790607864840eaa02490f3886e74079e025f0eca807f416360947042f81782181f0a01059086f841ae219e102b787bc432e218a50f0480f3c11aa0c5102dd83ac403fa0c0e849fc767414df0b210028829bc32420b5d0104825de04921b9d012f4086e164200a10c52815bc32421e710fae812c404ba0b0a84a9c23640ee9034b81a58365409120953010d825dc3852093e84bbc25dc1da1021b8cf88086a143f00a705f8812fa0697034b0e148287c1516014304c742a2e04360a8b05908247c109e00510c908092408ba1b9d0201816ec10f7020905374086e0be20cd78e308098419ad034b81a58029c11c2192100288086c11f1034b876880d2c10f50c2381008308c3b3a04b703878648438120c010531838240001034b81a5823e216370b21012481174373a040302dd8082416361a088611c080400a219210600800041c120c2281a5c71c4151707a303ce421ee10f60f190fbc80b5c17820a8a843dc3b8410f604310c44871c40695087b8fbc823e41e320bc1043d82bfc150e041902b4871041f2a084f07e682b3a06c702010f1481ac435620651024c80ab4395a1a55020780d8c1c8a0001060087d141e020ab10c90837843e0206a105508637405621cb1005382f1c11f1049380508124c12c50bc785e381fcc1dc21f79021882e6c1a0e048b02b44341e0142049385ae8124c161604b085e3c1fcc1e320ee10fbc810c4178d036387228080400020c730233830043e8a0ab10151820a432420de10350816bc15420a590e5880f0c06c60b2f068381f6c066600bf037f8110c15e61efd0ccc8265408aa0cc105dc818bc1eea08c10cc080564051e1d0106c0814040b8a0f2907a0827a43f721e1904ac8044c08760c21023881c421a0f188901728341c1ca9016b854a80a9401ae016b02c082b8402021d0106c08140412820b81018080d1c11fe0cef03938190c1671072785f881c9a0427021303fd864840b0e046e81dfc0efc040106038500878d40c060606847fc7b9413f2065104d940d1e068e0ed1047f870a4379a0e45038981c9e10b6049782838125c3ce219210393423fe0e2e0763027c8391409ca0df5047f81584023e02a685d7c2f34175d027785d08130a175f0245026142d9e3e0208e1071882d9a0fdf0201025d81ac435620bc50722800020987089707e486954178a04c28387c0284397204b10387832e20987) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1c4107e68110409ad0ba785d3826dc00ed0ba785d3826de178a09b68387c1a14130a096e84dbc63a40572096e8357c3a14330a096e8681c1c64133d09df85d7830a2133f099f02328277a04af065106638095c14f909df85348277c1da10c33851f830ca17071c710f724053e029e0b8284efc151405720a0105908277c17270bc5072282e4c1a0619f102f88075c19d606af07e0826dc0e1e0ce28681c2fc410b60d0303e982fdc19d60ca283e9c0a541f4a07d3044a8323c1dc209b701738075c19d601290d5a815a4174a06af026f801bc193209f7047c803b4374a0ee9078c8280404020241077081c3c0d8a08e5032b81be40ff20323012083b840d4a01eb0208814ac195e0a0f01c080c44376a07410e80879041a0209c10ff8802e41e8202d90394874a413d20e4106da807ec1936070f853e8248c3e02070f07188241a0fa70baf026c4340e1a060ceb00eb4340e02521ab506e08651419321fa100d2871940d5e04df068182e941f4a1ba50fbc83c641dc2070103e9813641d9a0ee9078c87de4374a08f9050083b840ad2028b005081dac004e02db0ec0813e41b020df50d1081584198201e107ba86484079a1e7105928353a0ed70a41010083b84336206a50118810641eca076b027c817ec04060c4b0160823941f0200010d8086e0414321d0106c086a44069a0b8100588163c3789099f83ca83e94133d06838ca281a0a172f0b9702834216e1f8201bf05cb8216a133f099f042683ea4009a0f15063487e341f9207ab01378295c095a0a0d0eba83cb43aca0fad0efc8265e17e20996852bc295c07260ee104f982d14082a1c4504fc814b433f203f105e886ee434ca06cd007f87b941a4e09d9014482b440b2e1ad0805bc02dc0f3a02ef038f4165e0b2e03d9042780144346219210f80870041802015d0c7881aca016f0a01010081e7400a206190d18864841bc21f010e008300402ba0c2d0c7881acc15b20bfd05e480004016e05fd038141ace140202010de483cd43bb204010000864c41cb90d2785978349c0f3a00510d18864843e021c0101e68393431e20b25035982b4c01ae1b09063880bbc35a106b38500818bc11821d010d80878440e5206b3016fc172c080202df04ba809c438f905cb85008290432520f810d3082d0404220f7502e583cd4379106b38770869b438fa0cbd07ba80f6401aa06b30d684035e14020a41006b82b4c0b0201010d30813d43a020501000b82d34060209fb07c080ff4325208610200869041792034a84f9c0ae413e606d9061380144324208e1005382e5a13e70bc50722829a413e50a5787708212c0bd60153052b82a2413b2028906378178c0a4e022f04af8048c0d120285020287d9401ca01bb00a18104a02470a01059080284175e01228637c10540a420bcd05734295e14ae0ae70637829140aca0b470473431be18de03f105e882d1c045d0c6f8637808fc0e5a03f785d78101218df1b4505d782792047f023f047342b9e0a420ae706374239e11ce05e3876c87114175e1b208473c08bc13e718e904cbc050c172d022f85a2809943dca049f026142d1e1dc2023f05a28105404ca1bb90d3281b34098600f105a3408fe14020b21011f80c843a4205210573808bc1bd1023f87708257c01e2023f0c7482eba047f02850cf487d94172e0b47854a82d1a12bf098505d786a2204df0b21005082494024a075905f8816de0b6e0ff884cfc267c112a054507688119404de095f011f82f1414020ee105348265c1d8a057504f9825ba047f1aad05568265a12bf0a0d0eba8265a04df014d06ba8265e14d209970f1481ac435620651024c80ab4395a1a550153830043e8a0f010558864841bc21f0103508006401c20aa1024a87e4431ba02b10e58809bc12be0a01077082c843c6a023f00508239c0bc60b5d01fb812c2132f0997050d42c3e161e0a1f024b4286e31d20a1b015c8287c17e20496850dc0ae417e20b0f842d80ae4037f01bf00534265e02521ab507e08651405720ba504cb867c40be218e9010082c3c0d5e04df06818286c0d8a069f04138147c124619210cfa82d9a1437020100008286c0a3e0879063b86a42143700a1050d8147e0402051f013087184014e072b0470814640562092d0c90837843e020a9103e48029437f20f010efe82c94104e000101008028414fa01b901d786a44049e07f68413c08040d8a0292828fc08040a3e1a91041381b1414fa0923014980efc3e0219210cdc80ac41c621e7106f081784052d0827841386484197203bf053e4209e04020c010000831de03720a7c828fc280404020b210050816540a3e0c77033282ef403d20a7d041380784051a0e3106c6864841bc21f01035081cc43f7a03cd07268778410720f3104918763436620b25065a80ebc18121bc905e4872f41a160cbd0eb082064049d051f810081b1404ba069f8387829f2133f05450425817ac02a60a6904cf82d14082a036284cfc2c8414ae099f054a82b9c048a02610e3080a1413ca04050fc481a7c094208e1028c80ac432420de10f808264431ba0eb1028f4267e09b20dc10c748280416420baf019087484030a1e8504cf8146c045d051f825f83b8402521ab507e0802ac03da05e9004c810c416d6051f050582bcc0cb6086b04e58071c33d21f65017c82a5c01c90af3877080284051202f90258867d410f2085c85ebc09941b820bd680a9c1b641002072105d7814b20bd70a010f62822fa10970a0104a280514150a0baf0cfc422fe14020ec50e4282ebc13f10a2786378148217af041503f780992069704290de442c3e37c20a2d06fe864843e020a910470879c41e620b0e85d7c3704175d02778cec8165a145f1c29051781fbe0986068b015887c041e0207ee81b1c0d8c09b20dc1013b40d8e09b20dc1034580ac43e020f0105d081fba12df089500b5825ba016f0a0102008700432421be103e4802da02d7016b01b180d2c3c6a0bd70e1482a4c1dc20ce5064481d8c18ca0a27045f83914109605eb03e0819841eca1e8900a982bcc1a82) (ReplayFast.packedGroup 6 0x4be85ebc22540b8204c2825fc1f1c057201d780eb823ee112a08fb02614075e03ae099f0632833aa133f099f01f3c0f9c09b20437877081cdc3f4a053507ac86654086d03e786ca83264147e0b3103a880f9a133f099f074c83654097e0a3e83e3c1e5418de07c704cf80ae414660b0f05eb805ac09120c890fd2827ac0d061ee4866bc17c419ae09b28519c22540fdd07c78770875140cf6089503e3419ee057203628637c3b84109a0fa9002683c541f920c6f0632875140cf60913051981b0c00750913844a80f8a0cf70d95033d8244c0d0a040b024480eb4144d067b833d822540d8708fb044b419ee082e0973077087d9433d21a89033d81b0c16f61b01042486e04160203010e80879041b020d01028082304117206e90df282e441202010100898012c16661d51013b81c7c0fcd0c6f84cf8365418de08770ddc806840912022e843bc21dc10b50c6f86378343a10b7085b05cb421de048a03ad02058105a03bf03e30142410de11f20201005082eec086e039d075e81af41002191d044087e8404ad0437815c832643f420545072282f14029e1ab5021b80b2e1662020b047081464125a02a10c9083784152206a103e48029437f21dfd075080b2c0e4a0b2500ef821dc18fd07378232832640d6f1fa102a28174e0ba606b70c7481cdc025e0a69072282f140572021f03f581cfc107605530619823e4119e0223054a8148a044702230291c28fc069e1c010040864843e02099102914088e14020a41010082cc404160223047081464056202a1078c864841bc21f010350835c413220cb905d483c041d42197102b8812d41eca05690241805ca18670c3304334154e0aa60c0702ed41fae11f208f103f58082c11c2192100288177c1e32030f0fbc4177e3c6a05df003341fae0fd61f788097c7be4317219a1009781eec03fe02f70ec28280c188902f7817b82a5400d605810570804043a020d810280825041702030102678302c0da61c29048d823e218170dc50c448302c0b8902f7817b81b4c0d2e04bf03f541b4e097e0c330369412fe097e020a817bc70a411f208cf0de24280e11e208ce835bc63a40d6e0a03032880bdc103a1eed0690817fc05060a16817bc3914178a02b9010fc087c13650a03853480ae417560a03017b821fc0e0e083b031380a9c13860397012d80bea0e0f00b10f9881c1c107608f907708152c1086039705398096e069e025a835bc69543df218b90cd0804bc03fe07bb035b8324c052a07eb04e14324e19260397051f80d3c311208f1012d4133e052a02d70267814ec0fd60e850d76823c4073505d3809486ad41f82194505e28174a099f088302fc80e6c07e905d382e9829a4099e06f9044781d5c00e61ef90722828041dc20b21038081a043ef202eb019c80764000a02c50f9686cb4065a041103528283c0a5601e7014982ddc02a209ed058b86484358a0c0100ae839f4030e020103fc813ca05270a510f8086944352207f9014940bae1e320569015c80baa0527020103fe83c0437fa0e7d0279c13cc000102eb817580a4c04160903037740a4e11c2192104c880a4c352102eb8100816d40b2a02eb0770810640d4a04110507814ac0de61c71037d8331c3e020ded01be81ef434620f310d988014c0ffe1bc483abc78a4356206510156872b434aa0757046587cb4130a1b2d01c5866120eaf075703c24232e140200a10153830043e8a0f010df482ac432420de10f8082a440d42001903d08038433c218dd004083a9407521cb10d98812c411961f31012180d8413da0be100c28321a1197069704658316c05ca083303f24232e0632083306064316e1dc2038b0e7282c6418b606a5020880e043b021bb506578232c3a020d81068081d041e821d2904f487ed41b6a0113077081c040d0201a9024880de4334a1cc90788803541612085d0664820a40a920c5c8447c223c18ae1f79029b819443df202b905c783914120601e2862bc2cc40ea20c57032887be405720b21025082384056219210f80826441d62080b0149c1fe438e2029282e9c28041dc20b21054a801ac0b020ae10080874041b02050101c0825041702030102e9808041dc200a1061d80ae4033e0e45047c819443df204fa83ffc02c43e62024301b081ffc14f904fb8fbc80b5c09f61c71066387c0434a20eb107b2801fc1247080b02dfc1fe40b7d055b82ad81fe412450257812b829f404ce020a81f1c3b840f2a1d45015281c64174e1e3502328280404020ee1005080f8c0dbe084d0218874c4165e0c4e836fc1b7c052a0bc103a982dfc03860a610e74814fc14d202df03a541b7e178a06df059740f8e02521ab50ca280f8c085e0b5b0534809cc0e1e0c3e8139c6cb401d2096e85d3c3b84174e084d021887a243a62027305a580d5c0932004504c281a14370a038500b540d5e06ae0b2f853480b7e0a8a02de8139c08040142039d0d6e82b74170a02fd07e0812640f8207cd01398309a174f0ba7009482cbc0a8a0bc50232829a405bf02b90c74805aa0d5f05f906c2876140d5d0b2f87d4801341e2a0c6907e482cbc3ef202d702a28119414d20bc50c7480b7c10760163047c829041982068f053080f4c15820e890024806ba05bf02df015c83d9414021c71072281064109e062f0028868c4118201b30c9087c043a0200d50e0080f341c9a18f10d8087844164a0cf7065e809c434da05cb020040b7e14021c2905d683d9405720e45020c8213c0c5e00510d188230432421f010e8087004079a0e4d0c7886c043c220b25016f42e9e14d20ba70232801ec0a8a0cdf04db81b7c134e013b067381f1e0572016a8673c280404020fc5020686e1419ce07c702474269e14020b210050866f4355a0aad0e9283494365a09a70028868c436e219210f8082a443ce20c250348812c4183207a6809dc03a434d2016a84dbc26dc0275007b8f148194409320c69003d800dc0d5e0083038742e9e32d2046502a282e9c385209b707d4801341e2a0b2f0fbc80b5c003604ed040680cb400ea0bf5074483f0415ee)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xba50573831943a8a004b0089824dc3ffa0ed906908373419ea04c3059981a2c0a120c450470864841f4219e100fc811640d7509378500824dc128a0145025d8130a126f0a0105d2863a40f8e0ec506ab824dc0985042782d6868340aea072d02b2822b43d1a06e504e28109a036f0b210050806dc0a4e0153057382494024a05b703ac42b9e174a084b02f582b9c0bc618e903e34054e323a015280dbc3b84174a1d450025806dc01aa0ba10637813fe0db208010c8e8159c09850c6f853482f14164200a10637836b419fa078784d687d641d5a06ad03c3813fc124d0c6f85d2863a41c8a0c6e80ebc2e943ab2048102c2870141f0a1f85044083c14108a1e0d0e5283204174201d68571c2b8c17f61d59024081614061a029907c287e14110206050e2a809541e0a1e0d0e5283204129e060b033786c0437021d0106c080e04170202d70e388166c108d09878dd280f6c16ea02a904c380f8c384a099a84c3c3b840f2a1a25048e82ce4390a0f59039b40f6e07b607950d12824741f4a07190770813640e6e098681edc0f6c07c5099b810080f6c16ea0c4d0154826b413360b3881edc0f6c1d4206a101508151408f503e381f18168c023a01ad0d428244c108903e385ba875d4390a091307c24168e374a0fa5053483b840b461d4501f1830a410b505a387708729406160605039b8168a069f0201035e86e341f5a01bd0f46801941ffa0c2700288648438020c0101ed80d3c011e03e304404197e08ca065e823dc1a2c174204c284bfc27140985065f85e28151431d2096f85348391412dd099b87708266c1f09096f84b780ae40cbe07a50770825fc3a8a0a890587811ea12ff097f058780bfc147e08a684bfc3b841eb208f90100825fc00020f01064c8256e3e02095a832fc63e40cbe1c2903d286e9436320ee9038c82e941f4a04be832fc3ba4363207a50dd281c640cbe079503c9828fc152a01a505d2813641f4a099f07684197e1f4a065e84cfc0b8c0e6d065f85d28216c19310127842d83a6212df0201036280ae431f20ee903d286e943632096f0e1482c3c024e0c650c90823840cbe099f05198153c11e207a30559425be12de05f300df82fc41dc20c33054482e0a18670bf1061983a6212df096f03b1806fa12df0c6507d2825ba0f4707a30427425be0e320ba504b780f7c09b1096f844a825bc0f2a0a3f048781ada12df096f064c4243e152a090e82f9c3b8405720ba503d283e94374a18f9077481c6436320c33064c8751410b503df81ef817ca1867065f06198271c11c101078083810541a06047e8083c31941742052106448244a0eff1e29035886ac40ca204990156869540572019a8249c124c0a41019b812083b840d02019b03ca81dfc020e0c670d02815d4140a06e50153830041e0219210f8081e841542008101588082c18e61bc103a1836540bae0be306814319e1482024107708319c054e0c01078082ac4175619210f8081a840f420aa1004080ac43962020b01e1831cc08ce1bc105e5820a43e52074306ca8175c174a062306818143a18cf0b750da6835d41672078506338340c3d4208be8633c3b8418ca0f5906338225409271ea1035b4319e390a0bb385d082f5a03370ee100cd82dd4369a04690154835d40aea0f85059c8266e1512085b84b780d8a033702a7060087d141e020ab10c90837843e0206a105508637405621cb10d8c8066c0c3a1a1d036a835340c521ad50e52806841a060c6504898216c1851019b87708216c129608bb00cd8340c1335019b8520809041dc20c6507ac8066c17660c6680cdc6814380a04050152823c4116e019b0249831ca176718f905d9878d418e60493054a80d8c11e2020f05d381cda17670ba505d9823c4145d0bb385d98244c06c5094b877086b94373206e5077287a640d12094b0357875141a05085b85d0828ca0b671ba5038c83ba4174a07c684cfc28cc1e0a1c050eac870743c1a1ca504cf42c3e037e0b0f0e4c406fe19d60a3300df82be40b66085a80dfc340c0b6601890fc4806fa19d70ceb04d282f441d2a03f10552877e403ad05b38644816cc093e0cd705e883a5407e20aa50efc81f1a093f0df90559416ce134a0cd70d724216e1a060b0f04d240cde14820701042683ea4009a1fa1078a87e341f1a0fc9019b81f541e1a070d0dea82f54172a1b0d02cc87434061a0b0d00c98216c0b6601a1024f82b9210b70ee1022480604152a1d45042d87a52066f0337031786e9404820ee10340863e407d61c49062486e54311a088d014c806641cd203950cd48127c3e3205830ea28265a0b07058304cbc265c39310583852083194054a058304f340fae1a060c65018582acc093e054f077082acc3a8a03ea82a7c0624037d03eb815283ba40e320fa5038081a0407c60165054080b543902080901f58153c143a02d7013b81e5c1402084f0028868c432421f010e0081d5413c218f1033b83cd4080205f7005b87852093f049f0261418be1b2a062f047d8166c1e0a0dd50d728122408160af901d68130a11f71d59047d810fa0b37030b0213c2acc081603ad02618109c037e04890d6a80b54180a04be80dfc2794080a01be8261c225409850ab3837286e641dca062903e3418be0532019907348122408161f1901d68130a066f0ce5047d80cda06171c050e0e87834394a01d6819bc29041dc208bb019b83b840616062f07ac82acc0b360bdf02c581f0a17bf05050eac82f7c3f11059b8120808743c1a018905efc0a9417bd0ab38dca83414111a0ab28317c340c10b61c988559c290404820ee1038081a0438220c6507ac8162c38920c490c46865243e32029900cc80e54335208f10152803c41566062f02c18166a0b17058b04f2806fe185204be82c5c1c6417be04bf02c540c2e152a030b038c82f7a06170a41012083b840d021c49062486e541a0a188d044687c640532019901ca866a4151200f10185818bc11821d0100df86c043932058302d542f7e14820ee103808340c18ca0f5905ef819ac14820241077081dcc174a) (ReplayFast.packedGroup 6 0x7368657c3b840f2a0caf053287f54046206a505958044c11f20e4505bb870a405960f6502df8106216ef0b7705d2836540cde1b010180874040a021b910080871c413ae0a9f031f801ac06860b0684ebc2e94152a09d701714044e040201130050432be040200a106578115c0227039d035e8361438e20256822bc115c16560ee905d281cdc1b2a0dd9033781764360208490dc080c043a021e4106c081404070206b5045c81ba4053a096d044887274172201010089801ac164e1c2900168327411a6074f05d281d0411f20e4501658331c3e020ded01be869440f7a1a31075883d941dc2068105d28248c366207ff02754234e174a08d303a0823e41c8a02cb066387c041eca04f902ad82afa164f0ba5031f80d0c1c8a0b27054980b8c160e1c89066787392160f0cc70f80837b406fa07bd0d1882c1c19a61bc4822bc3b840a6a1995022b87bb40aca05ff0ec281114188a0bbb04c886944385219210f808174c003d0457877482e941c8a04570105819ec38520abb021b419ee174a05d3055d426be1dc20ef50dd881ec40e6e09ae8557c151403ae0721034486c84050a0aae80ebc370403ad0aaf8557819fa0ebf0ee10672803c41eb2054505e281c040d02075f033d87a8411e20c7b07e881f440aea072d02b2822b400c6076f01b382a54054a01ef0e0240d9e148203670365407be1dc20ba500f780e043b021d0106c08270434421fb5038b803cc13a21dd101e882994179d067b8c74829a40cf5075f810080284073a06bd036c820043d1a0c7b0390837043b3a075f044080684029d062b8f1481ac4356206510e56811940c55088784438054a0c570a6903154221e3d420d028315c3b84164200a105d28024c3852062b05008221c18ca09db04a28051411060a8506e0828ca13b70ee105d28276c1eb208f10323804dc11e60aad039680a140b0a0dc1021882dac0096086b01b782cb20c8f0a01010082c8411d60647019c80764155a0cab00a84191e0efe0dc103234276e12fe09da8049c024c110e0c6505e282f9a01270b210050836b4316a05ad049280494335a01c504d687d6401260c010780864843e0207a10cf08248403c20081046181d641a0606e68461c3b8418ca0f59063d8230a17cf0a01010083b8416420be7019c80764155a072d0cc2800041eb20c01063d82eda17cf077f06e08136411f20ee10f5083d6416ef0ee9039b4221e04020d0306ca8221c3d4201a10425817ac00020c010c9081e8416ee077f05f34221e12fe088681b3c3b840e02068107ac87a8418f6036685d1c2e8c129e094b045b81cda026f077f0557c3704155d0c7b8f5081cda0ba70ee105d28174c18f503db8dd283ba407b60d03009b40f6e18ca08f901f3c3b843d420f5901f3416ce328a096f06ca816ca17270ba505c98328c3ef219450dd2825bc1b2a0ee901ed428fe174a19450dd2825bc0cfe0d95037280f6a19471bb90681865141b2a096e85c9c3194172601a506ca8328c147d0893852083b840e02084d07d4801343f420f150fc683e341f92089307a281f541e1a070d0dea82f54348a1b0d0186816643a1a0b0d00c98069c1b320dc102b3833fa034f0ee1044a8122403020ef505448069c19d6017e8449c3e9414d218e9015c863e41dc20893050682aa4341a1f850dc28203439ea030b042587514158d030b85d280c2a158f0ba505428212c1b820ac704294224e11260d95057181e1412e600ab06ab86a2211270ee10681831941126070103408041c3baa07d1044e815d4380a0b89066d810141b820337033f870a40b9e0432866dc336c054a1c29019b8138a020f0a41077081c04174a010705ac80d643aea05050eac83e24041a0bb3044a80a940a5e05d507e080cdc0cfe0cfa85d9c7e241b820d56839bc2e94112a0913039b4041e020e0c9883f7c37040fdd0c178fd08305a19a70cd30d9881ffa182f0c1705d982a12182f0c170e4282ece1b820bb282dfc16fc19e50cd380588334c04a505b3868183194130d0c17860b8136217af0dc105d082f5a0f8f0b7503c6834740a3a1e0d00c487e84182d03e7844a82e941f4a0719039b4261e174a098680a7c3e94020d098784c3825ba020f1b1900834101e066e0b0e8083c2e941a060c6504898041a069f0ebd036c82004069d010780ef8370403ae0465053482e9431d207ef004e8041c097d07ef85d081fba03bf0ba500ef81c8436420aaf829080d8a0b9f05cf05028701419b60aae82e7c173c31f20c9905d28244c080d0d5785d080cda0cff0ce500eb86c6438e20ceb83d28153a19b70ee1038081a040fa21a050602812241a060cda82a7c2f140a9e07950fd086e94097e0ceb059c87be40cfe0d568675c2e9419d6014f063286b940dca1b99031480f9a097f0ba5018e81bb40a3a0ca90456812fa0a9f0ba502a7812b4063a06ed028e832a4115a07c702404153e174a054f078a80cdc0f0a0b750da6875d40aea0f850e4280c2e09120d0306328244a0a9f1ba502a7863e414020201077082e94061605b305ba83ce40e7202a902ba82ce402d6092a82d9c3e940b65030b87c280c2a0a9f0af90e428153a03af089502b3425fe0ca20c6902fc837e4330a1d8506c282b940efd056782b382b1a17af02b90c7482f5a0acf06d904008159c12fe0d848563c29a4158e02b90c7481fba158f09c50cc283a143b0a03628571c2b8c112a0dc105638075c1e8a094d01ba869143e3a0f1d038e80c34066e0c468563c25a40cd2046903a2823a4071a1f69014c80cdc158d01d780eb82f6437b201a100db8166c035a04a902134166e0b3604ad0506875d41e5a1d6507d6837e4138a08fa82cdc109c363a0aa90154872a41aca0ca902cd818a2036f194d0da682c7416ca031d05c68747435ca09c5019b4109e084e01b705ba81e341a3a0365028e86e34023a1b9902cdc27140b3501b7852083e0436021b810180874041b02050101c082304117206e905c082e44020202d700db870a409fe0b21005082b9c1b5a0125067e807140f0d0ae7810083b840142)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xe9505cf80f9c029e079503e34053e029e1e0c81f3c053c07cd0b9f86ca87a840342018905cf87832080f0c6506818101c09ed0c7b863d8340c1b2a03f7042683ea4009a1fa1078a831a41f1a0fc90571802aa07ef18e901fb823ac013a0d210400832a4082a096f0d5a83f04328a00e9005681e4c0d09096f83bf825bc097e0a2a8475c23ac0a5a1c450552827e433f2088703bf82c3c19461c290f508068411ee0a5f074c4221e356a0fc10ca2867540d2a07930ddc423ae11d60295044387a84034205e30425817ac175e09df030281d7c034a0a67009486ad41f8205e903158026214cf077f0533423ae11d601df05c2423ae11d60dc10ca28105c1176038503c286e1435aa064b05c9423ae11d6038503c286e1435aa095f03bf832241726060a8475c12640cbd03f7845682f4407ee1ea106028077e09321945032f431ee1dc20c6507ac83ba418f600ab0c748077c11d500ab878a82e14112508eb815c823ac170a04990ca28197c1b2a034e8475c23ac328a00ab04b381cda11d708eb0dc2812640cbe0d95039b8305c029e1f848475c2f5c070a08eb042d8796217af049905eb423ae0efe0c17039b836540cbe1f7880efc6c7415520ca90d6a8224c0932194505ebc25bc1b2a0986863dc3b84052a00f1038c831ea11270c690449431ee18f60bd700ef823ac18d204650449423ae31d202b9047583204110207ee8475c1194178a085b85d2829a410b50bd7859082e940f2a1fa105eb81ac4356202ad0e568695411d601270462802741a4208010249837040efd0127850082c84024e072f00cd8227c1509019b80cd804a4356a0fc106e0832b43642009902f48276c0125019b80cd8225c36410127836c81c84113f0dc1044bc2e84112d07938cb4879840f250bd78c7482f5c0a420c1680efc22ec03be060483c9c78d40c561fa50d2a811940f2503638185822020f270a69015c82f140a8a18e905d281d7c0f260ce50f7c80d8c113e0bd100934227e0e020681044f826bc098d089f844f82caa0f270793011d8252c06c60895063d82e8c0fc5094b80eb8252a04770ba50c5c86684182e0895011d81b9439ca0737040b408ee1dc207010340803c43d420c7b011d41e4e174a0d0304fc82f443dca0d95009387a840f26026483afc319438ca05f1068181d7c112a0bae83afc22ec1295062b831581d7c1a060d9506578225409121ea1033781764360208490dc0874043c820d8101c0822e411220b81013c80b5c197601db034d836140bf20e8501ed41a6e040200a10cf881a6c073a0ebd035e81b641002191d012b822020d370a01015c81a6c128a01c50500808041dc20ba5034d8092a03b7052d020a867e407b7069b0e3880f6a0d370a010590802840d360ee105d28076c042e09730c7480b2c0f6d0caf815c832bc03420aae8657c15140bd6084b0c74832bc1d320baf0302432be0f2604d883afc31940ebe0aaf044a82f14195e0ee904d7432be0a8a02b90c74832bc113e030b064c42cae12e6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x97f00eb863a40b66077f075e81af4371a08010f4681c84184e0d850185868c412b6088083bfc08040efe0a4d02fc871c40a9d077f83bf819fc1a420912833fc19fc3dda05650ec286c8406160c81050b8236a0cff067f047c416ce0b66065f06ca8340c1a4208010489c19fc1d0905b385c280e140b650d038681831940efe0913051f82e14069e065e8489c2e94341a1b8502fc82a140cbe09130253428fe147e056504c380e12147f05b3051f815d417ad05b3833f862220eff03650dc6819fc37310c7b85208090419ca0c7b05ba87e641f32021d03c68347406ca051d0dc6828141126077f04c4812640b65077f877082e9401e2077f009483f041b821cd500c487a841a06010e83bfc1dfc080e) (ReplayFast.packedGroup 1 0x18f71b1903d2863e4374a0545063d825fc3f420c690449802ac03ae1b8d0f4680d8c0e41097f84bf86ad41f8219450fbc83e940e320f1903c9815a212ff)))))))

private def bank4 : ReplayFast.Store4 := ReplayFast.fromStore2 bank
private def certifiedSet : List Nat := [0x100000000000000000000110020402809000020000000000000000, 0x100000000000000000000110020402409000020000000000000000]
private def outputSlots : List Nat := [213, 1597]

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem checkOutputs :
    List.map (ReplayFast.get4 (ReplayFast.runProg 8 (ReplayFast.evenMask 8)
      (bank4, ReplayFast.get4 bank4 0) pr).1) outputSlots = certifiedSet := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem certifiedValid {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    ∀ c ∈ certifiedSet, Valid (CertH5.Sinz.extAssign p w) c := by
  intro c hc
  have hg : ReplayFast.Good4 (CertH5.Sinz.extAssign p w) bank4 :=
    ReplayFast.good4_fromStore2 (Replay.init (bankLink m sz extraU0 extraU1))
  have hs := (ReplayFast.runProg_sound (st := (bank4, ReplayFast.get4 bank4 0))
    8 8 hg (hg 0) pr).1
  rw [← checkOutputs] at hc
  rcases List.mem_map.mp hc with ⟨i, hi, rfl⟩
  exact hs i
end Packed34Bank.Shared0


namespace Packed34Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| pos 42 ||| neg 43 ||| neg 47 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 62 ||| pos 64 ||| pos 106)) (b32 : f 32 = true) (b42 : f 42 = false) (b43 : f 43 = true) (b47 : f 47 = true) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b62 : f 62 = false) (b64 : f 64 = false) (b106 : f 106 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 84, 87, 95, 97, 106, 113, 124, 128, 212] := by
    by_contra hno
    have : (neg 32 ||| pos 42 ||| neg 43 ||| neg 47 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 62 ||| pos 64 ||| pos 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 84 ||| 2 ^ 87 ||| 2 ^ 95 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 124 ||| 2 ^ 128 ||| 2 ^ 212).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h95 : (2 ^ 95 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h124 : (2 ^ 124 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h84, h87, h95, h97, h106, h113, h124, h128, h212]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 95/2=47 by decide, show 95%2=1 by decide] at ek; simp [b47] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 124/2=62 by decide, show 124%2=0 by decide] at ek; simp [b62] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek

end Packed34Bank.L0Data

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
theorem Packed34Bank.L0Proof : Packed34Bank.R0.H1 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result : Valid (CertH5.Sinz.extAssign p w) (neg 32 ||| pos 42 ||| neg 43 ||| neg 47 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 62 ||| pos 64 ||| pos 106) :=
    Packed34Bank.Shared0.certifiedValid m sz extraU0 extraU1 _ (by decide +kernel)
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b47 : CertH5.Sinz.extAssign p w 47 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (47 : Nat) = CertH5.slot 46 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (46, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 46 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b62 : CertH5.Sinz.extAssign p w 62 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (62 : Nat) = CertH5.slot 61 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (61, true, false) (by decide)).mp ⟨i, (coord (q i) 61 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed34Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b32 b42 b43 b47 b48 b53 b56 b62 b64 b106


namespace Packed34Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| pos 42 ||| neg 43 ||| pos 47 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 62 ||| pos 64 ||| pos 106)) (b32 : f 32 = true) (b42 : f 42 = false) (b43 : f 43 = true) (b47 : f 47 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b62 : f 62 = false) (b64 : f 64 = false) (b106 : f 106 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 84, 87, 94, 97, 106, 113, 124, 128, 212] := by
    by_contra hno
    have : (neg 32 ||| pos 42 ||| neg 43 ||| pos 47 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 62 ||| pos 64 ||| pos 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 84 ||| 2 ^ 87 ||| 2 ^ 94 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 124 ||| 2 ^ 128 ||| 2 ^ 212).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h94 : (2 ^ 94 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h124 : (2 ^ 124 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h84, h87, h94, h97, h106, h113, h124, h128, h212]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 94/2=47 by decide, show 94%2=0 by decide] at ek; simp [b47] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 124/2=62 by decide, show 124%2=0 by decide] at ek; simp [b62] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek

end Packed34Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed34Bank.L1Proof : Packed34Bank.R0.H2 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result : Valid (CertH5.Sinz.extAssign p w) (neg 32 ||| pos 42 ||| neg 43 ||| pos 47 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 62 ||| pos 64 ||| pos 106) :=
    Packed34Bank.Shared0.certifiedValid m sz extraU0 extraU1 _ (by decide +kernel)
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b47 : CertH5.Sinz.extAssign p w 47 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (47 : Nat) = CertH5.slot 46 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (46, true, false) (by decide)).mp ⟨i, (coord (q i) 46 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b62 : CertH5.Sinz.extAssign p w 62 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (62 : Nat) = CertH5.slot 61 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (61, true, false) (by decide)).mp ⟨i, (coord (q i) 61 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed34Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b32 b42 b43 b47 b48 b53 b56 b62 b64 b106


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 :=
  (Packed34Bank.R0.main Packed34Bank.L0Proof Packed34Bank.L1Proof)

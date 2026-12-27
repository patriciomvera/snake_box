import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
  (∀ z ∈ ([(31,true,true),(35,true,true),(7,true,true),(55,true,true),(7,false,false),(37,true,false),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(31,true,false),(35,true,true),(7,true,true),(55,true,true),(7,false,false),(37,true,false),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R0


namespace Packed33Bank.R1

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
  (∀ z ∈ ([(48,true,true),(31,true,true),(35,true,true),(7,true,true),(55,true,true),(7,false,false),(37,true,false),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(48,true,false),(31,true,true),(35,true,true),(7,true,true),(55,true,true),(7,false,false),(37,true,false),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R0.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (48 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R1


namespace Packed33Bank.R2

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
  (∀ z ∈ ([(31,false,true),(48,true,true),(31,true,true),(35,true,true),(7,true,true),(55,true,true),(7,false,false),(37,true,false),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(31,false,false),(48,true,true),(31,true,true),(35,true,true),(7,true,true),(55,true,true),(7,false,false),(37,true,false),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R2


namespace Packed33Bank.R3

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
  (∀ z ∈ ([(3,true,true),(31,false,true),(48,true,true),(31,true,true),(35,true,true),(7,true,true),(55,true,true),(7,false,false),(37,true,false),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(3,true,false),(31,false,true),(48,true,true),(31,true,true),(35,true,true),(7,true,true),(55,true,true),(7,false,false),(37,true,false),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R2.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (3 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R3



namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (leaf 40134926016521)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == neg 4 ||| neg 8 ||| neg 20 ||| neg 36 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 4 ||| neg 8 ||| neg 20 ||| neg 36) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 4 ||| neg 8 ||| neg 20 ||| neg 36)) (b4 : f 4 = true) (b8 : f 8 = true) (b20 : f 20 = true) (b36 : f 36 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [9, 17, 41, 73] := by
    by_contra hno
    have : (neg 4 ||| neg 8 ||| neg 20 ||| neg 36).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 9 : Nat) ||| 2 ^ 17 ||| 2 ^ 41 ||| 2 ^ 73).testBit k = false
      have h9 : (2 ^ 9 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h73 : (2 ^ 73 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h9, h17, h41, h73]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · rw [show 9/2=4 by decide, show 9%2=1 by decide] at ek; simp [b4] at ek
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek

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
theorem Packed33Bank.L0Proof : Packed33Bank.R3.H1 := by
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
  have b4 : CertH5.Sinz.extAssign p w 4 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (4 : Nat) = CertH5.slot 3 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b4 b8 b20 b36


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 13087318147) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 11545744547843) (leaf 20341837570051)))) (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 77524764762243))))) (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011)))) (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507))))) (.fork (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 110511187370119)))))) (.fork (.fork (.fork (.fork (leaf 110511187370117) (leaf 118482109776547054372307076)) (.fork (leaf 118482109776551452888604806) (.fork (leaf 118482109776551452888604804) (leaf 1138699)))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 1155085))))) (.fork (.fork (.fork (leaf 15944059559941) (leaf 24740152582149)) (.fork (leaf 24740957921293) (.fork (leaf 81000834017453136196747268) (leaf 95118293049477)))) (.fork (.fork (leaf 112710479093893) (leaf 112711552835717)) (.fork (leaf 112711552966797) (.fork (leaf 119691183188128672001376388) (leaf 1171471)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17043571204103) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215)))) (.fork (.fork (leaf 43433863553039) (leaf 43432789794823)) (.fork (leaf 43433863667727) (.fork (leaf 96217938911367) (leaf 120295719821861886777966726))))) (.fork (.fork (.fork (leaf 120295719893927177464438922) (leaf 82209907429028706310520840)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))) (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683)))))) (.fork (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 29139004497941)))) (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801187861) (leaf 46732801122309))))) (.fork (.fork (.fork (leaf 83418980732527781374738436) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))) (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 99516339626117) (.fork (leaf 117108525670533) (leaf 117110136348821))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117110136283269) (leaf 122108149311589196837830788)) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551)))) (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))))) (.fork (.fork (.fork (leaf 47830836371463) (leaf 47832447049751)) (.fork (leaf 47832446984199) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)))) (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559)))))) (.fork (.fork (.fork (.fork (leaf 118209782145159) (leaf 122713866609000723063652486)) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 48929945346069)))) (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))))) (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 84122774184073)) (.fork (leaf 101715094462601) (.fork (leaf 101715094446217) (leaf 123318403314792081432674440)))) (.fork (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1946378259) (leaf 3959660571)) (.fork (leaf 2080595987) (.fork (leaf 3959676955) (leaf 1812094987)))) (.fork (.fork (leaf 3959644179) (leaf 3959644171)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 1015176725534081272640691126410))))) (.fork (.fork (.fork (leaf 1286173) (leaf 15944730714125)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389)))) (.fork (.fork (leaf 121506572230805) (leaf 103914386186381)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))))) (.fork (.fork (.fork (.fork (leaf 1302559) (leaf 18144022454295)) (.fork (leaf 18144022454287) (.fork (leaf 52229017165851) (leaf 17044242358287)))) (.fork (.fork (leaf 34636696870935) (leaf 34636696870927)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895))))) (.fork (.fork (.fork (leaf 122606218076311) (leaf 105014032031887)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 1318945) (leaf 35736342749209)) (.fork (leaf 35736342749201) (.fork (leaf 35736342732825) (leaf 35736342732817))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35736342700049) (leaf 106113677910169)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 123708011454621)))) (.fork (.fork (leaf 123708011454617) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))))) (.fork (.fork (.fork (leaf 54429248413699) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))) (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597)))))) (.fork (.fork (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 55528357404677) (.fork (leaf 88255274414894044026257412) (leaf 99517413499013)))) (.fork (.fork (leaf 125906229436549) (leaf 126945623549545180858433668)) (.fork (leaf 126945623585573977877397636) (.fork (leaf 1368103) (leaf 30239724216359))))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 56628540203047) (.fork (leaf 88859811120685952352403462) (leaf 127005875364007))) (.fork (leaf 127005338427527) (.fork (leaf 127005875298439) (leaf 127550160255335989672951942)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127550160291364786691915910) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 89464347826477860678565896) (leaf 90068884532266470469812234)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))))) (.fork (.fork (.fork (leaf 1417261) (leaf 59926403964965)) (.fork (leaf 59926403964941) (.fork (leaf 59926403915789) (leaf 59927477723149)))) (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)))))) (.fork (.fork (.fork (.fork (leaf 130304812884139) (leaf 130304007577765)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)))) (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408739961713229964)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 61026049810471))))) (.fork (.fork (.fork (leaf 61027123585039) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 91277957943850287122137102) (leaf 131403519221927)) (.fork (leaf 131404458745999) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (.fork (leaf 129968307114531869905174670) (leaf 1450033)))) (.fork (.fork (leaf 62126769446959) (leaf 62126769446957)) (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751783085))))) (.fork (.fork (.fork (leaf 130572843752768134553338000) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 1482805) (leaf 33538661720085)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))))) (.fork (.fork (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)) (.fork (leaf 134702859460787) (.fork (leaf 134702322573477) (leaf 134702322573461)))) (.fork (.fork (leaf 134702859460757) (leaf 134702322458773)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))))) (.fork (.fork (.fork (leaf 131781917195880447467618452) (leaf 1499191)) (.fork (leaf 34638307680295) (.fork (leaf 65425170161715) (leaf 34638307581975)))) (.fork (.fork (leaf 65425170161703) (.fork (leaf 65425170161687) (leaf 93694038668630720082395158))) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)) (.fork (leaf 135802505322675) (.fork (leaf 135802505322663) (leaf 132384387839312852956790934)))) (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577))))) (.fork (.fork (.fork (leaf 35737953558581) (leaf 35737953558569)) (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 35737953542169)))) (.fork (.fork (leaf 66524816023605) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719513)))))) (.fork (.fork (.fork (.fork (leaf 136902151184567) (leaf 106115288703129)) (.fork (leaf 136902151184565) (.fork (leaf 136902151184537) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))))) (.fork (.fork (.fork (leaf 138001528610971) (leaf 1548349)) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925)))) (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (.fork (leaf 106115557138605) (leaf 106115557138589))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)))) (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 96114251522628260181950494)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 4362592317)))))) (.fork (.fork (.fork (.fork (leaf 4362592313) (leaf 4362592289)) (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575905)))) (.fork (.fork (leaf 8657575997) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601))))) (.fork (.fork (.fork (leaf 8657575985) (leaf 8657575969)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609)))) (.fork (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295))) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953559201)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17248559293) (leaf 12953526449)) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897)))) (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))))) (.fork (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 124808731320451) (leaf 1613893)) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013)))))) (.fork (.fork (.fork (.fork (leaf 55531042021381) (leaf 97926681115943859833552900)) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661)))) (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 136617030286625992909299906) (.fork (leaf 136617030250594996665729156) (leaf 136617030286623793684693124))))) (.fork (.fork (.fork (leaf 136617030286625992707948676) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719)))) (.fork (.fork (leaf 47833655336967) (leaf 56629748359175)) (.fork (leaf 56630687948871) (.fork (leaf 47834057990151) (leaf 127008023060679))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127007083520135) (leaf 127008023044231)) (.fork (leaf 137221566956385805480247430) (.fork (leaf 137221566992417901034094726) (leaf 1646665)))) (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 114912455614661))))) (.fork (.fork (.fork (leaf 128107132035271) (leaf 128107132035269)) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103698205960868233352)))) (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 99740291233316286277107722) (.fork (leaf 138430640403999518663131274) (leaf 130306155323589)))))) (.fork (.fork (.fork (.fork (leaf 114912724033677) (leaf 130306960662733)) (.fork (leaf 130306155323533) (.fork (leaf 130305886822541) (leaf 139035177109791426989342916)))) (.fork (.fork (leaf 139035177109791426989342860) (leaf 139035177109789777520525452)) (.fork (leaf 139035177109791426989293708) (.fork (leaf 61028197523471) (leaf 61029271330831))))) (.fork (.fork (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)))) (.fork (.fork (leaf 100949364644899552838074382) (.fork (leaf 1712209) (leaf 62127843434569))) (.fork (leaf 62127843434513) (.fork (leaf 62127843385361) (leaf 123709085556937))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140244250453817950360633488) (leaf 140244250521373594172850320)) (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506)))) (.fork (.fork (leaf 1744981) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164))))) (.fork (.fork (.fork (leaf 134705007206611) (leaf 117112149942421)) (.fork (leaf 134704470319253) (.fork (leaf 134705007206549) (leaf 141453323896930263275028676)))) (.fork (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 1761367)))))) (.fork (.fork (.fork (.fork (leaf 65427317923927) (leaf 65426915254343)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)))) (.fork (.fork (leaf 103367511432038389123694614) (leaf 122609976631495)) (.fork (leaf 135804653068499) (.fork (leaf 122609976631447) (leaf 135804116164759))))) (.fork (.fork (.fork (leaf 135804653068487) (leaf 122609976533143)) (.fork (leaf 135804653068439) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)))) (.fork (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)) (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 48934106603593))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526426882133) (leaf 48934106603545)) (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 66526426865737)))) (.fork (.fork (leaf 48933972287513) (leaf 66526426767385)) (.fork (leaf 103972048137830297584173080) (.fork (leaf 136904298930391) (leaf 123709622509721))))) (.fork (.fork (.fork (leaf 136903762043033) (leaf 136904298930389)) (.fork (leaf 123709622493337) (.fork (leaf 136903762026649) (leaf 136904298930377)))) (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771)))))) (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 105181121531399715726983244)) (.fork (leaf 105181121531399715726917660) (.fork (leaf 123709890928845) (leaf 139103322218709)))) (.fork (.fork (leaf 123709890928797) (leaf 139103322218701)) (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 121510330736797))))) (.fork (.fork (.fork (leaf 139103053717661) (leaf 139103053652125)) (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 69825364418639)))) (.fork (.fork (leaf 52232641437727) (.fork (leaf 69825364418591) (leaf 105785658228184424664186910))) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862815)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 144474900589715786290544798) (leaf 144476007398866557538517150)) (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025212113) (leaf 123710025113761)))) (.fork (.fork (leaf 123709890896033) (leaf 145080544100153216969933008)) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))))) (.fork (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339)))) (.fork (.fork (leaf 6778806307) (leaf 7181492323)) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 7718396003)))))) (.fork (.fork (.fork (.fork (leaf 7181459523) (leaf 7181459491)) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435)))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)) (.fork (leaf 15772459235) (.fork (leaf 15369789635) (leaf 15369789603))))) (.fork (.fork (.fork (leaf 15772475619) (leaf 15504007363)) (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442787)))) (.fork (.fork (leaf 16309313699) (leaf 15235309731)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 64328745918563))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509))))) (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 1892455)))) (.fork (.fork (leaf 65428391780451) (leaf 61029808365639)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711)))))) (.fork (.fork (.fork (.fork (leaf 56631493189671) (leaf 131407277777123)) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239)))) (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))))) (.fork (.fork (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (.fork (leaf 62129454243913) (leaf 62129454243881)))) (.fork (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642313))) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 136904835915977))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136904835899593) (leaf 147497805479605312215908520)) (.fork (leaf 147498100659037338227769512) (.fork (leaf 1925227) (leaf 61030211084387)))) (.fork (.fork (leaf 67627280851043) (leaf 67627415068771)) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003))))) (.fork (.fork (.fork (leaf 138004750229731) (leaf 138004481728683)) (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662957)))) (.fork (.fork (leaf 68727060930605) (leaf 110016824868412175078228012)) (.fork (leaf 139104127590605) (.fork (leaf 130307497500845) (leaf 139104127393965)))))) (.fork (.fork (.fork (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732)) (.fork (leaf 148706731317236538923385004) (.fork (leaf 148707174052606756504830124) (leaf 1957999)))) (.fork (.fork (leaf 69826572574823) (leaf 62129856897103)) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767))))) (.fork (.fork (.fork (leaf 62129856700463) (leaf 140203773452463)) (.fork (leaf 149311710749391465442230478) (.fork (leaf 1974385) (leaf 111225898279995991999184944)))) (.fork (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179)))) (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093))))) (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300533)))) (.fork (.fork (leaf 64328208916533) (leaf 112434676557187077582389332)) (.fork (leaf 112434676557187077582389300) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)))))) (.fork (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869)))) (.fork (.fork (leaf 139104664461525) (leaf 139104664461493)) (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 151125025727869210456785076))))) (.fork (.fork (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255)))) (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975162423)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69826975031351) (leaf 65427854778423)) (.fork (leaf 113039213253971786519593046) (.fork (leaf 113039213253971786519593014) (leaf 113039213249465437307715638)))) (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055))))) (.fork (.fork (.fork (leaf 136905775308983) (leaf 140204310323415)) (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393988790)))) (.fork (.fork (leaf 151729562420147570182111414) (leaf 2039929)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643491687329514818043960)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 136905775554793) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)))) (.fork (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))))) (.fork (.fork (.fork (leaf 8523849851) (leaf 8389615731)) (.fork (leaf 8389615723) (.fork (leaf 8389615675) (leaf 8523833451)))) (.fork (.fork (leaf 8523833403) (leaf 8255332459)) (.fork (leaf 8255332411) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17114833147) (leaf 16980599019)) (.fork (leaf 16980599003) (.fork (leaf 17114816747) (leaf 16846315739)))) (.fork (.fork (leaf 16846250203) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732019293))))) (.fork (.fork (.fork (leaf 68727732019261) (leaf 114852675792886373586534460)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757)))) (.fork (.fork (leaf 139105067180253) (leaf 139105067180221)) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))))) (.fork (.fork (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423)))) (.fork (.fork (leaf 115457138711701987074490430) (leaf 141304358985951)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919))))) (.fork (.fork (.fork (leaf 140204578824415) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041)))) (.fork (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 141304358969537))) (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141303956119745) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4210951) (leaf 4227341)) (.fork (leaf 4243725) (.fork (leaf 4227345) (leaf 4260113)))) (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4243733) (leaf 4210967)))))) (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4342043) (.fork (leaf 4243741) (leaf 4210975))))) (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4276517) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 4276519) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358441) (leaf 4210987)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4210991)))) (.fork (.fork (leaf 4260143) (leaf 4210995)) (.fork (leaf 4276531) (.fork (leaf 4227381) (leaf 4243765))))) (.fork (.fork (.fork (leaf 4276533) (leaf 4358453)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535)))) (.fork (.fork (leaf 4211007) (leaf 4227393)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397)))))) (.fork (.fork (.fork (.fork (leaf 4243781) (leaf 4276549)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))) (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4211023))))) (.fork (.fork (.fork (leaf 4260175) (leaf 4211027)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4342101)))) (.fork (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4227417))) (.fork (leaf 4276569) (.fork (leaf 4325721) (leaf 4227421)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243805) (leaf 4292957)) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4358499) (.fork (leaf 4243813) (leaf 4227437))))) (.fork (.fork (.fork (leaf 4243821) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))) (.fork (.fork (leaf 4358513) (leaf 4227445)) (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4260215)))))) (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4358523) (leaf 4243837))))) (.fork (.fork (.fork (leaf 4211071) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 4424069)) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4407687)))) (.fork (.fork (leaf 4424073) (leaf 4473225)) (.fork (leaf 4440461) (.fork (leaf 4407695) (leaf 4456847))))) (.fork (.fork (.fork (leaf 4489615) (leaf 4424085)) (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4456855)))) (.fork (.fork (leaf 4473239) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))))) (.fork (.fork (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4522397))))) (.fork (.fork (.fork (leaf 4538781) (leaf 4407711)) (.fork (leaf 4489631) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4473253) (.fork (leaf 4407719) (leaf 4456871))) (.fork (leaf 4473255) (.fork (leaf 4407723) (leaf 4489643)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4506029)))) (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4489647) (.fork (leaf 4489649) (leaf 4407731))))) (.fork (.fork (.fork (leaf 4473267) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735)))) (.fork (.fork (leaf 4456887) (leaf 4473271)) (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4489661)))))) (.fork (.fork (.fork (.fork (leaf 4555197) (leaf 4407743)) (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897)))) (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4440517))))) (.fork (.fork (.fork (leaf 4473285) (leaf 4407751)) (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4424137)))) (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4506059))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4506061) (leaf 4424145)))) (.fork (.fork (leaf 4489681) (leaf 4506065)) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451))))) (.fork (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4473303) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4538845)))))) (.fork (.fork (.fork (.fork (leaf 4407775) (leaf 4456927)) (.fork (leaf 4489695) (.fork (leaf 4424161) (leaf 4456929)))) (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547))))) (.fork (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4407783) (leaf 4424169)))) (.fork (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 4424173))) (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4407791)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456943) (leaf 4489711)) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4473333)))) (.fork (.fork (leaf 4407799) (leaf 4456951)) (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4456953))))) (.fork (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))) (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))))) (.fork (.fork (.fork (.fork (leaf 4489725) (leaf 4522493)) (.fork (leaf 4555261) (.fork (leaf 4407807) (leaf 4456959)))) (.fork (.fork (leaf 4489727) (leaf 1204235)) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 286731))))) (.fork (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 11677319179) (.fork (leaf 12080021515) (leaf 12214255627)))) (.fork (.fork (leaf 483339) (leaf 1531915)) (.fork (leaf 1138747) (.fork (leaf 548875) (leaf 1597451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138755) (leaf 13690830859)) (.fork (leaf 14227767307) (.fork (leaf 14362001419) (leaf 1794059)))) (.fork (.fork (leaf 1794187) (leaf 15033171979)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795))))) (.fork (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323)))) (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))))) (.fork (.fork (.fork (.fork (leaf 11543085075) (leaf 11677319187)) (.fork (leaf 12080021523) (.fork (leaf 12214255635) (leaf 483347)))) (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))))) (.fork (.fork (.fork (leaf 13690830867) (leaf 14227767315)) (.fork (leaf 14228283476) (.fork (leaf 14362001427) (leaf 1794067)))) (.fork (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 876563))) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 942099))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 16643981331) (.fork (leaf 10200834072) (leaf 10939990040)))) (.fork (.fork (leaf 10201030680) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 112160387203096) (leaf 10201423896))))) (.fork (.fork (.fork (leaf 10201489432) (leaf 136349643374616)) (.fork (leaf 11543085091) (.fork (leaf 11677319203) (leaf 11678277678)))) (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363)))))) (.fork (.fork (.fork (.fork (leaf 1531939) (leaf 1335355)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13690830883)))) (.fork (.fork (leaf 13691543628) (leaf 14227767331)) (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 1794083))))) (.fork (.fork (.fork (leaf 1794211) (leaf 15033172003)) (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155)))) (.fork (.fork (leaf 1335403) (leaf 1925283)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 95669054717996) (.fork (leaf 11543207980) (leaf 11543273516)))) (.fork (.fork (leaf 112161729380396) (leaf 117659287601196)) (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108))))) (.fork (.fork (.fork (leaf 11543666732) (leaf 136350985551916)) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 11677425710)))) (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 112161863598126) (.fork (leaf 116559910174766) (leaf 117659421818926)))))) (.fork (.fork (.fork (.fork (leaf 14698266670) (leaf 123156980039726)) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 11677884462)))) (.fork (.fork (leaf 16308879406) (leaf 136351119769646)) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12080144436))))) (.fork (.fork (.fork (leaf 112162266251316) (leaf 116560312827956)) (.fork (leaf 117659824472116) (.fork (leaf 14698315828) (leaf 123157382692916)))) (.fork (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 12080537652))) (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12214362166)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112162400469046) (leaf 116560447045686)) (.fork (leaf 117659958689846) (.fork (leaf 14698332214) (leaf 123157516910646)))) (.fork (.fork (leaf 12214689846) (leaf 15772074038)) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 136351656640566))))) (.fork (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (.fork (leaf 13690830907) (leaf 14227767355)))) (.fork (.fork (leaf 14362001467) (leaf 1794107)) (.fork (leaf 15033172027) (.fork (leaf 876603) (leaf 1925179)))))) (.fork (.fork (.fork (.fork (leaf 1532011) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 16643981371)))) (.fork (.fork (leaf 16644530296) (leaf 13690830915)) (.fork (leaf 13691805772) (.fork (leaf 14227767363) (leaf 14228676692))))) (.fork (.fork (.fork (leaf 14362001475) (leaf 14362894422)) (.fork (leaf 1794115) (.fork (leaf 15033172035) (leaf 876611)))) (.fork (.fork (leaf 1925187) (leaf 1597547)) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990851) (leaf 16643981379)) (.fork (leaf 16644595832) (.fork (leaf 116561923440716) (leaf 117661435084876)))) (.fork (.fork (leaf 123158993305676) (leaf 15772254284)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596))))) (.fork (.fork (.fork (leaf 117661971955796) (leaf 123159530176596)) (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 14228021332)))) (.fork (.fork (leaf 136353669906516) (leaf 14698594390)) (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 15772336214)))))) (.fork (.fork (.fork (.fork (leaf 14362239062) (leaf 16309207126)) (.fork (leaf 136353804124246) (.fork (leaf 15034179680) (leaf 1794155)))) (.fork (.fork (leaf 1925339) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 16644792440) (leaf 15033262176))))) (.fork (.fork (.fork (leaf 15772418144) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x32a106c04a1c62fea30719558881c6796217349fd8c5fd477612fb18bfa8dec62ffa3bb093d8c335416693bb19c108aec6424233b1919088ec62d163db185c58b6c6141635b18f85896c63c3639b184ad8a6c61336381098d8c262c43632431059a4fac612ba2eb185058786a6d632031052d49ac63e460c529d58c342c18952ab184148cac62fea16909158cb2c418953cb18f358b2c61a16098a9a58cc2c418b524b185058216a7163085b1458c282c155530b18f0585baa41631f531f98c5b0c72212f318fc185eca6e630d0b1398c5f2c3c313b3186ed85eea5663089d1998c29f446630c7d05794f4c641022d318ef88d4c63d7225318bbc828c272631f531498c31ec6263097b1098c2b6c7c63083b1718c591c6c6316671318c2e5c74630d151518c7c746463171d1118c35b469a13c3186e18b0c6166a34318b4d890c61a161e6a9c18c246450630bc31818c5f2c40630d0b0b4d4ff464d021f0897e8c5fc46fa31f5313e8c59ec77a3094715e8c259c67a3099711e8cad447ba31f0916e8c5c746ba316c912e8c7fb473a30d1514e8c2ecc1a6531d186608296243a30947068a4fb46166a2ed18f0c8db461ad626d18f85820aa75a30a0b1568c30ac65a31e2b1168c34643db13cd186d2834ca59a30cf3068a4d34619e60d329268c5fc471a31f531468c7fb461a316c91068c34cc7ea30d1517a8c5a5c6ea30adb0b2349d461bb609669da8c7fb41a652b5184b38cd46132e23519b0087c727aa3089d16a8c239c6aa3089712a8c2f7472a3095314a8c29f416a5315184058854618023e51844e8b9463e3a36518b33899463cce3a5184b38a94615b632518f6d889461bb63c518bb38b146194e3451844b8914616a6385184a98a14614fa305185ee88146152a3f9184ca87a325f23080d0f8e4de461002279185f88ee461b022b9185848ce462c42239185e485a427b230dc506594b6461002359185f88964612c2399186b0832425323175318c8cce0443233b2105e14fa4645420c269748c5d4c6d231fd31348c256c75230a0b1548c7c6c1b053291864588a4615163c9185058b2463c16349184ad892461536389199c08868251230d1b1848c342c16b520918bf88fc463ea62f11863d8dc4619f627118b4b8bf8276230c251588c5b446623096d1188c7e247a230b1d1688c8a8416f535118b4b8944615b616669c88c2acc188529118f8b8c4463db60ca69088c5d4c7c230c0b1708ca844424136118ba9898463c963a119c108a846141632118481888461a062b009e08c227458230d3d1a08c22f416a52411845282b627023338112504a0462fe230118fa98804616da3fe186b68bf863e1237e1869989f861b623be185d287b2257c3080119f0cd00417e123e185f88f7862ea62de18b458d7863d1625e184c58e786171629e185058c7863c1621e186858fb863e162ee186058db863c9626e186158eb863c562ae185b58cb863ed622e1850d8f3863c362ce184ad8d3862e9624e18b158e386103628e1844d8c3862f9620e184cd8fd8667022f619b508dd86434227618b2e8ed861ba62b618ffb8cd862d3a236186698f58667422d6185848d5863f92256184008e5863ffe296193d08c5861b02216184708f98674c22e618fe68d9863bda266185da8f60274c337a11530c898464c3096518604898610023c618fff8b18618da346186c1891861512386186a08a1865c02306197d0881861b863fa18fac858625f431765048c4de86118609c293d0c3044774308c315d0c5b54554133a18f9288e862c223da184618b686138635a186e1896863db239a18bb28a6861a3231a1864c82462434308c31f904fa861a4a2ea18542877e26d4308011350c3204754308b712504aa86176a0af49950c23a43c3122a18f6d8799a79431edb05434b28615b634a1866d83102494317531c50cfc8451430d031850cac8441433b810fe94fc862ea62f2184e18dc861b86272184818ec8613e61fd29590c5d4c66430d0312e048c8610023d2185f88b4865842352186c089486182239218b488a486698231218fe482c22424317531f10c302c5c43090b1b10c5c2c4c430a0b1d10c342c54431f0b1910c326c44430b5b1e10c2c6c67812c2185f88d086718224219a6082c22704317531410c792c60430d4b1010c2d2c7f830a0b17e0c342c6f831f0b13e0c326c77830d1b15e0c5d6c6783338111e0c7f4c7b8309f316e0cee046b830dc312e0c2d0c12b939c18f358a7061a1631c184c5887062d363ec193608c3025d830bf11b60c7e7c161126c186728eb06122216909560c5fc465830a291160c78a43e113cc185f88b306648217529a60c2f24498316110b484e3063f9228c1847087a42618308c306e1483061b763f418bdd8bd0615b6374186ed89d062d2e3b4184b38ad066c02171c99a0c298c17b9234184008f50617e22d418ba98d5064482254186c08e506182229418b488c506179221418fe48f90619ca2e4185e18d9061b8626418f018e90616862a4184ae8c90617a60b089120c200478830bf11620c258468830d611220c2cdc708308b71420c2a446083095d1020c33947f030b4306e14be0617e237818ba989e0612121fd29dc0c27cc5703168305e14ce063de623818fa18370a7b0308c316c0c24442de935818f05823aa4b0315f11cc0c77c4530317b118c0c274418812181864d8fa0614161f6a9740c7e542e6936818f0582a6a4d030adb063d4ea0612ba2a8186c08ca06163622818f8585c2a790309890f8e4b20615b6348186ed8920619b638818bdd8a206188230818bd8857c241030c011f80c276c5e0317bb1b80c31044e030bb10af84ec0615b60cda9580c326c1385330185c288c0617fa09189e80c7b145a03088505724d4061802250184ed8e4062f7629018af88c4063be2210185d88f8063da20c409700c34e413313601980087d4a4c030c011d00c276c540308871900c5a1c44030c411e00c7ae458031ed105bc4d0061b02240185848e0061216280186858352a60030bf31000c7fcc1a65) (ReplayFast.packedGroup 6 0x2239856d8f0e63db62c399e088d0e62d2e24398fcb89f227073089d141cc7d4c6073176d101cc34cc7fb3169717ecc265c6fb30adb13ecc376c77b30c8715ecc5c5c67b308e711ecc2f747bb31663162c4b7662fe235d9844e897663ea639d986ae8a7663e2631d9916c8876616da3ed985c48bb662eda36d984b689b6613123ad986998ab6666b232d986ed8265a45b31f531e6ccad4459b31f1d1a6cc376c49b316671c6ccf54451b30adb186cc318c41b3169706994fd663c1e2f5985688dd663be227599f4c8ed6679420bba95acc2b6c2e8d3359860088d66113a3d5984ed8b5662c76355986c389566118e3959844b8a5667aa231598620885661aa63e598f3e8b9663ffa365984828996616aa3a598b3c87f0254b309bb192cc361c44b30c7106824f16618e21704962cc300468b317f1122cc227470b31f53142cc5db460b30989102cc23e47f33096917ccc7cf46f330c4113ccc794c773309db15ccc2c4c67330ddb11ccc265c1a653d9994cc8b66615b635998643896662cce39999e408fa62533316bb18ccc7a1c43330c710f024fa6618022e99844e8da66195226998f5482de27533173d0fe04aa662fe23299844e88a66190e3c998b338b2662e2e34998f8e8926616a6389984c48a2663e7a08f8984cc3004413317f11f8cc22745e330ca91b8cc2aa44e331ea91d8cc5d3c56330893198cc241446331e871e8cc361c5a330adb1a8cc376c4a330c871c8ccad445233098905bc4c4662ea621198f798ec827c330a0b046d4b86612a63619850287de24c330cd51d0cc34c454330b35190cc95c43ee1221985858292a783316d506c04b06611e60a1c9a0cc5b0c48330c271c0cc2f9c78d1281986ed8271a60330bed0699480662fe23fe986d68bfa65dd237e999b489fa62d863be986dd8afa62f7633e98fdd88fa610f63de990608b7a615b635e986ed897a62fb639e9841d8a7a62d2e31e995a8887a62bce3ee9854b8e3a25dd316c31b74c31ec4dd3097b1d74c2b6c55d3083b1974c599c45d31ee71e74c5c5c59d30b971a74c5c7449d31f1d1c74c300c62d128e98bf88c3a6135a20e98b5a8fda63d8e2f6986e38dda615b627698bed8eda618f62b698fdd8cda63be223698af88f5a615a23fa896b4c2ed411e935698efa895a619aa396993348370a52d30bb5067a4c5a63ea6216985a98f9a61aa62e698b598d9a62ee60d329334c326c74d30a0b1534c2dac64d31f6b1550489a614b608529e34c310c3ce92c6986008d1a62db6246985438e1a6188228698f608c1a62d820b789034c5db41a653fa984d887c225f5308011bd4c2fc44f530c9b1dd4c2a6c57530a0b19d4c782c47530c2b1ed4c78ac5b53171b1ad4c7b644b53093d1cd4c2d8453531e83068c4c6a617e221a98fe48faa617920b089754c36ec6d530adb0f4349aa6418215f09d54c2004555317531954c78ac45531e1b1e54c257459532b211a54c5c0c495331090f6c4e2a62ea628a984818c2a61a061ec29054c2ed413e93f298634824625e530d0b0be54dca6100227298fb88eca611e22b299384894a26653096d0f8448ca658620bc29e94c7d843d212d2985058d4a61b961e189294ce4241b0139298f8e8a4a66a220d329894c5c74425317ed0f844f8a62fe22e298fa98d8a62d4a26298f528e8a63e122a2986998c8a612f62229841d82e5a78530adb0b4b4b0a613061fd29a14c30841b01242986438e0a6150e2829856d8c0a63db62029863d8ff262d2e2fc98f238df2655823c0893e4c5ecc1a653bc984788af2619121e9099e4c20044793211106c04f72610022dc98f8a8d726112a25c984618e726122229c986e18c72643020af490e4c5ae41a093ec9866d8bb2613b636c9856d89b261bb63ac98b338ab26132e2b409964cd7c43fa522c98be582462799317531664c7f4c69931e131264c356c71931e0b0fcd4a3267d02168a9864c5e34419320891fa4c229c5e93268115604dd263e16099a93a4cf1c413353b498b9a8ad2668620bc299a4c7f443e1123498ba98f5263e862d4995908d52651221fd292a4c78ac72931e1b14a4cac843db1314985058326a429308011f24c2d045c9309411b24c23c44c9322b10f484e926147a2a49841e8c92618a622499b5882f0a789308011624c2fc4689317531224c8dc4709328711424c5cd460931e491024c35847f130a6b17c4c59ac6f131e6b13c4c25ac77130a0b15c4c782c67130d0b11c4c2c2c7b1309ab16c4c2a2c6b13098b12c4c2eac7313169b14c4c292c6313165b10c4c7a447d130dc31744c2f0c6d1308f11344c214c75130c891544c21cc651316411144c5b8479131e991644c2b9469130d451244c57e4711308d906524a2262db630898f6d87aea41132b511f84c5e345e130ddb05534dc2614160dca9384c2cc4761317310f094ac261002330986ea88c2612423d0984ae8b4263ee235098f0d894261416084a9c84c2d4452130d510bd14c42614420ad89084c7c247c130d151704cdd4418f536098bda879d24c131f091d04c31045413167b1904c376c13b522098f05859aa78133601068a4b02618aa09349a04c93c43c552409907887dc270131fd31404c5b8c12e5300984a482b9240130d811ff8c78c416112ff184de8214a6fe3175313f8c97c477e31ec315f8c26f467e3094311f8c214c7be31fd316f8c216c6be30a0b04ad497c62ea639f1864d8a7c62d3631f18505887c61a163ef184ad8bbc614b636f18fe989bc62dc608529d78c214c55e308730fe94cbc618a622f18fee8257279e30d0b1678c5a6c51e134f18505878aa49e30a0b1c78c326c51e308c31878c77d41b8520f185f88fdc62f922f7186e482c226ee317330fe949dc62e461fd29db8c342c1a352b71844e8cdc6197a2a7091b8c20a47ae317f516b8c7dc46ae3173512b8c292c72e30b0b04b54a5c6187e31718f5b885c617fe3e7184178b9c63cbe36718aff899c6141e3a719fd8835ba54e316bd0bd94c9c6133622718b488f1c63e160b8a9638c200468e3090b1238c5f2c70e3)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25d586998e756108629d595988c7561ab221d586a98fb563cd22ed5965085c5a6dab0c01136ac5fc475ab089d156ac5b0c65ab0bdd116acbe5479ab0ae7166ac2db469ab0b89126ac5db471ab083b146ac210c61ab1fdb106ac35647eab1e6906204bd56162637558f8989d5670722f949daac300456ab089d19aac32a446ab0aa91eaac7aa45aab2f251aaac376c4aab09471caac345452ab1f3918aac7a3c42ab2a551f2ac5c5c5cab0adb1b2ac7a1c4cab29991d2ac224c12092a558fa98c956132e2255902a8f15616262c5584498d1561a66245594cc8e15618c62855856d8c156190e1778902ac354c7f2b0afd1dd84be5618023795844e89e566cca3b9585ee8ae561bb63395857388e562ef63d95841d8b6563fb6359586208965617a239958f7087e22532b0c0118cac2274432b1f531f4ac5b0c5d2b3aa51b4acd9944d2b0ddb1d4ac22ec552b177b194ac7fec452b0b071e4ac5c1c592b09471a4ac249c492b09671c4ac265c512b0957184ac5c64412b0d151f8ac22e45e2b26e51b8ac2f744e2b17671d8ac7d9c562b0ae7198ac2b6c462b1edb1e8ac20ec5a2b0c3b1a8ac321c4a2b17171c8ac261c522b1fdb188ac3104422b0a411f0ac2f445c2b24151b0ac7e244c2b09e11d0ac7b04542b08f9190ac318c442b0d331e0ac2c4c582b0d531a0ac2bf457c924158bf88e056171228158b0e8c056707220158fe08ff9616262fe585798df9612a627e586ec8ef962cf2090495f2c300467cb1f5311f2c7e247bcb0b1d16f2ccc946bcb1ec112f2c5da473cb08f914f2c318c63cb1e6310f2c34cc7dcb0bed183c4bb96141636e58b4587a424dcb0c011d72c7c4c55cb1de91972cc59445cb17171e72c325c59cb0adb1a72c5f6c49cb0cdb1c72c5aec51cb1e871872c2c9c41cb16a71fb2c371c5ecb0c411bb2c5c144ecb0bd11db2c31c456cb3d6519b2c959446cb1ffd0f5a4f59612da2d658b0e8d5962c1a16cc92b2c5b0c72cb1f8914b2c278410193165844e885961aa63e65863e8b9963e2224f89b32c30044ccb089d1d32c7d4c54cb16c31932c276c44cb163b1e32c26ec58cb0d871a32c5c9c48cb09a71c32c239c50cb08971832cf54440cb0c411fd2c2f745f4b0c631bd2c798c4f4b0bd11dd2c7c4c574b160d19d2c354c474b1e7d1ed2c7ff45b4b09051ad2c5c144b4b16791cd2c31c4534b1fc118d2c5b34434b09e11f52c2fb45d4b080d1b52c34cc4d4b3c290f134ea9618022aa5844e8ca96155222a58b548f2963d522ca5856e8d296129e24a585b68e2962ffa28a59dd88c2963d1e20a599928fc961bb62f2584dd8dc961b0e27258f028ec96120a2b258449831c2664b1f531192c5b0c7a4b08bb1692c2c1c6a4b09671292c305c724b1f111492c2c74624b16391092c23cc15853e2586008b8962fe23625844e89896684a3a2585548a8963d523225984c888967eb23c258fc68b0962ce23d989a12c3004484b089d1c12c9614504b0b151812c2a54404b16951fe2c7a545f8b1fd71be2c5ddc4f8b0a4f1de2c327c578b0ddf19e2c7f7c478b175d1ee2c33745b8b17391ae2cb6144b8b17f514e24e71650322b5094e2c8b14638b0b5f10e2c2db47d8b2b511762c7c746d8b0ddb1362c799c758b08971562c7b6c658b38451a0c48b16618a3cc5844b8b3161bb634c584a3893161a2a38c58f9c8a3166f620dae9862c7d4c418b17fd1fa2cae145e8b0adb1ba2c5aec4e8b15fb1da2c7a1c568b169719a2ce114468b0d331ea2c2c4c5a8b0d531aa2ca9144a8b16b51ca2c271c528b0ddb18a2c251c428b09671f22c34545c8b171d1b22c7ce44c8b0bed1d22c7fa478b12a458b618c916180622459dd88f11613ce2c4586d78d1161bb624458f9c88742708b16c31422c318c608b176d1022c2d4c7f0b2b5117c2c376c6f0b09c713c2c279c770b16b506014ae162c8e3385868a88e163e7235849ec2c57f412b92d859474880626b0b3bb106d749616180239858bf88a6163ea631859c9c8861610663e8585898ba167972368585b689a1617123a8584b68aa1613123285978288a162cc63c8584a98b216553234858f8b8921615b638858f6d8a21619b6308585438821618823f0584b4823e25e0b0c011b82c22744e0b1f531d82c5b0c560b2ab91982c376c460b08bb1e82c7fec5a0b16071a82c2c1c4a0b17071c82c251c520b09671882c5f9c420b0d151f02c5c745c0b08431b02c78e44c0b0bed1d02c23cc540b1f111902ce3e4440b33f91e02c77c4580b0dbb1a02c2eec480b087b1c02c2b6c500b1edb1802c20ec400b0cdb1ffcc7a1c5ff30a3b1bfcc7d1c4ff30a971dfcc310457f3215904a94cfe6180223f9844e8f7e679f22df98f9c8d7e63e3225f986ac8e7e63cd229f986208c7e619b621f98b6d8fbe615b62ef98f6d8dbe62e2e26f98f5d8ebe6130e2af986a98cbe618e222f98f3e85c1279f316c3167cc5c6469f308b9127cc77a42c7138f986008a3e6113a30f985ee883e62ece3f798fb38bde615ce3779856d89de63db63b79841d8ade61b7633798b8b88de63d763d7984c38b5e63fb635798ef8895e61aa6397986208a5e618e23179857e885e614823e798b828b9e62ed236798b87899e62d3e30789d3cc200454f30bf1193cc302c44f3088b1e3cc792c58f30d811a3cc2c2448f31e311c3cc5f5450f30d1105904c1e61002207985f88fee611ee2fb9861b8dee63c9e27b986af8eee63c7e2bb98b1f8cee6105223b986c28f6e6185a2db98f0c8d6e61b9625b98fe58e6e6141629b985858c6e6181621b98f258fae614962eb986c08dae6161226b98f1887dc27573311905e14aae6113a32b9847388ae666b20bdc9e5cc227459732b511a5cc7c7449730ddb1c5cc599c517309bb185cc361c417308e71f9cc225c5e7335011b9cc2b6c4e7309531d9cc354c56731657199cc598c46730bdd1e9cc79f45a732b311a9cc5c144a730bed06384e4e63ea6293996ec8c4e67072213995a88f8e63e3a2e39916c8d8e61bb626398b338e8e63cce2a398b318c8e6112e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3ab104b84a37612a630dd86a98837618c63f5d857e8bd763ea6375d86c289d767f3a3b5d868a8ad762c8e335d8f2388d76128e3d5d85a38b57615b6355d8f6d895761bb6395d841d8a5762d76315d8f43885762d2e3e5d85bd8b97616ce365d869989976163a3a5d85f68a97618e2325d952c8897610523c5d8b828b1763cf2345d8bb4891763f12385d8f0c8a1763ec2305d8be58817659621e909fcec2fc45f3b1f391bcec36bc4f3b36111dcec2c24573b0b1119cec7c94473b34c11ecec230c5b3b3ad10b454d67617e2259d8fa98e6762d86299d85688c6763be2219d86dd8fa7617762e9d8bdd8da763f76269d843d8ea7615b62a9d8f6d8ca761bb6229d8bed8f27610762c9d8afd8d2762ff6249d8f438e2762d2e289d859d8c27616f6209d85038fc76150e2f1d85f38dc763f2e271d84a38ec762bce2b1d854b8cc761a2a231d96f68f4763e722d1d86d78d4763e32251d8ff48e47657da291d86998c4761626211d84a98f8761aa62e1d84828d8762e0a261d857e8e87618062a1d8b3c8c8762c62221d8fd88f0766c222c1d8ffa8d07619be241d85848e0766352281d84218c0761622201d8f928ffb613da2fed86ac8dfb6169227ed8fb08efb65c1a1f4a95f6c318c67db176d11f6c5ecc7bdb0c59047c4b7b63ea635ed8b61897b64dda39ed85898a7b61a6631ed8631887b62eda3eed8bd98bbb63f1236ed853a8290a4ddb16c31d76c354c55db2ced1976c7e2445db17e11e76c7fd418052ced85b682d7a69db17f11276c227471db1f531476c5b0c61db3e751076c94b47edb0b6d17b6c2e246edb176d13b6c25b476db098915b6c587466db272d11b6cfdd47adb2ab916b6c376c6adb1ffb12b6c581c72db170714b6c251c62db092710b6c5f9c7cdb09971736c255c6cdb0d151336c210c74db0d331536c2bcc64db3cad1136cbeb478db1df11636c36ec68db087b1236c2b6c70db083b1436c5d9c60db0a971036c2f747f5b2b3106a94beb6113a37ad8b6189eb611723bad86618aeb61bb233ad840688eb617ba3dad8bb38b6b63ece35ad8673896b615b639ad8f6d8a6b62fb631ad8b8b886b63d763ead84c38bab63d4e36ad8f9389ab61aa63aad8b828aab62c1a32ad845a88ab62d9a0c709e56c3004595b089d1a56c7ce4495b1f191c56c9f54515b0d591856c2f74415b1e691f96c2b9c5e5b0c411b96c20ec3fb5272d86008ecb6113a2b2d85548ccb63d52232d9fac8f4b67d322d2d8b388d4b65caa0c869296c3004725b089d1496c9f34625b0d291096c2aa47c5b16a91716c7aa46c5b08d71316c5edc745b0c4f1516c593c645b09cf1116c7f3c785b0add1616cfd64685b16711216cbc94705b0ddb1416c5c1c605b09471016c34547f9b3b5517e6c5b0c6f9b3325045c49f3618023bcd844e8af363ea633cd91a688f362e2e3dcd8f8b8b736112e35cd9e5a8973615b639cd8f6d8a7361bb631cd866d887362e763ecd8bfd8bb36120e36cd8bb389b362d2e3acd85bd8ab36150e32cd8b8388b36128e3ccd84b38b336188234cd85ee893361a2a38cd858e8a33617a230cd8fc4883363d823f4d847c8bd3618c6374d869989d3611e63b4d8f888f3e2569b080d19a6c376c124d234d86008f536113a2d4d8fa98d5367aea254d86318e5363cc6294d9fba8c5361aa6214d857e8f93667ea2e4d86ed8d9362ef6264d84938e93612ce2a4d84cb8c936163a224d86998f13617da2c4d93068d13617ba244d8bb38e1363ece284d85738c13615b6204d8f6d8fe3610762f8d86dd8de363d76278d84c38ee36158e2b8d8fed8ce362c6a238d86208f63614822d8d85e88d63677ea258d8fc48e6363be2298d8ffa8c636196a218d8fb08fa3618e22e8d8b828da362ed2268d8f278ea362d3e228c9546c2f2c651b1e0b0b1548a36711a3c8d983c8343a591b1e191a46c7f4c491b35f106e54e2362ea6288d91868c236521a208d84818fc361a062f0d859b8dc363bee270d8f878ec362f7e2b0d84e18cc3662923a789186c22dc7a1b1ff71686c223c6a1b087f1286ce9e4721b082917724a43611ee310d861b88436416a170e9f06cc5243c952e0d85488d8361416168a9306c3004741b089d1506c7ff4641b1e7d1106cefd4781b0c411606c336c681b16db1206c2b6c701b1edb1406c36ec601b1ebb1006c261c7feb090517fac5c146feb1e7913fac77c418e13bf58b618afd617a2396499fac300447eb089d1efac7d4c5beb09db1afac26ec4beb0d871cfac5c9c53eb09a718fac239c43eb35011f7ac31045deb160d1b7ac2f744deb0bd11d7ac7ff455eb1e7d197ac59f445eb17051e7ac31c459eb16cd1a7ac2fb449eb0d331c7ac5a5c51eb0adb187ac35ec41eb1e2712b24fdd6113a2f758fa98ddd6162627758f898edd61a662b7585ee8cdd6132e237586ed8239a7aeb3d5116bac254c6aeb0ddb12bac2c4c72eb089314bac299c62eb096710bac287416393e75844e8b9d61aba36758fae899d62cc63a759e3a8a9d612a632758589889d670722fb49e3ac300458eb17171a3ac7c5c48eb0adb1c3ac7b6c50eb0cdb183ac2a1c40eb0c411fdac2f447e092fb586008ded6113a27b58fa98eed616a62bb59e088ced63e7a23b5975a8f6d618822db585e88d6d611f225b586438e6d62d0e29b5856d8c6d61bb621b58b4b8fad610ae27c8975ac7d4c6d6b0cdb135ac276c756b0adb155ac376c656b1797115ac265c4f913cb586008b2d62e2e34b58f8b892d615b638b58f6d8a2d619b630b585bd8d652416b0c011f9ac22745e6b1f531b9aca6544e6b3b551d9acd994566b0ddb199ac5dec466b1ffb1e9ac581c5a6b09471a9ac259c4a6b17e71c9ac265c526b0957189ac3454426b1f391f1ac7c645c6b2f551b1acdb544c6b27d51d1ac2c74546b2595191ac3104446b0cdb1e1ac5b6c586b0adb1a1ac7b6c486b17171c1ac7aec506b0987181ac254c406b0d531feac318c5fab1e7d1beacd4e41a6527d586008ef562fe22bd58fa98cf562d8623d585b68f75617122dd58bb68d7562c3a) (ReplayFast.packedGroup 6 0xd0b1bc9c7c2c4f270c0b1dc9c5f2c57270b8b19c9c3604472709191ec9c79043d212d9386818270a6b270ba912c9c33847327305d048c4a64e113a31938fed8864e6a263e93841d8ba4e100636938ffe89a4e15ce0bdc9d49c5c5455271f151949c5ff4452717f51e49cbb441a692c93843985fe2692726131249c5d4c712708231449c288c17f1309386b482de241270dad1f89c5fc45e270cdb1b89c276c4e270adb1d89c376c56270dbb1989c59ec46272b511e89c77c45a2709890f844d44e19b6251384ed8e44e7d922913856d8c44e1bb621138b8b8f84e132e2e1398b48ad426c270b6d06af4984e5a520aaa9d09c200454270ae91909c5ba444270d811e09c302c5827170b1a09c282c48271f0b1c09c372c50270b1b1809c8e8c55c5201385558ff8e2d562fe385058df8e3c1627e386e58ef8e12362be391d18786267c70c0b11f1c242c7bc70a0b16f1c342c6bc7084b12f1c352c481139e38f0c8a78e6e1231e386958878e15563ee3865c877e25dc71f091b71c2fb440d126e38f3885fe275c72c6304004ab8e78c609189971c360445c70ae90f0c4f38e2fe22ce395a88d38e3e3a24e386ed8e38e2cce28e38f338c38e110e20e3856d8fd8e3db62f638f5c8dd8e18f6276385bd8ed8e58d22b638f848cd8e17a21f8891b1c282c7ac70ae11b724b58e191216e09ab1c34841b01256384788e58e44321fca94b1c58b462c7092d045f4858e113a3e638f568b98e3e3a36638b8e8998e62d23a638ffe8a98e10060bdc9931c36b444c71ed10ef84f18e2f52095c9631c302c68c73aa906c04918e3c96386386a58a18e1416306386858818e1b963fa384858be8e3c3237a3840089e8e19d23ba399508ae8e12ba33a39f948360247471efd1ec24f68e1636095c96d1c5d4c6b471e1b12d1c346c73470a0b14d1c342c63470c9b10d1c2d6c7d4733811751cb0a4532136a385d4836024d4717950b9a4ea8e4a862aa3988c8ca8e2e6a22a3859a8f28e17862ca3841e8d50a6947084b1251cbac44a8538a398518a28e14220d809851c200441471fff1f91c25045e4716411b91c29b43e1927238fee82f0a7647099f1591cb88c3d3d3323859b88c8e146e3d238b1b8b48e5b2235238b458948e1316392385058a48e1a1631238f0d8848e3cd63e2392a188d0a5c4708011b11c5cd44c470b351d11c8d0c544717951911c27545501222385f88f08e18162c238f258d08e3c36242384ad8e08e16122823988c8c08e4b86202384c58ff0e17162fc390218df0e1a1627c38f858ef0e3cd62bc384cd8cf0e2e6a23c3859a8f70e1b862dc3841e8d70e1b7a095c92e1c200473870bf114e1caac463871e9110e1c20447d871e491761c36046d8709411361c5904758717351561c95c41ae132c38bca83602458717fd1e61cd844598721111a61c270c4987274911904e30e141628c385858c30e3c3620c384b588d0a7e873bb117a1cd7f44a8537438b4889d0e3d223b439a608ad0e1822334386708af82468717351ea1c2cd45a870b951aa1c7b5412b9254384fe8e50e2dfa095c94a1c20441611314384008850e2e523e438f948b90e169e3643866a8990e11863a4384888a90e166a32438b6c8890e69e20a6a9e21c58dc58872d911a21c335463612443867b8e10e146e28439dd885eba608708c30f574810e2d163f8385c58be0e141637838f8589e0e12b63b8384cd8eae257070c630bd94ce0e2f6a0d7491c1cf8947b0715f516c1c2ce46b070c0112c1c2274730734ed14c1c2c546307169510c1c26547d070ddd1741c7f5c6d0717771341c293c75070c9f1541c377c65071fdf1141c5e047907175d1641c33746907359d1241c2c3c710723bd1441ce9f461070d151041cb3b46e053f03988c8bc0e6be20a6a9b81cf80c4e0708931d81c337c56070bf11981c36144607162d1e81c5ff45a0708291a81c33544a0726191c81c2cd452070b091881c29ac42070a0b0f254f80e4dfa2e0386a98d80e2e2e2603844b8e80e15b62a0386ed8c80e2ff622038b838f00e2e322c0386c28d00e2ffa240385f88e00e2d862803845c8c00e1052200399928fff62ed22ffd8f0c8dff61b9627fd8be58eff614162bfd86858cff63c9623fd84c58f7f616122dfd8f0885a426bfb1e1b12fec346c73fb0b1b14fec282c63fb0d0b10fec7c2c7dfb168b177ec352c6dfb170b119049bf615fa3afd8fa98abf62d8632fd86c288bf6777a3cfd86018b3f63dce34fd84f3893f62bce38fd856d8a3f61bb630fd8bed883f62d2e3f7d84b38bdf6192e377d858e89df612a63b7d86318adf63cc6337d869988df63ebe3d7d85f68b5f6125a357d866f895f62d76397d8f438a5f618e2317d8b82885f62ed23e7d8f0c8b9f61056367d8f85899f61ad627b09d3ec5b0c54fb1647193ec251c44fb0b471e3ec2b6c58fb0ddb1a3ec20ec48fb08671c3ec279c50fb0897183ec2d9c40fb2ced1fdec2c745f7b2bbd1bdec354c4f7b0c031ddec7fd416bd2bbd85898cef611260a1c91dec7d4c7b7b089916dec8af46b7b0b1312dec224c737b38c514dec3454637b164710dec2d1c7d7b0adb175ec20ec6d7b0867135ec5a5c757b0b67155ec34cc657b176d10ba48af62fe23cbd921e8b2f616da34bd85c4892f62eda38bd8b0e8a2f6427a30bd8b61882f61a2a3f3d8b238bcf63c8e373d84a389cf615b63b3d8f6d8acf61bb6333d8b5388cf6140e3d3d85f38b4f6112e353d8b66894f61086393d84a98a4f654b2313d8b3c82d62427b1f391f1ecd0f45c7b0d531b1ec5c5c4c7b0adb1d1ec5aec547b15fb191ec7a1c447b16a71e1ec7fa4587b16cd1e2c4d0f615fa3f9c921ec7d4c707b28dd141ec5c5c607b1f17101ec225c7fbb0adb17eec7b6c6fbb0ddb13eec5aec77bb15fb15eec7a1c67bb169711eec2a1c7bbb1f9716eec251c6bbb096712eec345473bb0b1d14eec7ce463bb0daf10eec7fa47dbb0d85176ec20a46dbb1705136ec58c475bb0c71156ec2fb465bb0d33116ec244479bb2bed166ec5a4469bb1651126ec262c71bb)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d1b8ba98b46e3c96351b85a58946e1416391b8f858a46e1936311b8bad8846e17863e1b99c08b86e1506361b8fe98986e13063a1b85478a86e3c9e321b85f08256244370c011e0dc57c458371df11a0dc7ac47c01241b8b648cfaa70370cc5140dc5f1460373f6b05474806e1b623feb84d88bfae169e37eb85c789fae7c963beb8bf18afae71621ff899f5c5fc447d71f531ef5c7d245bd70ba51af5c57c44bd70dbb1cf5c5eec53d70adb18f5c376c43d716971f75c259c5dd70d331b75c79b4163926eb85f88ebae2ea62aeb84c18cbae3fa622eb84ad8f3ae2eb62ceb85058d3ae3e1624eb85158e3ae169628eb85848c3ae15c220eb84e2826627ed70bf117b5c326c6ed70a9b13b5c282c76d71e0b15b5c792c66d7162b11b5c2c247ad70ae117004b5ae4ad6356b85c289eaa4ad717531cb5c370c52d70b8518b5ce9ac42d70c531f35c214c5cd71f231b35c21cc5919266b96948256a74d7165b1535c2c2c64d71fcb050c489ae2ea63c6b8be98b1ae166e346b8efb891ae7152386b855f8a1ae2d36306b90d5881ae1a163fab8bca8beae3cd617349bd5c7a7c488527ab8b4d8eeae49562bab86858ceae3dc6226891d5c26f412b93dab84008b6ae10b635ab852d896ae2cb639ab85058a6ae1a1631ab85858af2a435708011f55c326c5d57169b1b55c266c4d570a0b1d55c342c55571f0b1955c302c45571e4b1e55c79ac59570b8b16e54d2ae3e7a0bdc9255c5d4c71570c9b1455c5a6c61570a0b1055c342c7e57095b1795c296c6e5726b10fe949cae7456095a9d95c28842d212b2b8b4d8ccae1a16232b8f358b88a7a5731a90b484b4ae19aa2d8a9a95c31044a571eb11c95c5c443d91292b9b258c4ae10a6212b86298f8ae1bc62e2b86518d8ae12ba262b8f0d8e8ae14162a2b85358b88a6457089d1115c26c478570d051615c781468571f7d0b49490ae10b6382b852d8a0ae2cb6302b8505880ae1a163fcb85858bf2e3c3637cb84ad89f2e2d363bcb84b58ea8a57970c0b19e5c792c4797098b1ee5c25ac5b970d811ae5cc6a44b970b351ce5c58842d2129cb8ba98c72e3f8621cb84118fb2e2d3a2ecb8f378db2e172626cb8bfa8eb2e10b62acb852d8cb2e141622cb86858f32e18162ccb8f258d32e3c3624cb84c58e32e2d3623409465c200461970bf11065c2ca47e9708a917a5c2edc6e971f8f13a5c263c76970d4f15a5c2614669716a311a5c314c7a97085b16a5c316c6a970a0b12a5c782c72971e4b14a5c7cac62970b0910a5c5d4410f13e4b85428b92e2fc608529b25c216c4c9738c30b2d4e92e78222a4b86718f54264971e2d12214892e2fe23c4b97e88b12e1bb6344b8bdd8912e2be2384b84648a12e3e92304b8b8e8812e1a2a3f8b85b38be2e10760b469bc5c7d241a29278b85c28ee2e2d0a0bee95c5c227467170db511c5c962c7b170d3d05ee4b62e126a358b9e78879aa4b17089d1cc5c5ad45317167d06da4c62e2fe2218b866d8fa2e13b62e8b856d8da2e1bb6268b86dd8ea2e2cce2a8b8b3d8ca2e3be2228b968987c7279170abd04214b22e3be2348b9d988ad4249171f531c45c31ec51170a7b1845c2b6c41171edb1f85c591c5e1716671b85c291c4e170d151d85c5c7456170cf30bd24cc2e2fe2230b8fa98f42e13b62d0b9f648d42e1bb6250b85f68e42e2cf6290b84cb8c42e56a2210b903487c227c1708531705c216c6c170a0b1305c34ac74170aab1505c32e417f1320b8ba98882e3f863c0b84118b02e17fe340b858f8902e2be6380b85fe8a02e170a300b86928802e3ed23ff38bc98bfce716224929bf9c77f4776127f39009877e277e70c0115f9c5fc467e7089d11f9c7d4c7be716c316f9c36b46be7209312f9c310473e7326314f9c7b4463e73ce310f9c36ec7de70bbb1779c5eec6de7087b1379c830475e70adb1579c7b6c65e70ddb1179c20ec79e7173b1679c31ec69e717fb1279c241c71e71f071479c5d9c61e716971079c2a1c7ee7170717b9c251c6ee70a9713b9c7c2476e7171915b9c7ae466e7316911b9c7de47ae70d1516b9c5db46ae7166312b9c22e472e70d3314b9c2f7462e708f310b9c79f47ce71f110b1c4b9ce3d720b789b39c36ec4ce717bb1d39c21ec54e70adb1939c376c44e7083b1e39c5d9c58e716971a39c259c48e70a9710b14e1ce100228738bfe8c1ce6b2620739d598fece3d222fb38b488dece15c227b390d98eece14162bb386e58cece3c3223b385748f6ce1b022db391698d6ce2c1625b384988e6ce164a29b38f058c6ce2d5617f890d9c20047d670bf11759c302c6d671e4b1359ca50c1b013ab384008aace2d1632b384c588ace14163cb386858b2ce181634b38be58cb8a496725431dd84e2ce100228b386058c2ce3c3620b386c08fcce47462f3386088dcce58e22733965885a427667168b1599c262c66670a0b1199c342c7a671e1b1699c5f2c6a6723a31299cd64c72673a130f0c4a4ce2d16313384c5884ce17163e3385058b8ce1a1636338f85898ce3c363a3384ad8a8ce2f96323384cd888ce62323c3391d18b0ce123234339021890ce1b8638338f0c8a0ce187a303385de82572406717250fe94ff4e3d8e2fd384e38df4e1b8e27d3856d8ef4e1bb62bd38bed8cf4e2ece23d38b4b8f74e12ce2dd3864b8858a6ba7093112e9c2c943bf139d38bfe834d253a70d8118e9c28442d2121d38f258fb4e1a962ed385058db4e1a1626d386e58eb4e1a362ad391d18246265a7098306cc48b4e10023cd386c08b34e57c234d391b18302a49a708011c69c2fc451a738c11869c322441a70d811fa9c2cc412e12f538f488dd4e15c2374293a9c2d6c62313b5395788370a56a7095d19a9c20f41a69235385de8370a7aa73a9304004b54e1816355384858954e2e16395385058a54e1a1631538f858854e1b963e53864d8b94e16b63653858d8994e12323a53988c8a94e12ba3253861e82f0a44a708011e29c5d4c58a7085d1a29c240c48a70d031c29c270c50a70c9b1829c5a6c40a7099b1fc9c282c5f27) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x30e785f88839e2ea63f67849a8bd9e14d63767850589d9e3c963b6784f58ad9e12b63367858488d9e3fa63d6786588b59e10261e4c9ab3ce96c4acf3f03049a4e59e6292095a94b3c200462cf15f310b3c2f0c7ccf0c9b1733c2a6c6ccf169b1333c282c74cf1e0b1533c342c64cf0c2b1133c786c78cf162b1633c79ac68cf0a5b1233cd69c70cf0c531433c214c60cf163d1033cde9c7f4f171517d3c7c54126937a784ae89e9e2f7a23289dd3c256c574f0a0b19d3c29ac166923a797138370a7b4f15f316d3c92ac178535a784008969e17e239a78fcc8a69e1b3231a784b082c62434f2d271f934fa9e76e2095c9753c22746d4f1e7d040c49a9e2e323aa784838aa9e3fce25069953c7b6c2db522a786718254a794f1f531653c3694694f0b731253c5dcc714f1fd91453c5c74614f251104834829e498e09b69f93ca81c5e4f17531b93c256c4e4f3dc71d93c7f4c564f0a5b1993c5d0c464f0d0b1a834f49e2c4a23869693c5d4c6a4f2e271293c2a8c724f0c531493c216c624f0a0b1093c256c7c4f17430fe94b89e2ea6362792138989e3fa63a2784ad8a89e16b6322785058889e1a163c27842d8b09e1a36342791d58214a484f17531c13c250c504f08731813c2574404f3ac704294ff1e10d2091897e3c7ea41b0137c78ba989f1e3c563bc784ad8af1e3fa633c78fa188f1e114a1ed89ee3c5d4c5b8f1e1b1ae3c256c4a8d25c784008e71e17e229c786c88c71e2f221fb890e3c314c7d8f379b0fdc4bb1e2ece36c7856d87b9a4d8f098504294eb1e49621e1a9563c2fc4658f17531163c2d1415713cc785f88b31e189230089a63c958c123124c784008e31e17e228c786c88c31e17220b709063c282c7e8f0dcb19804bd1e2e3a37478f8e89d1e2fda2ee29da3c5d4c568f1e1b19a3c256c708d234784008f51e17e22d4786c88d51e2f220bb892a3ca11c3fa539478ba98a51e1b9631478fe58851e14163e4785858b91e12b636478b2d8991e18a63a4796238214a548f0b39050c4c91e3ea622478b4b8f11e2cae34069623c228c61f5344799858911e2fda3ec89c23c9dc412b9284786298c11e10a6204785518fe1e2dc6095c97c3c282c6f0f1e0b13c3cda1c770f1f2b15c3c5b14670f1e5105dc48e1e2eda17b29ec3c376c690d2d878ba98d61e19362587842d8e61e18a6298784298c61e1646218784398fa1e2f662e87854187b0a6d0f0bf11343c792c750f0aab1543cd74c161132878fa988a1e128e3c8784cb8b21e400e0d149a43c221c490f0d871c43c5ae41209288786998c21e174a0d149043cff442c8d3f078ba98bc1e3c96370785a589c1e14163b078f858ac1e19363307842d88c1e2eb63d079d788370a5a0f37fb0ba94d41e2d360dc29283c30e4720f17d91483c2df41585310786a48841e3ce626ea9f03c21cc1b852e078ba98d81e3c56260784ad8fa6a740f095b1503cc5241b853207853e82f72440f399b04ad4f01e14162c078b4585a42680f0af306994901e3dc61fd29c03c2ce4500f0bf518fd4c01e1b8a32d29003c28941a653ffb9acd8bfee7db63b7a9bfdc326c4ff7085b1dfdc2f0c57f7173306294cfee132e23fb90348ad427bf70bf116fdc24946bf716e512fdcca6c73f73d1b05844a7ee2f120d1498fdc286443f717531f7dc372c5df717cb1b7dc7f2c4df70a0b1d7dc342c55f70b0b197dc256c45f7169b1e7dc596c59f70dc31a7dc2f0c49f70c531c7dc214c51f708731bb84c3ee13c61fd2907dc5fc47ef71f5317bdc5e246ef7162513bdcc06416393b7b8bf88adee2ea6337b8fa988dee170a3d7b949d8b5ee131e357b972d895ee4176397b8af88a5ee1b76317b85dd885ee2f763e7b856d8b9ee3db6367b86ed899ee18f63a7b8f838a9ee3d0e327b848b889ee2d2e3c7b8bc38b1ee128e347b84b3891ee3e12387b8b5c8a1ee1092307b84d2881ee51963fbb868a8beee437637bb85a789eee2fda3bbb858e8aeee3cda33bb869988eee3c4a3dbb8fd98b6ee113235bb8fe9896ee12b639bb85058a6ee193631bb974882f0a437717531f5dc7e345d7722bb1b5dc2e3c4d770d051d5dcc8ac55770ae3195dc7ecc47e122bb8ba98f2ee2fc62cbb9f258d2ee10b624bb85058e2ee155628bb84ad8c2ee40660bf8905dc30047e7717f1179dc58c46e772cdb139dc806c76771f09159dc31ec6677167b119dc2b6c7a770ddb169dc36ec6a7709db129dc77c47277315b06204a4ee1802313b8bf8884ee48763e3b8b188b8ee59b6363b900d898ee3e123a3b863d8a8ee2cf6323b856d888ee1bb63c3b86dd8b0ee13b6343b9f00877c2487717f11c1dc7d4c507715f1181dc36ec407717bb1fedc2b6c5fb70ddb1bedc31ec4fb716971dedc251c57b71f0919edc212447b709a51eedc34545bb717c51aedc20944bb70a8f1cedc34cc53b71fb318edce06c43b726eb05e14fb6e3e5a2edb85568db6e169e26db96b58353a75b71651156dc2b4465b7098f116dc261440b53cdb86688310259b70bb111ad4d36e180224db8fa98e36e3e5a28db99858c36e188220db86688fd6e3be22f5b96458dd6e1b76275b90608ed6e2eda2b5b856d8cd6e17da20d891adc2e3c7ab717b116adc2a146ab7395b05a74956e2f8a0d149cadc58c452b70bb11bf54c56e2ca2215b84e88f96e40b60d4e972dc228c6cb7299b132dcde6c18a53a5b8ba98a96e19aa325b849a8896e14d63c5b8f358b16e1416345b86858916e12b6385b8b4d8a16e3fa6305b8ba18370a40b716a31fcdc314c5f3708791bcdc316c4f371e0b0f954ee6e18022b9b84d08ce6e15420a3891cdc342c7b3708b316cdc2eac15c9359b8b478966e17ea2e9a9ccdc282c2e55299b84c28c66e1146219b8f6285ee27d372a9b0fe94ba6e6182369b8b4d89a6e1a163a9b8be588c6a55371f4312084ca6e2ea6229b8b088f26e17922c9b866c8d26e3c56249b84958e26e1416289b8f058c26e1916209b8b458fc6e19362f1b86ad8dc6e1522271b85e18ec6e67022b1b8fe98cc6e130616e0918dc2e141431) (ReplayFast.packedGroup 6 0x1f531137c7c2478df318b1637c31ec68df0a7b1237c59ec70df097b1437c2b6c60df1edb1037c376c7f5f083b17d7c36ec6f5f166713d7c341c775f0b9715d7c57c4675f1df111d7c7c747b5f171d16d7c27446b5f1e6d12d7c3104735f314f14d7c2684635f0aa110d7c9abc7d5f0d331757c36946d5f08f31dcd49abe113a3aaf8fa98aabe110632af8641820e2455f0c011e57c5fc4595f16c31a57c9fdc495f0dd11c57c2744515f3fcf1857cabdc415f1f091f97c31ec5e5f0a7b1b97c59ec4e5f0adb1d97c7b6c565f0ddb1997c36ec465f1e271e97c599c5a5f0c671a97c276c4a5f15f11c97cc53c525f0da51897c2a94425f262f1f17c31045c5f17b11b17c28747e1d262f84008e8be185e2a2f86c78c8be2f1e222f8af98f0be130a2c2f9ca38d0be1232242f8f0c8e0be3f52282f8b748c0be15d2202f96a9836027f9f0c0117e7c5fc46f9f089d13e7cc93c779f1f0915e7c31ec679f0a7b11e7c59ec7b9f1e7b16e7c25ec6b9f0adb12e7c7b6c739f0ddb14e7c5f6c639f083b10e7c36ec7d9f16471767c789c6d9f16671367c7cec759f0d071567c276c659f08071167c2e5c799f15f11667c3454699f314f1267cfd3c719f0aa91467c5aa4619f1f811067c7c442fb13f4f86008bd3e113a374f8fa989d3e2d863b4f86208ad3e7736334f84d088d3e15423d4f84418b53e2fb2354f8b8c8953e144a394f86998a53e11e63f0e98a7c3004429f29711f27c7a3c5c9f15f31b27c82044c9f0c411d27c5abc549f17b118c74c93e431e224f94b88f13e3d1e2c4f8af98d13e60ae244f86ed8e13e124e284f84b38c13e4b1e204f8af88fe3e1b762f8f856d8de3e3e0e278f8f438ee3e122e2b8f8b5c8ce3e6b1e238f8ff68f63e2fda2d8f99158a63a6b1f16c31f874963e1362398f86d88a63e2d5e318f900787eba431f089d1f47c7d4c5d1f16c31b47cf43c4d1f30571d47c376c551f1ffb1947c2c1c451f09271e47c259c591f0c171a47cc23c491f08831c47c320c511f34171f874c23e2d86208f97878fc3e71ee0b1c9787c5fc46e1f089d1387c5b0c761f1fed1587c2b24661f32871187c5c644a0d3d0f86008b43e2fe2350f844e8943e1552390f8b548a43e185e310f8af98843e481e3e0f8af88b83e7fee360f86dd8983e2f763a0f8b368a83e15b6320f86ed8883e120e3c0f84b38b03e2fb2340f856482c72481f09b11c07c36c4501f178f1807c5d3c401f242b1f254ffde2d862ff78af88dfde569a17ba93fbc5fc477ef1df115fbc36ec67ef0bbb11fbc5eec7bef0adb16fbc7b6c6bef0ddb12fbc31ec73ef090714fbc2c9c63ef169710fbc329c7def0947177bc249c6def0967137bc7c2475ef2cf7157bc5fc465ef16c9117bccfac79ef09a50b374b3de2d8634f7868a893de51ee38f78b368203251ef089d187bc7d4c41ef0b1d1fbbc7fb45eef17ed1bbbc78344eef0d8d1dbbc7acc56ef0d3319bbc220c46ef0c831a0b4f5de18022d778bf88d5de113a25778fa98e5de2d8629778b848c5de12da21778b688f9de3be22e7786dd8d9de177626778bdd8e9de3f762a77856d8c9de3db6227786ed8f1de2fb62c77866d8d1de3c7624778b9d8e1de120e28778f838c1de3d0e207786238fede164e2fb78bb38dede2dce27b78b4b8eede16f62bb78f7d8cede150e23b78fa38f6de194e2db78b0b8d6de128e25b784938e6de12ce29b78af38c6de163a21b78f8e8fade666e2eb79a9b8dade3dba26b784418eade19062ab785ae8cade186622b78b378f2de101a2cb7945b8d2de187224b78fec8e2de2d421f10945bc5b94616f0aa5105bc7e247e6f2565179bc7ae46e6f0be1139bc21d4766f178d159bcc24c3ec53337844e88cde3ea63d378b118b4de12460d8c9a9bc7d4c4a6f16c31c9bc875c526f1e0d189bc2d34426f0bed1f1bc35345c6f174d1b1bc83ec4c6f25651d1bc34cc546f1f89191bc3454446f080d1e1bc2ccc586f08751a1bc5e34486f09631c1bc2d8c506f37d7181bc30bc406f0d8f1febc57cc5faf0b8510d34df5e180227d7844e8ef5e2d862bd786208cf5e17ba23d78b5c8f75e14062dd79ceb8d75e2f4a25d78bf482c1273af0be914ebc5e8463af0bd9067e4875e18023ed7844e8bb5e1b1a36d784c689b5e2d7a3ad79e6b8ab5e3f1232d784e088b5e10ea17549e6bc7d4c59af1eb31a6bc7f143ec524d786e18e35e2ea628d78ba18c35e1a8620d78fe98fd5e7702095c97abc5ba412b937578bf889d5e60ae3b578f848ad5e18f6335784bd88d5e15b63d57841d8b55e2cce355785cb8955e3e3a39578b8e8a55e59ce1f5298abc27e415c921578b368f95e1aaa098c972bc5ec414393657844e8995e772e1f529d2bc5fc454af1717192bcce5c7fa12257844e8f15e3ea62c5785a98d15e12a62457853e8e15e3c4628578bb98264a60af0c01102bc276c7f2f17bb17cbc57c46f2f1df113cbc7ac463013b978b118ae5e3c46095299cbc5fc4472f08971ecbc2a5c5b2f0ddb1acbc20ec4b2f09671ccbc21ec532f171d18cbc23242be1219786008fa5e2fe22e97844e8da5e3ea6269797e88ea5e1bb62a97855d8ca5e2f76229785fd8f25e3c2e2c97844b8d25e749624978af88e25e3be228978f588c25e1192209784d88fc5e2e922f1785188dc5e2e3a271786e08ec5e2cce2b178f338cc5e15b623178f6d8f45e2ff62d1784838d45e2d2e251785038e45e1a6629178f2c8c45e3e322117930b8f85e12a62e1786a98d85e167a0ce2930bc7d4c742f0913150bc2dcc642f0819051c4885e10023c1786408b05e150233229a0bc5fc4482f16ed1c0bc5fb4502f0ac9180bc7efc402f0c391ff3c33545fcf166f1bf3c92cc4fcf08c31df3c244457cf091b19f3cd6043de923e784c98254a7bcf17f116f3c301c6bcf0a0712f3c2b6c73cf1edb14f3c31ec63cf0bbb10f3c791c7dcf1f091773cde2c2be136e79e40877c24dcf17f11d73c5a2455cf0b891973c77c445cf1f1d1e73c9d442f752ce78f368d39e2d1a24e786998e39e2ee609529473c33546acd))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5541ad8099506cd0245418af99e506d2824b00aca0c2c9416116941a2809250690827141b7c094506b482614184ae905063c367e4185059790614d66e41864d939061b367641842d95906166a664186e191906e2027a41866a94602b48317533520d710494837c013920c370ca4830b353120c2a6c8483169b3e20c5ef4d4015c418ba99b1061b7a4c4184de9d10612865441859a991063fa6444184b59e1062e66584185859a1062cb60b92a420c256ce0830b5b2820c282cc0830d0b2020c29acff030c9b2fc0c346c67856f818ba993e06a7027781859a95e0614d6678184b591e06f8027b81850596e0616166b818f0d92e062cb67381b74082572a703080131c0dd60487030dd53ec0c36f4bb037c0136c0d5c049b0332c30b9a5d60612ba55818f0d996061416458185359e60619365981842d9a6065c46498186e19c606bd0251818ba99860611a6418196839fa06150a39feaf40c2e145c4d6e8184a193a06137a76818fe995a063e460b92b340c26fc8d0378813d40c2e54b5037c810b9a5aa0618164a8184859ca0614165281868598a061936428193a982f0af9030a6b2e40c79acd9037c012640c282ce9030d0b2a40c786cc903095b2240c5a6c71ad7881bb809620612ba68818f0d92206163670818505942063e1660818535902062e167f01859a97c0610026f018b9a93c062f2a3c18bb80c2b548e015701860599c06dc02090aa380c2cd4f6030d433e0056c06121a3b7eb580c2b5412b94b0184009cc062be6530185e198c06465243019da49f40619365d0185059b40618164d018f0d9d40615aa550184ae994063f2a3c18a280c5a0cf203083d2c80c7f74d20317352480cb3fcf80171018ba9944063fa6610197139040610e67e0184c2978062f460b92b700c282c9c030d0b3b00c326cac030b5b32005980612ba4601868d9e8061a165a0185ad8f89ad4031e0b2500c342ce4030b9b2900c296cc4030b932100c9b1c4efd7c018535970063cd66c018505930061a16740184ad950062d366401988c8370a880325f111d35e00612ba580197139a006540e1e1aa400c5d4ce0031fd32800cb41cc0030a0b2000c786c7fff3b4717ffc25746fff0c5313ffcdac477013bff84ad8affe16b633ff850588ffe1a163dff864d8b7fe10b635ff868d897fe65e20bc29cffc5d4c53ff32ff18ffc257443ff091b1f7fc346c5dff1e0b1b7fc342c4dff1f9b1d7fc2d6c55ff1e131bbf4cbfe2d0622ff8fee8f3fe79920b92967fc5d4c69ff0a6b127fc25ac71ff0a0b147fc2c2c61ff095b107fc596c7eff1fd317bfc21cc1725377f9bb882e4a4eff17330bd14edfe7f622b7f904f8cdfe72fe237f935f8f5fe1b0a2d7f85c28323a6aff173512bfcb70c1669397f85f88a5fe2be6317f8bb2885fe19ca3e7f988c8b9fe191e367f84ad899fe16b63a7f8bad8a9fe774e327f8505889fe1a163c7f8f858b1fe7b3e347f8b45891fe1096387f84858a1fe1696307f9de48de4240ff08011fdfc5cd45f7f2dbf1bdfc25044f7f2ee50f0d4eefe2e6a2bbf859a8cefe18aa23bf86de8f6fe7d621faa96dfc20046b7f173512dfc2cd4737f2e8114dfc2504637f095d10dfc7a447d7f0dbd175fc2e2c6d7f374906e149afe687e3abf86478aafe7d3e32bf9a5f88afe14163cbf8f258b2fe635230be9a5fc29ac497f0c9b1c5fcb41c517f2e8111d34c2fe2ea620bf8f0d8fcfe527e2f3f8b9a8dcfe3cd6273f84b58ecfe1a162b3f85858ccfe2d36233f8b2d8f4fe1b862d3f84298d4fe18a6253f84398e4fe137a3b46949fc2004627f3a49109fc25047c7f095d171fc7a446c7f098b131fc2e2c747f0d0b151fc7c2c647f1e6b111fc266c787f0b35161fc36f41b85343f8400890fe17e2383f8ba98a0fe1052303f9ecf880fe43563fdf85e18bf7e1b8637df95af89f7e79be3bdf85058af7e181633df84d588f7e3c363ddf84ad8b77e444635df86c08977e3fe239df956f8a77e107a31df95848877e12ba3edf859a8bb7e128636df8f3589b7e3fa63adf865288e6a55bf0801196fca1c445bf0c2111b84f37e10022cdf85f88d37e2d1624df84258e37e14d628df9e2f8c37e2d2220df8f488fd7e11e22f5f859a8dd7e1a92275f8b108ed7e19122be095afca57c66bf173511afc2cd47abf083d16afc36f46abf2f9f12afc282c72bf1fab062a4a57e14d6315f8f358857e12d63e5f85058b97e1a16365f85858997e18163a5f91118a97e1316325f85258897e49a61e909e2fc2fc458bf0c8b1a2fc5a2c48bf084b1c2fc36ac50bf1e91182fc23c440bf0ae51fcfc7a645ac52f9f84008de7e1816279f8f0d8ee7e1b022b9f84ae8ce7e1662239f841e88dc27b3f214916cfc5cd46b3f0a6b12cfc79ac733f0a0b14cfc342c633f222310cfc262c71813e9f8ba98ba7e7b56369f90d589a7e18a63a9f85e18aa7e1b86329f8b9988a7e3fba2e269e4fc216c593f0a5b1a4fc282c493f0d0b1c4fc786c513f095b184fc5a6c49ad209f8bf88fc7e113a2f1f8fa98dc7e155a271f9ebb8ec7e4dde2b1f84ee8cc7e3c46231f86918f47e2ffe2d1f84b78d47e2be6251f9df78e47e3e12291f982b8c47e134a211f86ed8f87e12ce2e1f960f8d87e2e3a261f858e8e87e2cda2a1f9ffb8c87e1362221f86d88f07e6dde171e960fc5fc4683f08c9120fc5fb4703f15f1140fc31fc603f0dbb100fc90ac7fdf0adb17f7cf92c6fdf1e8713f7c34142e3d3bef86008afbe18f633ef8b3d88fbe15b63def86ed8b7be1b7635ef84ed897be2be239ef8ef88a7be13a231ef9040887be18823eef8b8f8bbbe2f6236ef9007831fa4ddf0c011d77c227455df22af1977cd5bc45df0aa91e77c5aa459df1ea91a77c373c49df0add1c77c7a3c51df2fd11877c376c41df17bb1fb7c361c5edf0b171bb7c57c44edf1df11db7c374456df262f19b7c7ec446df0aa51eb7c24145adf3ca70b494d5be113a256f8fa98e5be74de296f957b8c5be60ae216f86ed8f9be160e2e6f84b38d9be5fa2266f99bb85c7274df0c011537c5fc464df) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x68518668921463d767051995383102a0a309bd3028c5ef480a37c01059a5fe46113a5f9186dd9be4610f64f91856d9de46107657918bb399e46152e5760a3c8c2274f7230cdb2dc8c7f6cd7230adb25c8c20ece723171729c8c2b9caec163918ba990e4612ba7d918f0d9764612366d918505936463c167591864d956463f36659186e19164610e61612bcc8c5c2cb323570134c8c7c2c932309bd1ed15c64613627c10a8c8c3004c32317f120c8c5ec4c4217e91be0883102bd230c013748c5fc49d231f533b48d7444ad231ff53348d52448d230c413d48c7ac4b52317b13548c7c24952309893948c7a24a5230b1d3148c345485230cf3050e5f24610f65c91af889b24610764c918ffe9d246152e0d52aa48c5fc4c9231f532248c77c4f12315f12c48c2744d1230cd12448c7c24e1231f492848c2324c1230d152048c2c74fe230bb3057657c46113a6f1186dd93c4610f67711856d95c46107667118bb391c46152e7b1185ee96c4610060d52b588c256c96230b5b3988c282ca6230d0b3188c326c86230d1b3e88c8eac1b855d118bf89b4466ce660e0a688c2274ea230cdb2a88c7f6cca230adb2288c20ecf22317172c88c2b9cd2233a6306a952446102671118ff197042a22331a918e958446112e4111b7b09f8463ffa0d52af08c3004dc2317f12708c5a5cec2309972b08c2e5ccc230adb2308c376cf423083b2d08c36ecd42309db2508c25ece4231df12908c57c4c4230c412108c36c4f8230cd10f84570462ea66c1184ae93046882274118f0d9504610e62a06b208c284415e9441184ae9e046142658119c648246ad0230be32c70520462daa0b34b808c5fc4a0230cdb3008c276c80230adb3ff0c376cbfc30dbb37f0c59ec9fc31df13bf0c57c4afc316d133f0c36c43e1147e184009ef86166a5be18b9a9af862eea4be184a083242e7c3175329f0c7c14c7c3164521f0c3114fbc366e12ef0c2574dbc31e1b26f0c246cebc30a0b2af0c782ccbc30dcb22f0c7eacf3c30a6b2cf0c326cd3c31f9b24f0c370ce3c3087328f0d6384c3c31eb720f0c2fbcfdc30a132f70c5cd4ddc309192770cb88cedc31fa9062a55b86b2821df8b370c26f48dc31fbd3d70c370cb5c337310b4d5ab8610024ae185f89cb863ffe52e186c898b86172242e18bc89f3863f225ce18f049b3863dee4ce18afb9d38617ee54e18407993863c0244e1840493582f1c33c9f042956386f1421752b470c378c91c31ee32a605c3862dd26aa0a870c5ec4188160e18ef89038656a27f6184c48bf42bec327510b8e5bd86113a4f6184739dd86112e576185ee99d861aa64761859e8254af6c30bdd2db0c2b6c2ecd6b618b3692d8614aa73618f8e94d862cce63618f3390d8615b67d618f6d97586178e6d6186138d8229ac34ca13ab0c283caac3080b32b0ddc048ac3095d3cb0c786cb2c3091b34b0c346c92c30a0b38b0c782ca2c30d0b30b0c322c82c3168b3f30c212cbcc3172b3730c7eac9cc30a6b3b30c2bacacc30c9b3330c57ac8cc30b5b3d30c2f0cb4c30dc33530d7a8494c375a13930d3684a4c317533130de18484c30b653e30c5d0cb8c31fd33630c260c98c351a13a30c5b84a8c30c553230c24d488c3177505485e1862ea658618fa99a18611ee48618ba19c1863fa65061859998186116640618b999fe86a3425fa18fdc9be8619ee4fa1862a9de8614ee57a18b3699e86126a47a186e89ee863be25ba186dd9ae862f764ba1856d9ce861bb653a18b4b98e8612ce43a1866a9f6861a665da1858e9b68617da16f6a6d0dfa84136d75a18ba9956862e5a65a18656916862dee79a1867b96686a34269a18fe99268610e671a18b3982932a343175330d0c7ccc8343173306865fa861b0a1770af50c7c14dd4316452750c5dc4136d76a18f3195a861ba266a184a991a863be27aa1854b96a861076087ab550c3014954308650ffc5ca86179a52a18af898a862d4e42a1856d836eaf943082906b8572864ea20b1cb650c2b5416694ca18ba99d286d14254a1a56099286170a44a1a19091002f14354c12c50c234cf00168a185e192286193670a18505942863c3660a184ae90286170a6b20bf90c5d4cbe436b213790d53049e4308d33b90de004ae433a493390cf27c8e430c533d90c7f7476915b218f3685ecad64317532590c3274e64344012990c234cc6437e212190c5cccfa431f332e90c314cda430c5b2690c296cea43165b2a90c782cca430d0b2290c2c2cf243086b2c90c5bacd243169b2490c25ace2430d0d2890c370cc2430c552090c36f412697e2185e1978867b4e6e21854d938862d3676218f05958861a1666218435918863cd67a21852d9688610a66a218bde8b022944373c13910c375ca443085f3110c257c844315f33e10c2e14b8434c213610c3274b0414c218ba99d086a9825421846999086f0024421a5809e0863fba46c0ac10c5d4cd0430b852410d1004e0432d072810c282cc0431e4b2010d1f04ff8317332fe0c314cdf83165b27e0c2c2cef83096b2be0cc6a4cf83207f1f4f51f0617867bc18b4d96f061a166bc1852d92f064f4e0852b9e0c2004a7835cc131e0c2cdc878316013ee0c7adcbb8315f336e0deb049b830c9d3ae0d3b04ab830bc332e0c2a6c8b83169b3ce0c782cb3830d0b34e0c21ac93831e6b38e0c296ca3830b8530e0d1004838308533f60c314cbd8317bd3760c7c8c58114ec18ba99db06170a56c1a20099b062e6646c19e4f8314af5834ac12d60d1404d583204316c852b0612ba72c18f0d94b06141662c1864d90b061b867cc185c29d302b9836f413660c377c99834541051f5d3065a0e2e26aa60ceffc900164c1840091306f80278c1ab80963061b8668c18b9a92306166a70c1864d943062daa60c18505903061b027f418f0d97d063f2a095cb7a0c5d4c9e8355413ba0c240cae830d0333a0c270c8e830c9b3da0c5a6cb683099b35a0c282c96830d0b39a0c7c2ca6831e4b31a0c79ac86830b8b3ea0c5cd4ba83080136a0cc6a49a8321ab3aa0c25043d21) (ReplayFast.packedGroup 6 0x9473ac4c3454ab13092532c4c5a948b130aa53cc4c7c24b313166f34c4c2224931309d938c4c58445d8151898ba9986263bca4189840a9fa2695825e8984de9ba263f7a4e8986f19da262dc6568986e199a263f7e46898fe99ea262d365a898fd89aa261a164a898af89ca262f965289852d98a261b76428985dd9f22615b65c898f6d9b2263e0e4c898f439d226140e54898543992261a0a44898b5c9e2269e1258898f979a2261306488985c29c2267b4e50898629982262d7e408985919fc261ba25f09847c9bc2613520a18a784c5964ee1309a9118d55c263e5a670986d691c263f7e7b09a268877fab61373b13584c7794961308153984da1c4861153098ef898c26dde215f0a184c5fc4fa131f532e84c7ffcda135e092684c5eb4ea131fad2a84c59fcca136c312284c202cf213177f2c84dad44d213161f2484d2b04e2130de32884c36fcc2131fb12084c57c4fc1362a104e65782618026e09844e938263ffe7609be0495826155266098f5491826159e7a098405968266c026a098617928263d2e7209b5a8948263db662098bc790826130e0904be04c5fc4b81317533604df1c498134ef13a04c202ca81336013204c5a5c881309973c04c2e5cb0130adb3404c376c9013083b3804c36eca01309db3004c25ec80131df13ff8c57c4bfe3165137f8d46449fe36ef13bf8d07c4afe30a7f33f8c7c7c8fe31eb73df8d2444b7e30c1335f8c7f4c97e3095d39f8c786ca7e30d1b31f8c282c87e30d0b3ef8c5cacbbe30dab36f8c326c9be30d4b3af8c2f0cabe3173332f8c22cc8be349f13cf8c2fbcb3e3221b34f8c2b443e1149f184429c7c63f7251f18b7c987c663520ae4a0f8dad44fde34ac12f78c378c143d6ef1b33885fc29de31fff3b78c34dcade343713378c5bfc8de36b513d78c787cb5e34ac13578c300495e3089d3978c5d4ca5e31f533178c7ffc85e31ebd3e78c378cb9e316e33678c2efc99e31fd33a78c7ec4a9e30b333278c57c489e30dbb3c78c2eecb1e30adb3478c7b6c91e30cdb3878c7c1ca1e31e873078c2c9c81e316a73fb8c5d9cbee3169737b8c2a1c9ee30d053bb8c5c14aee30bdd33b8c34cc8ee316b93db8c35ccb6e309cd35b8c2f3496e3160d39b8c2e84a6e3176331b8c3744410943718bf89f5c63ea65d718fff9b5c61b264d718bf99d5c63be655718699995c62d2e457184cb9e5c6172e5971856d9a5c61bb64971841d9c5c61b76517184ed985c612f641718ef89f9c62be25e71a8c89b9c6177e4e71a3389d9c6182656718f0f999c6e3222080a338c5d4cf4e3095d2d38d8e44d4e31e1b2538c346ce4e349112938c282cc4e30d0b2138d8b443fa57c718fff971c6f8626c71ba38931c61a6e6a30ba38c202ca8e31f2d3238c2ab488e31eb73c38c29fcb0e3423104df5a1c6113a48718fa99c1c63ffe50718691981c615fe407184059fec62ffe5fb1b5a89bec62e3e4fb1b3d89dec63e5a57b1a268831facf634ac123d8c378cf7630c7f2dd8c7ec4d76315f125d8cbaa41a0973b1844e94ec63ea663b18fff90ec6ec627db184ee976c61a466db18f19936c6196e75b1857f956c6b86265b1b198916c6dd6279b18b9f966c63fea69b1a560926c62ffe71b19b2b946c6112e61b19d2b906c61bb67eb185b697ac612ce1f1cb758c2fc49d6317f13b58c26f4ad631fbd3358c370c8d630c9b3d58c282cb5631e4b3558c78ac95635f313958cd95ca56317ff3158dad4485630de33e58c5c7cb9630c7f3658c7ec4996315f13a58c36eca9630adb3258c31ec89631e873c58c3414b16309253458c5a9491630aa53858c7c24a163096f3058c2224816309d93f98c2c4416115f3186009bcc62fe24f318b8b9dcc6152e5731856d99cc610764731866d9ecc618f65b31843d9acc63be24b318af89ccc6a3225331a098831fac6630c012198c5fc4fa635cc12e98c364cda6336572698c5c5cea630a972a98c2b6cca63083b2298c336cf2630c7b2c98c21ecd2631df12498c57c4e26351912898c31fcc2635e312098c304cfc637b510b8f578c612ba6e31a8a898e429c6317c50bbc5d8c6f0625631b618998c63ffe4631ae189e8c61a6e5a31be189a8c62dfe4a3184569c8c62d5a523185df988c6197e4231a8288d8aaf86350512560570c61b5a5550b618c7ffc9863167f3a18c7cb4a8630dad3218c36fc886344d10bbf5e0c62fe258318fa99a0c63ffe4831b4689c0c6175a50318bd6980c63c6e403184679ff462cfe5fd185199bf46f3224fd1858e9df462cce57d18f3399f4612ce47d1856d9ef463db65bd186ed9af4619b64bd18b0b9cf462f7653d1844b98f463be243d18af89f74693a25dd18b0f9b7463f624dd19a809d7461b7e55d18b7799746d3a245d18bbf9e746c72259d18f5e9bd82d3a30985347052746100271d1860094746113a61d1b5a8907462efe7ed1b7b097b4612a66ed18f5e93b461aba76d184ae95b46e8a266d18f0d91b4618827ad1864296b4614166ad1841092b461b9672d1853594b46cca20d80b168c372c85a30dab3e68c326cb9a30d4b3668c2f0c99a308b33a68c3214a9a331a93268cc55c3c3144d185c29a382f1a315f12c68cbaa4160968d18fff92346caa270d1aaa8943462dfe60d1a56090346137a7f518fde97d461b866f518b4d93d461a1677518be59d542aea31f5333a8c20cc65794751928885c72f6a309b12da8c2ec4fd216b5185429a04296a3080139a8c7864a6a3168531a8c7a4486a316193ea8c5a44baa31e4136a8c86cc9aa30ae10b345d546170a1e18aaa8c78d49441655186c9949428aa31f533ca8c251cb2a3096734a8c265c92a30d1538a8cd344163951518f0d985461416415186e59f94614d65e51864d9b9461b864e5186429d946cca2565197118eefacca308012328c5cd4f4a31741048c5694614166a518b458b64294a31df13928d46442be15251a8289894612ba4251ae089f1463c365c5185059b14614d627b0a628c254ce8a309d12a28c7b4419c564518600911462fe278518f849614614e2))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7a998f0b96a66112e6a99b7b092a66188272998ef894a6612a6629986ae90a663d667450be4cc2004b9330dc3364cd5c049933169b3a4cc3604a9330d0b324cc2ba44e614499844e9e2662ea6589986a99a266ff2248998f5e9c2663cfa509984ae982663fb240998f0d9fc661a365f1985059bc661a164f19864d9dc6616b6571985e199c661b8647198fe99ec6611865b1984c1828bad63317f1258cd3464e6330ddb298cc5eecc63315f1218cc7d24fa3308c92e8cc3454da333f8b058e534662fe2751984a39546612ce6519868a914662d920b1cbc8cc5fc4b23324d1348cde86492330ddb388cc5eeca2333057308cc57c482331f493f0cc3454bc331e47370cc2d1c9c331edb3b0cc20ecac330ba7330cc2d9c8c330aed058e5e8663ea65a1984a39a866132e2886a50cc5fc4e4330897290cc2a5cc4330ddb210cc20ecf83309472e0cc21ec5dcd6c19844e93066e032741984a9950661aba0ce2b20cc5fc4883309893c0cc5874b0330b6d340cc77c4903351e904975c0662fe25019b7b098066ff22401986ed9ffa63be25fe984c491542dfd31f5327f4c34ccefd316972bf4d62a43d2d67e98bf891fa62e2e7be9844b96fa6152e6be9856d92fa61bb673e9841d94fa619b663e9863d90fa610ce7de984b3977a610f66de98ef8937a62be275e984c4957a6a3222174b2f4c30048bd31df13cf4c57c4b3d3519134f4d914493d366e938f4c2a84107151e98bf8987a6177641e98bdd9fba63db65ee986ed9bba6140e4ee984b39dba612b256e985c482c72cdd30c012374c268414e17ae986e196ba612e66ae99f0c8326a95d317f13974c77c4a5d309793174c254c85d317173e74c2b6cb9d30cdb3674c31ec99d3221b0f845d3a6180254e9bb3485fc2c9d30c012274c5fc4f1d3089d2c74c5d4cd1d31f532474c7ffce1d30ae32874dcf84c1d36b112074d6c24fed316dd2fb4c7b74ded31f0327b4c220ceed30c832bb4c24ccced3173723b4c2d74f6d30c332db4c58ccd6d308ff25b4d7724e6d30d1f29b4dad44c6d3491121b4c77fcfad31fd32eb4c36b4dad3080b26b4d82a4ead350a92ab4c5b94cad3786922b4c7f14f2d376a12cb4c5f14d2d31f2f24b4c260ce2d30bc328b4c326cc2d30a0b20b4c786cfcd3095d2f34c304cdcd31fbf2734d89a4ecd30db12b34c5ec4ccd31f092334c31ecf4d3167b2d34c2b6cd4d30ddb2534c36ece4d309db2934cc98c188162698bf8909a62be27c6986dd971a615b66c69863d931a6164e74698b53951a63e1264698b06911a62fda09ccbc34c5fc4b0d315ef3434d9aa490d30ddb3834c59eca0d30b073034c259c80d363a93fd4c7c24bf5371a937d4c57c49f530bbb3bd4c21ecaf531edb33d4c20ec8f5316173dd4c2a5cb753095335d4c338c97530d3f39d4c59b4a7533417058e58ea617e243a984449f6a6184a5da98f979b6a613064da985e19d6a6193655a98f4d996a6141645a985859e6a63c9659a98bd59a6a6161249a985929f722e35317f128d4c36c4c35308c920d4c7efcfd530b1d2f54c304cdd530d3f2754c2574ed53166d2b54c98ac2d7d66a9860091aa62fe27aa984ed96aa62f766aa98f0b92aa6112e72a98ef894aa62be262a984a990aa6e8a27ca98f44972a619c66ca98620932a660ae74a98b46952a62f6264a98f84912a618f678a9853d962a615b668a98f6d922a62cce70a98633885d2a1537529068a582a6180240a98bf89fca62c8e5f298f239bca6128e4f29856d9dca63db6572986ed99ca619b64729863d9eca62c2e5b298bdd9aca6112e4b298ef89cca62be2532984a998ca6e8a2432986209f4a63d625d298f849b4a615a24d298b688338aea5309252a94d70a4ca53095d2294c786cf2530d1b2c94c282cd2530d0b2494c5a2ce2530dab2894c326cc2530d4b2094c2f0cfc5309832f14c7cbcdc5376292714df7242bdd7629b514958a61bb666298b03918a612b27a298fb0968a663521e90b514c5eec945308973914c77c4a45309533114c2b4484530d793e14cf79c2cb15c2984de9b0a62f7a4c298fde9d0a61826542986e1990a63f7e4429864d9e0a63d36582985059a0a6161648298f259c0a61a5650298555980a616d640298fb59ff262f565fc9bee49bf262bde4fc9865c9df26ed4257c9b1e499f262be247c986dd9ef2615b65bc985939af262d4e4bc98b069cf26139a53c98b768b5a2c793163121e4c32143bf17dc998d48f402bb9317f136e4c33e49b9357093ae4db524ab930d9332e4c202c8b9363913ce4c26f4b3931fbd34e4c370c93930c9b38e4c282ca3931e4b30e4c78ac83936cc93f64c376cbd93167b3764c251c9d9352c93b64c3454ad9309253364c5a948d930aa53d64c7c24b593166f3564c2224959309d93964c2c445d8152c98b7298b26de9242c9a8649f3263f625cc984d891322d99317bb2664c785ce99308972a64c8204c9934c510ef8513262fe278c98b3d9632614ce68c984b3923263e1270c98bc4885d2a19315f13064c36ec81930adb3fa4c7c1cbe931e8710e45bd262fe24f499a809dd263f8a574986ed99d262cf647498f849ed2613625b498af89ad261b764b49843d9cd2615b65349841d98d263d0e4349854b9f5261a0a5d49853c8254ada93175326a4c77fcea9351892aa4d7e24ca9316e522a4dd924f293095d2ca4d6384d2931e1b24a4c2614e2930a0b28a4c57bcc2930c9b20a4c5f14fc930bc32f24c370cdc931f2f2724c21cc585176498bf8959263ffe664984de919262f7a7a4986f1969262dc66a4986e1929263f7e7249864d949263f6262498505909262be27c498fb59712614366c4986dd9312615b67449863d9512619f664498f83911263d0e78498682961262d7268498fe2921263e1270498424941262fda60498ef6901263d927f898ff087bd2bf1317f137c4d2b049f1309bd3bc4c7ef4af130de333c4c370c8f131fbf3dc4c326cb7131fb135c4c282c971315f139c4c792ca7131e2b31c4c36ec871317bb3ec4c2b6cbb130ddb36c4c31ec9b13) (ReplayFast.packedGroup 6 0xb1905cc59c163ffe47058fd99ec163d4a5b0586d29ac16a9824b058f0f9cc1618de530585f198c1613d23e0aa182c2274fa0b1f532e82c5b0cda0b09592682c2964ea0b09b31e4555416aeb265058afa9141616727905840096416820a69058b8a924163e2a7105844f944163dbe610585ef903e2820b17533f02d0814bc0b1fc33702c2f4c9c0b08b73b02c7fdcac0b0c533302c296c8c0b165b3d02c342cb40b0b0b3502c262c940b169b3902c25aca40b0dc33102d1f847b554205ae0290fe2f80b33c305e15701617e26c058ba993016128a74058ba2950162f3e6405b1fc910163f127805a2a8960163ec268058b4f9201614ea700585f0940162f6660058b179001616467ff9862997fe610b66ff9862d93fe614b677f98b2d95fe6141667f98f0591fe61a167bf9858596fe63c366bf98b1592fe62d3673f984b594fe667861798b1fcc2db42d3d43f9aefc9f7e63bee5550aefcc7d4cdbf379f926fcc5db4ebf30d332afcc7ecccbf354c122fcc32749fb179f98fc4967e6163a69f9a2a8927e62dda71f98599947e67e0e61f9a56c907e6193a7ef9aa6097be65b0e6ef9850593be616d676f98fb595be6f5f266f9861b91be6176a4af8bd7cc29d4b5f317b3357cc2c8c8d814af985f89cbe611ee52f9858498be62e8642f98f0885bd2f9f31fff2e7cc283cd9f31e5f267cc2ffce9f316ff2a7cc30fcc9f35759227cc57d493b178f98bf8963e6113a68f98b61923e62eda70f985c4943e6b6f260f99e458296281f30d5f3fbcc2db4bef31f8937bcd15449ef309353bbcc29d4aef30b3333bccf49c8ef37c013dbcc2c8c59fd5b798bf89ade63ea64b798bb69cde617125379869998de612b2437986d287c62faf317532ebcc786cdaf3095b26bcc236ceaf3380904ae555e63ea665798bb6915e616da79798699965e61b4a0baeb4bcc7ffc92f31f7f38bcc33fca2f315f730bcc2e7c82f316df3f3cc5ce4bcf31f53373cc7ffc9cf370793b3cc216cacf30a5b333cc282c8cf30d0b3d3cc786cb4f3169b353cc2f0c94f30dc3393cd91e4a4f30c9d313cc7a0c84f354c13e3cc24fcb8f30b2f363cc7ecc98f30be13a3cc34cca8f30ced0fc4591e63ea644798fff9e1e695b2587995909a1e6166648799e68831bae0f30c53283cc214cc0f30aa33274501e63eda178cbfdcc2f84bf731f6d0fc45bee617e24fb98fff9dee62ca257b9856899ee62da247b9b29c9eee63efe5bb9867f9aee61a6e4bb98afb9cee6199e53b985cf98ee62dbe43b98b7f9f6e63dde5db9865f9b6e6130a4db98b519d6e618a655b9842d996e618b645b9852d9e6e6141659b98f059a6e61a1649b986059c6e63c9651b98fa5986e61a5641b985559fae616d65eb98fb59bae619d64eb98f0d9dae612b656b98f9599ae62dd646b9840d9eae611365ab985d59aae616124ab9b05c9cae612ba52b9859c98ae6d97242b98f629f2e6158a5cb986c18dfc2d9730bf1265cc7ee4e9733cc72a5cc2ae4c9730b25225cc2f8cf1730ae52c5cc2014d1730a49245cc5924e173087d285cc2ef4415160b9859c902e62ea67f39a69c97ce63cca6f398fd293ce63d8a77398fe995ce6100267398fff91ce614da7b39868696ce63e1a6b39850692ce63c7a7339842a94ce62bda63399fcd90ce61b027d3990d9974e615726d39855882d229a731fb93a9cc2ae4aa730b2530f8594e610024539aaec9e4e6d0725939a21c9a4e6130a4939be1c9c4e6ec725139b01c984e62e2a4139864a9f8e62ebe5e398b519b8e618a64e399a5882c32ec7317532b1cc7ffccc731fc3231cc308cf4730cd32d1cc7afcd4730c53251cc316ce4731e0b291cc5bacc473081b211cc29b41a197c39855f970e62d466c398629930e614b674398685950e62d3664398b9c8e2a288731def3c1cc27bcb0731f6f301c5a0e61002483985949c0e6115250399d6d8353ac0730bf5201cdaf64ffb363d92fecd5f64dfb30b3927ecdab84efb364e93c7055f66167267d9bdec91f66154646c0bdecc33bcb7b30ca323605af661aca4bd984c29cf662ede53d9853b95542c7b30bf121ecc5d4cfbb309452eecc2d14dbb31e9f26ecc5dbcebb316a310e355766141e65d98f2f9176617fe79d9841796766187e69d985fa9276616725550b8ecc370ca3b37ae930ecccb24193541d98bf89fb663d125ed986129bb663be24ed98b8c9db661b7656d9856d85feacdb3224b3fcc51b663ea67ad984b396b66132e6ad99da882c7295b344012c705cb663ea652d9a50c98b66d63242d9bc8c9f3662d660952ae6cc300c1aa56cd98538857c299b317f13a6cc7d4ca9b30b1d326cc5e2489b309893c6cc25b4b1b3176d346cc345491b351e9386cc338ca1b30d33306cc35a481b31ea517395fd666352207eafacc3004deb30bb127acc2684eeb308390bd255d663ea6675986dd91d662f767b59906096d6615b66b5986ed92d6619e673598b4b88feaa6b30c0131acc5fc486b3089d3eacc7d4cbab31df136acc57c49ab30cd13aacc2b44aab3098932acc5b448ab30c413cacc7c74b2b32b5134acc2ec492b3166738acc376ca2b30adb30acc26ec82b31e173f2cc225cbcb36f61372cc31ec9cb309073b2cc311cacb30d53332cdb0648cb30c7d3d2cd97a4b4b308330bd25a9662fe24a5984a39c966168e525986ed98966107642598bdd9f16616ce36e6ae2cc3004d8b35059262ccbf44e8b33a572a2cc376cc8b30abb222cc5eecf0b34e992c2cc77c4d0b34ae9242cc2e04e0b337570518541662fe260598f44901662f122c8abfccc5fc4bf331f5337ccc7c249f332fd13bccce95caf330c7b33ccce4c48f330ddb3dccc254cb7330adb35ccc5eec97330da739ccc599ca7331df131ccc7c74873316b33eccc5a3415d95d998bf89b666c3324d9986ed9d6668aa2559984c49966612da45998ef89e66617765999843d9a6663db64999841d9c6662c2e5199854b88a9ac33317bb20ccc785cfd3308972f4cc77c4dd334d2904a953a6618027699844e95a663ea6669984ed91a662f76)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17b1348acad44922b1f1d388ac376ca22b1667308ac799c822b09fb3f0ac239cbc2b1e17370ac2c5c9c2b0adb3b0ac7b6cac2b17fb330ac241c8c2b0c473d0ac281cb42b5215350ac3574942b6f61390ac7dcc13255215844e988563ea6421585ee9f0567aa25c1585b49b05654964c1585599d05616b254158419990562e324415afac9e05612fa5358ac0ac3004d02b17f1240ac7ffce02b1f7f280ac33fcc02b0d37200ac57dcffcb0ccf2ff2c2e7cdfcb16df27f2c2ce4efcb74e52bf2c3454cfcb164723f2c791cf7cb09472df2c2b6cd7cb1edb25f2c376ce7cb0cdb29f2c31ecc7cb090721f2c5d9cfbcb16972ef2c585cdbcb17bb26f2d4c24ebcb1df12af2c57c4cbcb1e1f22f2c3344f3cb0ad12cf2c2624d3cb16d124f2c58c4e3cb0c4128f2c7bbcc3cb0cbf20f2c5a14fdcb08212f72c5fd4ddcb089d2772c7d4cedcb1fff2b72d7394cdcb08332372ca92cf5cb0d5d2d72c5f74d5cb6f612572d93a4e5cb0b732972cee6cc5cb0c6f2172c3494f9cb1f693412573963ea66ce586999339694ca4b24ba72c2494a9cb0c013272c5fc489cb1fff3c72d4714b1cb16513472c334491cb0ad13872c2624a1cb16d13072c5a2481cb1eef3fb2c32fcbecb606537b2c5d9c9ecb1f673bb2c239caecb0ae733b2c2b6c8ecb1edb3db2c376cb6cb083b35b2c36ec96cb16fb39b2c301ca6cb0a1731b2c5c5c86cb0d073eb2c291cbacb0d1736b2c59ec9acb1ffb3ab2c7f6caacb15f132b2c31048acb51913cb2c2084b2cb0aa134b2c2ec492cb1e1f38b2c2214a2cb0bf530b2c227482cb1f533f32d1994bccb0d5d3732dd9949ccb1f7333b05d996ff8a566584c9999963f464a24a332c7d4cf4cb72652d32c7dccd4cb09932532c7af4d14972658fa99499612a6626585919099619c67c6584199719615666c658fff9319616d2746585ac95196165e64658b8c91196158a786586d496196beb26865863c921963c8670658f95941966d020dc2b032c7d4c80cb0bf53fd2d6094bf4b083337d2d2c949f4b1ebd3bd2dea94cf4957a5bc6885e92cf4b0c0123d2c2274f74b1fff2dd2d6694d74b167d25d2c5a14e74b472529d2c2efcc74b7da521d2d929418817da58b6d9769617b66da58f6d936962fb675a58f539569618ce65a58f93916962c1a79a5860e85b32b34b0c0134d2c7ffc934b0d5338d2c5c5ca34b0a9730d2c2b6c834b083b3f52c336cbd4b087b3752c31049d4b15f13b52c2084ad4b0bb13352c787c8d4b088534525ea9618025aa58fff9aa963e264aa58b899ca963c3e52a5844298a96c94a42a586209f29619b65ca58b6d9b29615b64ca58f6d9d2961b7654a58f5d9b362c94b08213452512962ea678a5848596296f4025700b452c2004914b0bf13852cb54ca14b0d813052c7ea4814b09193f92c874cbe4b17cb3792c2c249e4b31a93b92c342cae4b1e113392c262c2d21472593159ec9612ba5b2591a19ac966da23fc6a592c2274e64b0bdd2992c7e8cc64b4a252192d0494fa4b3c112e92c5eccda4b2eb52692c5e5cea4b1f972a92c215cca4b0adb2292c7b6cf24b0ddb2c92c31ecd24b09172492c2eece24b20812892c57c4c24b519104c95049618027e258b8b97896152e6e25856d9389610767625866d95896122e6625843d9189618827a258af8968962f626a2585d88264a944b0c013912c7ffca44b6f613112dfe44844b47913e12c376cb84b15f13612c3104984b08573a12c5ec4a84b17b33212c2efc884b0a833c12cacac17855825b5e29ff12d04b20130402520963ffa702586a99409619fa60258b8b9009615b616e6bfe2c2274bf8b1f5337e2c34cc9f8b53c53be2c5a5caf8b099733e2c35748f8b0adb3de2c376cb78b0a1715255af163ffe4bc586d29cf1677620c6ea9e2c3004c78b1f5321e2c34ccfb8b16972ee2c7a5cdb8b099726e2c2b6ceb8b1edb2ae2c376ccb8b0dbb22e2c345cf38b09db2ce2c8204d38b6f6124e2c57c4e38b50e104c9547163be261c586dd9071617767ec5843d97b1615b66ec58f6d93b16107676c58f8395b16164e66c58b5391b162ece7ac58b4b96b1616f66ac5854392b16152e72c58bfa94b163ea662c58fff90b16d28a7cc58f7797316d68a6cc58699933163ffe74c58b4295316f18a64c58552913166f620c6ebc62c7ffcb18b1e1f3462daa14918b1f893862c7d84be8950c584e082352c18b1fa32062c200c16a57f458bbe87ad2be8b1fff37a2d6d149e8b0be13ba2c2cbcae8b0da933a2c874c8e8b31a93da2ceccc3d215b458fff824fad68b1fff25a2c7ecce68b1ea529a2c3694c68b1e1f21a2c31bcfa8b08852ea2c7da4da8b1e1926a2c372cea8b17cb2aa2c282cca8b0d0b22a2c786cf28b095b2ca2c5a6c4941694585f892516113a71458fa9945163ffe614584dc90516a88a7e458631979162cc66e458f31939161a66764585ee959162c1a66458f529191619e67a4586d2969163ee66a458f0f9291618de724586a9949166c2262458b3e9091616127c458b6697116177e6c458642931163ed2744586588e78aa88b1f793222cb8643d714445b7dc9e1163be2584586dd9a116177648458bdd9c11615b650458f6d981161bb64045866d9fe162d2e5f8585bd9be163f2e4f8584a39de1612ce5785868a99e16124a4785b5c29ee16170a5b8584179f3e2d70b080125c2db614e70b0b2929c2c5ca4c70b1f8f21c2c5b3cfb0b0bcf2ec2ce01c105d6d858fff93616f9f27585aa82956163efe6585867f916161a6e79858afb96616173e69858b6f926161672718585fa9461617e261858fa9906163ffe7e85b4bc97a16ce0a6e85869993a1616667685a56c95a167e0e6685864e91a1616127a85aa6096a16950a6a858676824fa950b08013942c3004a50b1fff3142c7e24850b2d873e42c7d84b90b0a0b3642c302c990b0c2b3a42c24fca90b0be13242c2784890b0b2f3c42c3104b10b31a93442c7a0c910b08213842c2f0ca10b20433042c3604810b0a9b3f82c2a44be0b0a693782c782c9e0b16113b82c58acae0b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x520dae0698836179e5954a106c218cf81b1e632c5a57036e7ea6c0d8600930362fe2740d8fa9950363c6a640d9e21910362f62780daf08960361882680d86999203619b6700d84ed94036e022600d8bb69003615b67ff586ed97fd61b766ff58ba393fd6104e77f58b8b95fd62f8e67f58ef891fd63eaa7bf5ba5a96fd62d126bf5855992fd667060c36b9fac5d4ca7eb74f531fac208c87eb0c2332fa5f7d62d165df586e59b7d612324df58fd49d7d657c255f585e48b7f2cbeb0c0122fac5fc4f3eb1f532cfac78d4d3eb5cf524fac21fce3eb17b128fad7844c3eb0c4120fac34ccfdeb0cdb2f7ac276cddeb7011277ac5db4edeb0adb2b7ac376ccdeb0dbb237ac5d1cf5eb08272d7ac5c5cd5eb17c7257ac77c4e5eb1f55297add2d4c5eb1689217ac2accf9eb3383059f573d619aa6cf58b26933d6574e09eaba7ac7d4ca9eb70f5327ac820489eb1fb13c7ac376cb1eb0a67347ac259c91eb0997155e5c3d62ea650f5a7ea983d6b16a40f585999fdd62eda5f75acba9bdd610ba4f758be99ddd63bee5775854e99dd671524775848f9edd613de5b75864d9add615364b758b4d9cdd613365375844298dd6141643758f059f5d61a165d758f859b5d63c964d7586659d5d62f96557585c5995d663524575a5a89e5d615d22252acbac2004d2eb0bf124badf1d4e2eb1e8128bac3644c2eb179120bac7e44fceb09092f3adab84dceb0a77273ac59dceceb08852b3ac21a4cceb7a75233ad9fa4e9697a758591969d610c66a75843c929d619ee72758655949d6172a62758f85909d63dd60b0cbe3ac2fc4b8eb1753363adc6d498eb09453a3ac2d14a8eb089f323ac5fbc88eb176f3c3ac2214b0eb57b5343adfb5490eb099f383ac2084a0eb54d5303ad9fa480eb74b53fdac3354bf6b0b2337dac5ee49f6b1f2b3bdac8824166957b5860099ed62fe247b58fa99eed62e265bb58bd89aed618824bb5866d9ced613b653b5a68898ed6e02243b5856d9f6d61bb65db586dd9b6d62e8e4db584139d6d62e2e55b58be3996d63be245b58faa9e6d6e96a59b58b449a6d6156649b599c185a7ae36b080128dac3004c36b78b520dac5c54fd6b1f152f5ac3254dd6b1fef275ad3b54ed6b17b12b5ac3104cd6b0cdb235adc044f56b0adb2d5ac5d7cd56b0dbb255ac5c5ce56b0935295ac77c4c56b74b5215ac59acf96b16512e5ac2c8cd96b1e0b265ac5bac161974b59ca882272a96b0c41325ac2c74896b2511066d5e2d6bfaa40b4ac5ac7d4cd16b7fc5245ac34cce16b16d1285ac5a5cc16b42a10ef8502d618027f358bf897cd63ea66f35af1a93cd610427735862095cd6fdaa6735866d91cd613b67b35b80896cd62e266b35856d92cd61bb67335bfe294cd69a22633586dd90cd62df67d358603974d62e8e6d358413934d62e2e75358be3954d62eda65358ef8914d616d279358faa964d612a669358b44924d61566713585ac944d6670661358477904d6a06a7e3586d4824babc6b0c01371ac5fc49c6b1f533b1adf754ac6b1713331ac5ec48c6b5d993d1ac3104b46b176d351ac336c946b09db391adc044a46b4d11311ac2b6c846b0ddb3e1ac36ecb86b1747361ac209c986b17173a1ac5f1ca86b1df1321ac7d54886b09533c1ac5a24b06b0ab3341acce0c906b08ef381ad5354a06b1753301ad9304806b09193feac5d0c69195fd586429bf562d0a0b6ea7eac7d4cefab0ad12beac77c4cfab0dbb23eac2eecf7ab0adb2deac7b6cd7ab1f0725eac5a5ce7ab0a8729eac7ae4c7ab0d3321eac318c3ef17dd5b2ea97756a5aa6dd58ef89375615a275d5857795756a9aa78d4b2ead4b548bab1df13ceac2b44b3ab16d134eade35493ab54d538eac33bca3ab080130eaca39c83ab44a519615fb5618025ed586209bb5651120a70a76ac2004edab17152b6ac7c54cdab08df236ac5d4cf5ab09352d6acc39cd5ab0a6b256adf004e5ab1673196454b563ea662d586dd90b562f767cd5856d973561bb66cd58433933562d2e74d584b38aaf2a9ab0801326ac21a489ab1fa91d405e356100258d596a99a35643a648d5848c9c3561b0250d59b689fd62c1ab0c01206ac7d4cfeab15f12faac36ecdeab17bb27aac21eceeab0adb2baac376cceab083b23aac336cf6ab0b272daac5a9cd6ab086725aac5a5ce6ab096729aac2a5cc6ab0c4121aac34ccfaab176d2eaac2c74daab0a1d26aac5c4ceaab45552aaac254ccaab08630b06515562e267955861a83732b2ab080134aac5d4c92ab1f5338aac2ca4a2ab172930aac7ca482ab08a93f2ac7d5cbcab0bb7372ac7e3c9cab16cf3b2ac2404acab6055332ac2e3c8cab47953d2ac58c4b4ab15f1352ac36ec94ab17bb392ac2b6ca4ab0ddb312ac5a5c84ab09473e2ac34ccb8ab0d15362ac2ccc98ab09253a2ac3214a8ab0a19322ac372c88ab17cb3c2ac282cb0ab0d0b342ac2aac90ab095b382ac5a6ca0ab3b5305fc581564102405586ed9fe563ff65f958b039be56128e4f95868a9de56154a57958f8c99e567bf6168ea3cac2fc4f72b0c852dcac2864d72b0dcb25cac282ce72b1e4b29cac2aacadc16395844e90e5617ba7d95a9e2976562ece6d958fb39365611ce75958573956562eda6595856d916563db6799586ed966561076699586dd926562cce71958633946562cf661958fed906563be27e95aaf4857c2bd2b085d11355ba56113a4e9586ae9da56b12a5695a9e299a563f4646958bb69ea56d52a5a95b3f48254ad52b4125254acf044e52b17b3294acbad4c52b1797214ac7e5cf92b08572e4ac2b6cd92b1edb264ac376ce92b0c7b2a4ac245cc92b0bbb224ad4c24f12b51250ef8562562fe268958fa99225610667095b80c942563ee660958bb9902561a2a7f1584a397c56168e6f1586ed93c56107677158bdd95c5616ce67158ef891c5613120b1cbd8ac3004b62b17f1358ac2274962b1f53398ac9b9ca62b6a59318acc62c862b0d153e8ac3104ba2b5759368ac77c49a2b15f13a8ac2b44aa2b0989328ac5b448a2b0aa13c8ac2ec4b22b) (ReplayFast.packedGroup 6 0x4bed856d9cfb63c4e0c0ca9f6c2274c7db171321f6d0494fbdb566d05ee577b618026dedbe48937b69a222880baf6c5d9cabdb08e732f6c2b9c8bdb0adb3cf6c376cb3db083b34f6c36ec93db167b38f6c7f6c94a151ed8600987b63ffe41ed85df9fbb6d4da5eeda6269bbb689da4eed8f5e9dbb6e9da56ed8b8b99bb6152e46ed856d9ebb610765aed866d9abb610f64aed86209cbb63be252ed8af898bb6104242ed85d89f3b615a25ced8f0f9b3b63dde4ced85fa91a92e9db1fff2a76dd2d4c9db420d2a96513b6180278ed8bf8963b6113a68ed8fa9923b63ffe70eda336943b6acda60ed85ee903b62ece7f6d8fb397db615ce6f6d856d93db63db6776d841d95db61b76676d8b7d91db6180e7b6d868b96db63fb66b6d8ef892db62be2736d862094db62ca2636d856890db62d127d6d8410975b617626d6d8f77935b61326756d8f0f955b6110a656d84a9915b61646796d8559965b616d2696d85ac925b6165e716d86d4945b6158a616d863c905b62e567e6d8f95979b614166e6d8f05939b61816766d85e593e32acdb1fa33336daa5412a5466d8fff9e9b6824a5a6dbfc89f1b2d4db1f532536c20cce4db626d2936c5fd488d9626d8fff909b6d8da7c6d8ef8971b62da2552cb636c7d4c98db17bb3a36dfe44a8db0ddb3236c7dcc43a1446d844e9e1b63ffe586d86ae9a1b61226486db0549c1b61a2a506d8fe6981b6197e406dbb509d6b2ff5b0c012fd6c5fc4df5b1fff27d6c2624ef5b1df12bd6c36eccf5b17bb23d6c21ecf75b0adb2dd6c376cd75b083b25d6c336ce75b16a729d6c5a5cc75b094721d6c2a5cfb5b0c412ed6c3454db5b55ad26d6d4cb4177d75adb5a287bbaab5b1f5332d6c7ffc8b5b17b13cd6da6b4b35b6a8506995a6b6113a49ad8fa99c6b63ee651ad8679986b6ff2241ad86a99fab62cfa0bccaf56c2274dd5b1f532756c3344ed5b1df12b56c36eccd5b0bbb2356c5eecf55b087b2d56c2b6cd55b1edb2556c376ce55b083b2956c2c9cc55b16a72156c5d9cf95b16972e56c28ecd95b0b7b2656c251ce95b0a972a56c3454c95b7b2d2256d1cb4f15b1f892c56d3cb4d15b16b32456c34cce15b1f732856c33ccc15b7f912056c354cfe5b167d2f96c5b34de5b088d0b0653cb6113a772d85a995cb6e96a672db29682f728e5b1fff39965ecb63ffe5b2d85df9acb6a65a4b2d8fc49ccb613c2093ea996c7ffcc65b5d2d2196c3694fa5b3fb10637574b63ea66d2d8fff934b61a66752d8476954b63f9a0cbeb296c7cf47531452d844e9e4b63ea6592da6c69a4b62bea492dba169c4b619a2512d8ef8984b61b76412d85dd9f8b62f765e2d843d9b8b615b64e2d8f6d9d8b61bb6562d841d998b610ce462d8bb39e8b62d2e5a2d85bd9a8b63f2e4a2d84939c8b612ce522d854b988b6851a588ca116d4d34f85b5d4d2e16d0534d85b7ecd2616cfec48699742d8fa9950b6dd2a642dace6910b61066782dac4a960b61226682db054920b6bb32702d868a940b615a2602d86d2900b619e67fcd8ef897f361b766fcd85dd93f362f7677cd843d95f3615b667cd8f6d91f361bb67bcd841d96f362ff66bcd8f8392f362d2e73cd8f7d94f36140e63cd854390f3617ce7dcd8b0b9773612ce6dcda2a893736152e75cd8f8c95736a88a65cd85b691736f1f279cd905893362b39b4c4d34e6c5db4939b0b393b665c736113a51cd8af898736c1aa41cdbdb0836eafd9b0a372f66c7f342c6d6ecd857793b363f9a0ceebb66d8e54ad9b1f533366c7af48d9b60d53d66d8834b59b67e93566dd2d4959b420d3966c2acca59b0c633166df334859b5f8d2c665f33618025ccd8b899b3362f624ccd86a99d336188254cd8ffe99336e69a4d4ca266c2c24f19b0b250bfc56336180268cd8f1a923369a9a70cdb9a694336188260cd84109033617627f4d8bd897d36bfaa6f4db3c693d36829a774daea695d36a69a674db5a691d363f9a7b4d8b1b96d36d14a0aeeb5a6c28dc969b68a506775cd36f49a17f0a9a6c7afcc69b1fcd043f50d363f5e7d4d8fe685ebaba9b1e9f36a6c7f34133d4d4d86009d5362d86554d8406995363c4e454d86939e53615b6594d8bed9a53619b6494d84339c5361ace514d8620985365cae0b1ca0a6c5efcfc9b1fcd055f5793610026e4d85e193936d502764d8b4d959361b02664d868591936175222c8bd26c336cb49b09db3526c2b6c949b0ddb3926c36eca49b17473126c209c849b17c73e26c77c4b89b1f553626c5a2467054c4d8fa99d1361a66544dac5a99136132e444da7ea9e1361bb62080ac26c2b6cd09b1e270406521361002704d86c0941369f1a604d9f94901363bde7f8d84f782572bf1b175f37c6c7f3411bd4f8d84009de361b02578d8fd482462cf1b0cf723c6c7f342ded7b8d85f896e362ea66b8d858492e36168a738d844f94e362f3e638d8bb790e36a9aa0bb8bec6d1114bb1b581536c6c2ce4f3194d8db52c9d636f62a558d868a9963619a2458dabac877c2f31b470d2cc6c3344d31b1df124c6c36ece31b0bbb28c6c5eecc31b087b20c6c2b6cfd1b1edb2f46c376cdd1b083b2746c219ced1b17672b46c5a5ccd1b0b7b2346c7e5cf51b09472d46c249cd51b09672546c2a5ce51b0d152946d5d64c51b448d2146c7d4cf91b08332e46d6254d91b09132646d1544e91b7c912a46c2db4c91b16c3040651236113a788d8fa9962361a66688d8bb692236a11a708da04682f72a11b1fa33046cf0442f65408daba89fc362e265f0dbe4889592de1b089d2786c7c4cee1b0d532b86c79f41609670d8631823e28e1b17f13d86c7d4cb61b7b153586c57d4961b6e953986d6834a61b08333186d6254861b09133e86d82a4ba1b5d993686c34549a1b0ad13a86c7a94aa1b0da53286c77c48a1b0dbb3c86c2eecb21b17bb3486c2b6c921b1edb3886c376ca21b17fb3086c7c1c821b1efb3f06c281cbc1b0a873706c2f9c9c1b45513b06c7c64ac1b1eb93306c2e248c1b0b6d3d06d0c1461255a0db1ca9a8363d7a4a0db06a9c8362c62)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x66fdb8ec85d4a8dfb17af3d7ec78b41add5afd844e9abf63f124afdae9e9cbf6d9fa52fd86ae98bf63d2642fd85529f3f62c0a5cfd844885e82d9fb089d267ec5b0ce9fb0bdd2a7ec2a4cc9fb1eb9227ec35a4f1fb0b792c7ec2034d1fb08e3247ec29d42f6570fd8b688875aa1fb0c01307ec227481fb1f533fbec7ffcbefb1f7f37bec33fc9efb0d373bbec57dcaefb0ccf33bec2e7c8efb16df3dbec5bfcb6fb1e2d35bec32fc96fb16d139bed05f4a6fb1f7331bec34cc86fb08ed3ebec7e24bafb633d36bec2f749afb1ebd3abec2a4caafb1e1f32bec7ae48afb0a853cbedf4f4b2fb0b3934bec7bbc92fb472d38bec3104a2fb082130bec77d4d149417d8fff9f9f6dcfa5e7d86d298572dcfb1f53273ec34ccecfb427d2b3ec23b4ccfb472d0fc4519f62d2e7a7daf08969f615b66a7d8bd8929f61b7615f0b93ec3004a4fb17b1313ec2b34a969427d86009f1f63ea65c7daa9e9b1f62be24c7d86dd9d1f61776547d8bdd991f63f76447d856d9e1f63db6587d86ed9a1f62fb6487d866d9c1f63c76507d8bfd981f6120e407d8f839fef63d0e5fbd86239bef6178e4fbd8b539def610ce57bd8b7399ef63fce47bd8b4b9eef616f65bbd85439aef63e8e4bbd86139cef6194e53bd8b0b98ef63f2e43bd84939f6f612ce5dbd8af39b6f618824dbd86999d6f68b7a55bd8fff996f6f37a16fea2dec78d4ed7979bd844e966f63ffe69bd8f1a926f6ed7a71bd8f16946f6197e61bd8b68906f611da7ebdb19e97af617ba6ebd861a93af6183a0bccbb5ec2274ad7b16c3335ec5db48d7b57593d5ec2c74b57b5cbd355ec7e24957b16d1395ed8074a57b0c35315ec2f74857b2b713e5eda37410195cbd86009b2f62fe24cbd844e9d2f62d8654bd8b44992f6ba7a44bd8b8c9e2f6ce7a58bdb00e9a2f6186a48bd8f509c2f6174250bd85ee982f6158640bd841c9fcf62f4a5f3dbc689bcf62d724f3d86b19dcf62f66573d855e823e2ce7b21d7239ec3534f67b633d2d9ecdf5cd67b0b63259ec5e34e67b17b3299ec59d42ea9633d95b890cf612c6178cbe9ec2d8c3ef15d3d8b619b4f617c2080ca69ec350cea7b0ad5047a554f61802653d8bf8914f63ea6793d8fff964f62f62693d8fd8924f61882713daf08944f619b6613d84ed904f6e0227e3d8699978f615b66e3d86ed938f61666763d86dd958f62cce663d850b918f62f2e7a3d8ef8968f615a26a3d84c4928f6907a599cb91ec5d4ca47b783d311ec5e4c847b085b3e1ec296cb87b0a0b361ec342c987b095b3a1edf374a87b169b321ec7f4c887b167306e15e0f62ea6583d84f19a0f6d6221fd2a41ec2c74e07b2b51281ec5bb4c07b15f53dee500f6caea091ebfeec5d4cbfbb1fc337eec208c2f254fdd844e9df7656e257dd8f5a99f76167a47dd869e8f49af7bb7add2deed5774d7bb4ddd25eed8f74e7bb0c3f29eec78b42ebd63ddbeee90f76105e5ddcbeeedb774bbbb0b3922ee5b7763c5a0d4ea6eec2ffcebbb1e2d0f5f557763cbe65dd8f1687a7a8bbb46dd3ceec238cb3bb3d2734eec2a0c93bb0bc338eec326ca3bb169b30eec282c83bb0d0b3f6edf374bdbb17cb376ec9e2c9dbb66dd3b6ec78b4adbb3fc7067759b767f8e0beea36ec5f74d5b97add8aff96b763c5a0abeb56ec5d4c95bb7cdd396ec282ca5bb0c9b316ec370c85bb0d4333005f3762ea65cdd8f0d9b37612b64cdd846d9d37612ba54dd8fe999376128644dd84b99e376faf258dda48887c7ad1bb0b8319c152376113a70dd8fa994376f73a60dd8fb99037617ba7f5d8bee9dd72bebb0c0137aec591c9ebb2c8104a35dd763ea6575dbf2e99d762be2475d86dd9ed762f765b5d856d9ad761bb64b5d85939cd762d4e535d84a398d7612ce435d868a9f5761b4a5d5d86799b576139a4d5d8b069d576caba555d84b682c72cabb1fff22aec7dfcf2bb0cff2caec34dcd2bb15f724aec333ce2bb0b9f28aec5b7cc2bb0c6f20aec24e47f617e5d8600979762fe26e5d8fff939762f62765d8fd8959761882665d866d91976e0227a5d856d96976933a6a5d86dd929762c8e725d8b3394976199a625d8ef8909761a2a7c5d85689717613126c5d86d293176163a745d8637951763efe645d867f91176199e785d85cf961762dbe685d8b7f92176197e705d8f77941763c3e605d849c90176130a7f9d8b5197e7611866f9d85fa93e76793e779d86e195e762f26679d864d91e7617c63eb0bdcec3004b73b17f135cec7ffc973b0c9339ced9a74a73b499d31cec30d4873b0c413ecec336cbb3b0adb36cec36ec9b3b16673acec77c4ab3b15f132cec26248b3b0ccd3ccec2c74b33b16ff34cec78b4197d499d86009c6763ea6519db00e9867615b6419d86dd9fa762c8e5e9d8af89ba761a2a4e9d8bd89da7619e6569daa8e83102cd3b0c01234ec7d4cf53b16d12d4edc044d53b1df1254ec3104e53b0dbb294ec5eecc53b17b1214ec30d4f93b0adb2e4ec376cd93b16a7264ec251ce93b2cd105e6552761802649d844e912763ea6789d8fff962768a5a689d8fbf9227619fe709d869b942762bee609d866790276173e7f1d8b6f97c7616726f1daf5693c76ff5a771da8f695c76ebda671dbb0e91c76e23a7b1d841996c761a266b1d86a992c7612a6731d859e94c7617ba631db05490c762cfa7d1d868a9747619e66d1daa8e934761882751d8bd89ca82aa3b16db328ec2f6c8a3b70113c8ec7b6cb23b17db348ec7a9c923b1f271ab25c476113a511da62698476a7da411daef69f8761aa65e1d84a99b876167a4e1da50e82f72ec3b0c012b0ec5c5ccc3b0a97230ec2b6cf43b083b2d0ec336cd43b087b1440528762fe2721d844e948763ea6621d8fff90876e96a7c1d86a997076841a6c1d8559930762cfa741db00e9507615b6641d86dd910762e8e781d8413960763be2681dabf6920763eaa701d8b449407616ea093eb00ec3004803b0cdb3ff6c2c9cbfdb16a737f6c31049fdb160d3bf6c5ec41b9957ed860099fb62d8647ed8af89efb62f625bed86209afb619b6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x48e3a7b1858fae1c72b512871c376cc1c708c72071c271cfec709b52fb1c5ad4dec7173d046a53d8edf46089cbbb1c2274aec708bf33b1c287c8ec70aef3db1c5a8cb6c70a8535b1dc8f496c717dd39b1c78fca6c71ff531b1cfc4c86c72b513eb1ce4c4bac71f1d36b1c376c9ac716673ab1c799caac709bb32b1c271c8ac708e73cb1c785cb2c70adb34b1c7b6c92c709b538b1c2f74a2c708e330b1c5fec82c709073f31c7e5cbcc70c7d3731cbcc49cc7171932f45d98e9d465663844e9998e3ea646638b619e98e3fea5a6395a89a98e3e3a4a6386ed9c98e2cce52638f339898e13f6426384e39f18e15b65c638f6d9b18e136a4c638b5a9d18e2ff6546386239918e178e446385039e18e184e586385f39a18e2e7a48638f8c9c18e2f4a50638bda9818e1066406384ba9fe8e16d25fa3852c8310adf471ff527d1cad44ef470ddb2bd1c271ccf4708e723d1c26d4f74716b52dd1c5cf4d7474a6505ee52e8e3ea673a3904094e8e3d4a63a386ed90e8e1a667da385339768e12ce5750b6d1c36ec9b4717bb3ad1d5d64ab470adb32d1c376c8b471ff53cd1c219cb347096734d1d5d449347455138d1c25b49d4551a38aff9868e2f7e41a3841682afafd470a0f2f51c33dcdd47082d0b7b53a8e2c7e76a38f9f95a8e105a1e3eb351c7ffc8d4716ff3d51c28b4177d5aa3925885e4ad5470c012551c7ffce54775ed2951d19f4c54769832151c5ec4f9471fb12e51d108cd9476c232651c3454e94709252a51da28cc94716ff2251d248cf1470c412c51dc044d33968a38fa99228eca4670a386689428e3be260a385dd9028e2f767f238f6d97c8e1bb66f2385bd93c8e194e772384b395c8eda466723a59191c8e2eda7b2384b696c8e1a666b238fb99008a96470c013991c7e24a6470b1d3191c270486470acd3e91c5d34ba47098d20115b48e3ea64d23a6219d48ef30655238fb9834caca471f532291d2374f247427d2c91c34ccd247176d393e5248e3ea6712386689448e3be2612386dd9048e17767e23856d9788e3db66e2386239388e16f67623b5119588e2f4a66238fb99188e3c6a4c42bd11c77acb447554505f55a88e3ea64a238fff9c88e1b4a522386999888e8e5a42238f169f08e3f125c238476832fad84709472611d7d74e8470ddb2a11c3344c84717bb0ef85108e3c4e782384939608e15b6682386ed9208e19b67023863d9408e2f766023a8c8877c2804734db3fe1c7fd4bf8715f537e1db70c9f870da53be1d2374af875cc333e1c5ce48f876c433de1c2904b7871f9d35e1c317497870b3739e1c77dca7870a9d31e1c3674878738a93ee1c29bcbb8731491d715b70e3ea64dc38b619d70e1a6655c3a13e9970e2eda45c386689e70e3be259c386dd9a70e177649c38bdd9c70e3f7651c3856d9870e3db641c386ed9fb0e2fb65ec38f839bb0e16f64ec385f39db0e2c2e56c38fcb99b0e12ce46c386e39eb0e3d725ac38fc49ab0e163a4ac38f709cb0e58d252c3866698b0e9fba42c385219f30e11c617b2ae61c5fc4d987089d2661c7d4ce98716c32a61c7eccc98708332261c3694f18748dd2c61c5ce4d1870cd12461c77c4e1870dbb2861c2eecc18717bb2061c2b6cfe871edb2fa1c376cde8717fb27a1c2c9cee8716a72ba1c28ecce870a0723a1c2f9cf68745512da1c7c64d687086d25a1c2e24e687430529a1cf594c687164321a1c30dcfa871fd52ea1c7cd4da870bdd26a1c7f04ea8717dd2aa1c26a4ca876c4322a1c5a7cf28769432ca1cc82c3cdd694384009250ec28671438b949450e6b36082eb0a1d55e482874e433f21c2444bc87163f3721d990c3e7d4e438ba99d90e3fa6564391a48e81acc871f232321d690cf4870983320c5690e17866a43864d9290e1536724385059490e3c16624386159090e4a927c438fad9710e7b220d18b621cf724135d4c438fa99d10eb706544384199910e1b4a4443a46e9e10e19a258438ef89a10e2f76484386ed9c10ecaba5043abac9810e8aa240438afa9fe0e12da5f83aaee9be0ef5ba4f83a6ee9de0e8dfa5783849c99e0e52e24783b6ee9ee0ea7ba324aadc1c7d4cd7071fff25c1c34cce707427d29c1c3344c7071df121c1c2eecfb0717bb2ec1c7b6cdb070ddb26c1c2deceb0709272ac1de60ccb0716ff22c1db9f4d3397983abac9660e2eda2564b4c1c7d4c930716c338c1c57c4a3070dbb30c1c2eec830717bb3f41c7eecbd070adb3741c7b6c9d070ddb3b41c5f6cad070cdb3341c78ec8d07173b3d41c57ecb50717fb3541c241c95071f073941c7a1ca5070c473141c2c9c850716a73e41c7f9cb90709173641c2dec99071efb3a41c2a1ca9071f473241c329c890716173c41c7e5cb10709473441c249c910709673841c371ca1070d153041c2494810750fd3f81d5d64be0715f53781de00c9e074b033b81c34ccae07427d3381c5db48e070cd13d81c7e24b60709e13581d740c10194b038fa99cc0e10665303867998c0e8aa2430384e69f40e12da160cae81c3004da07089d2681c7d4cea070d332a81d09f4ca07176d2281c2e04f2070cd12c81c7c44d2071f892481c2704e2071ee12881c7b04c20717192081d280cfc070dcd2f01d3f74dc071eb52701c5834ec070bdd2b01c5e34cc071e7d2301c31f4f4070b632d01c20e4d40716b92bd25280e113a72038b619480e3faa620385ee9080e15867c03b2019700e2f4a6c038ff49300e160a74038b5c9500e1ac608f8b201c2a9488070819041c5e00e18025803844e9a00e3ea648038b619c00e15c650038fb99800e1a66400385999fff62eda5ffd858e9bff62dda4ffd85a69dff6119a57fda9fe99ff619a247fd8fc49eff613c25bfd84e09aff6101a4bfd8f5a9cff69fba3206a9fec3004c7fb0c4121fec78d4fbfb17532efedc3f4dbfb55dd26fedeb74ebfb4ddd2afed6bf4cbfb0ad122fed07f4f3fb08e32cfec5eccd3fb0a8324fec2ce4e3fb66fd28fec2f0cc3fb3127064d507f6113a7efd86ae97bf63d266efd855293bf68dfa76fd849c95bf61186) (ReplayFast.packedGroup 6 0xddb2ab9c20eccae71f0722b9c2c9cf2e716a72cb9c5d9cd2e7169724b9c2a1ce2e7094728b9c2a5cc2e76945068a505ce18c60d32bf39c7bbcbce74f8d3739c78649ce71ee93b39c2464ace7086904ae599ce2fe246738fa99e9cecd265a7386629a9ce2dca4a738f449c9ce2f1252738fe2989ce184a42738b129f1ce1b125c73a0ec9b1ce3be24c7386dd9d1ce177654738bdd991ce10f64473856d9e1ce3db6587386ed9a1ce10764873866d9c1ce3c7650738b9d981ce120e40738f839fece3d0e5fb385e39bece164e4fb384339dece2ece57b38b4b99ece2cae47b385bd9eece3e8e5bb386139aece194e4bb38b0b9cece124e53b384b398ece152e43b38b5c9f6ce1a665db38fd99b6ce3c6a55b2a6d9c77aceb67349f05f5556ce3ffe65b3b959916ce41f679b3869b966ce2bee69b385cf926ce165e71b3869c946ce2fea61b3b2ae906ce17e27eb3a55997ace3c866eb386e193ace193676b384cd95ace141666b38f8591ace3c967ab385c596ace16126ab398d48b7f2956734b706005cace3ffe52b38f0698acebc6642b38fbf9f2ce19fe5cb386679b2ce173e4cb38b6f9d2ce177e54b38597992ce3dde44b3869c9e2ce2fea58b3844e9a2ce3ffe48b3b3999c2ce145a50b38fe6982ce2dfe40b3865f9fcce1b1a5f3385319bcce17ba4f3384899dcce1aa65733840e8acc2ce671fff2399dc4ccf66716ff2d99c2274d66717b52599c2074e6676d332999c3634c6670a632199c2f74fa672b312e99c244c1aa56d33844e934ce3ffe7533b269954ce1226653385ee914ce127e79339e08964ce1aea69338b5e924ce2e7a0b52b899c2614a26754c13099c3274826747c13f19c260c95b15e338fa99b8cea0b24e33858e9d8ce2bea56338bb9998ce11e64633a2699e8cec9a65a33b4499a8ce16724a3384009c8ce17e25233a619988cebfa6423384409f0ce19025c3386849b0ce116e73c0a619c2004e86717152a19c7974c867089f2219c7b7cf0670bdf2c19c30fcd06708df2419c78bce0671f6f2819cb4acc06728e72019c2614ffa7098314b357f4ed9a66fd3a9e993f4e3cee77d38fc795f4e2f3e67d3862f91f4e3cbe7bd38f4f96f4e2ede6bd384c28a4aa97a71df739e9dfb4c141d53d3860098f4e696e43d394b89f74e8ba65dd38b2e9b74e3fee4dd38f5f9d74e3cde55d394e59974e2f2a2d2aa2e9c3004f3a742d32ce9d7a54d3a766d324e9c3414e3a70bb128e9c3104c3a70a4120e9dbd04fda708012f69c2fc4dda70d912769c7e44eda70a772b69c2614fe4166d3840091b4e17e27ad3a51096b4e1b226ad38fc892b4e3c0272d38b3b94b4e14ee62d384429fc8285a708013e69c2ca4b9a717291acd5b34e169e4cd384cf9d34e10fe54d38b7b95542c9a73e17044e5134e180278d3844e9634e2d8668d384869234e131a70d386c69434ee1fa60d386ca9034e16467f5386c997d4e1aa66f53bfc893d4e2cfa77538f3e95d4e3d7a67538fec91d4e120a7b53840696d4e16726b53844892d4e42ae7353862094d4e104263538bd090d4e2c627d53ac299754e8ca66d53b2a99354eaaa6755384cf9154aaaa7625328a95954ea0a61636a2a9d454cf2a70b4f2ca9c21fcd2a716f724a9c5efce2a73bb10fd75454e2ea66153af299054e10467e538611973d2bca72d2b3729c5a3c9ca70aaf3b29c29bcaca70c773329d7f54d1494653a8c99e94ea0a65a53b1299a94ed8a64a538f379c94e19aa52539ce0834d2c4a7179f2129cc10cf8a71eaf2e29c24446ad16c5384009314e9f26745385949514e2e52645384549114e176e7853a3ca82e3ab0a709af3429c7fbc90a71f693829d7f547aa550538b6b9814e3dae4053856b9fe4e19aa5f9384429be4e3ed23292a7c9c5d4cef275b932bc9c240ccf270d0323c9c77dcf7273cc3053756e4eeb266b938b3b92e4e10ee7393863b94e4e14ee6393848890e4e89327d9386d49764e51e26d9384619364e1a4a2fa8bac9c3004ab2716c332c9c20348b2721573cc9d7f54b3270c4134c9c208493273bb138c9da294155d51938fff9864e169e4193846f9fa4e133e5e93843f9ba4e1a5e4e938fd79da4e165a5693869c9e88acd277d8d2349d5274f5276aa32d49d9a8cd52740932549da24ce52716d12949c25b4c5271df12149cb22cf9270dbb2e49c2eecd9270adb2649c7b6ce9270b272a49c2decc9271f472249c329cf12716172c49c783443ad6893a8499224e14fe70938f16822faa1270a2d3049c7f34137d4093a9f19fc4efd465f13a8d19bc4ef5c64f13ad899dc4edc26571385a799c4e11be471384cf9ec4e10fe5312ad89c797cd6270bff2589c20bce6270c3f2989c2fd4c62717392189c5fc4fa2759132e89c2624da271df12689c36ecea2717bb2a89c2b6cca270ddb2289c5a5cf227094735f15644e922669138ffa93a8a92276a593889c7c74a2270d153089c599c822709253f09c2b6cbc27169722f15b84e105a4e1386a79d84e3d3e56138baf9984e3d7e46138b9c9e84e17ea5a138bf89a84eefc64a13b6099c84e131252138ef89884e2f76421386ed9f04e128e5c13b6d183452d8270c012609d1544e8270ddb2a09c276cc82717bb2209c77c4f02715f12c09c3344d0270ad12409c3104e02720812809c33bcc02708212009c3684ffc70c1f2ff1c2214dfc773e327f1d3d8cb9c577e38fa995f8e106667e38bb691f8eefd27be3b9f196f8ed4b26be3868a92f8e124a45e2b9f1c7fd42c7d53e38b6898f8e12da43e38ef89f78e1b765de38bdd9b78e15b64de386ed9d78e10ce55e384b39978eaea24550a2f1c3004f3c717f12cf1db68cd3c71df124f1c57c4e3c70cd128f1c2b44c3c7098920f1c5b44fdc716892f71dfa8cddc751a32771d2e8cedc77ed52b71c2084cdc70da12371d2b8cf5c71eb72d71c28dcd5c7082d0b1b52b8e113a72e3b67194b8e3e3e62e385f790b8e110a7ce3b7d193a8ab9c770e3044e5b38e3ea64ce3bb319d38e1b4a54e386999938e166644e3bbb19e38e105a58e386779a38e130a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5a6b8b4b9a9ae194e4a6b8fcb9c9ae124e526b84b3989ae152e426b8f069f1ae97965c6b85919b1aeff964c6b8b5c9d1aee556546b852e991ae2cba446b84119e1ae1846586b85119a1ae17a6486b8ef79c1ae10fe506baf55981ae9756406b8f5f9feaea69a5fab8fa89beaeb8a24fab84009deae17e257ab860599eae3c9647ab86c09eeae16125bab84ea9aeae11626cf4a5d5c2274e7571f5329d5c25b4c757098d21d5c218cfb570a632ed5c2c74db570d9526d5d1544eb570d332ad5c2f74cb5716e522d5d0764f357540b2cd5c23ccd3570d5324d5c79f4e3570cd528d5c7f64c357090520d5c79bcfd576f93058f57aae3f726eabbea593aae3e5676ab84b695aae10c666ab8f0591aae8aa27aab85e596aae184a6aab845792aae1b520918b955c3004a557089d3155c7d4c855716c33e55d94acb957096d3655c2634995708633a55c298ca9570b1d3255d154489570d333c55c2f74b15716ed3455c5b94915741d93855d502ca15708f33055c7af481570d533f95c79f4be571fd93795c24149e57080d3b95d614cae570d553395c31048e5708213d95db0acb6577d2b3595c282c96570dcb3995d0caca657176f3195cdec4155d432baa6a82462fa570b6b2e95c7dacda57095b2695c2ed4ea5731192a95cf6043d5d652bb615914aeb056792bab15964ae6232692b844f924ae3d3e712b84cf944aeba9a612bbb15904ae14167e2b8605978ae3c366e2baf39938ae6da22342bb15c29ac7645562b8400998ae12b6462b85ad9e8ae14165a2b86859a8ae1b964a2b85359c8ae1216522b868d988aebce6422b8b8a9f0ae3e2a5c2bafc6824d2d85708012615c5d4ce8570b292a15c22a4c8571f8f2215c263cf057488b0bdc560ae2ea6682b8bb7920ae3ede702b8577940ae19de602bb766900ae4e561fd2bfe5c7d4cbf971fc537e5c318c8f154fcb8fdc9df2e2e5657cb8f9599f2e141647cb8f059ef2e18165bcb8f0d9af2e17965e72a5e5c2274e7971f5329e5dd2d4c797095321e5c2f74fb97540b2ee5cf044db976c6d26e5cf49c1a6575cb85f89572e2fe265cb844e9172e2ea679cb8b289672e19a269cb85689272e131271cb8b689472e3d1261cbb74a9072e17ba7ecb8f5e97b2efa966ecba96593b2e168a76cb8fc795b2e113e66cb8bb791b2e3d3e7acb84cf96b2eba9a6acbb96592b2e1346362ab965dfc2c3f7152cb8ba998b2e3ea642cbbea59f32e3fa65ccb84ad9b32e16b64ccb85059d32e1a1654cb86e59932e2e5644cb84859e32e165658cb868d9a32ede9648cbada59c32e164650cb9ea89832ee96a40cb86ed9fd2e8aa25f4b841999fa2de97098f27a5c7dbcee970aef2ba5c33bcce976ecd23a5c2574f6970b95147356d2e10026b4b863c92d2e3f72734b859494d2e558e634b867c90d2ee9165e72bea5c5d4cba971fff36a5c7f0c9a970c233aa5c288caa971def32a5c7afc8a97534d3ca5c7ee4b29708ab34a5c32ac92970d0b38a5c7c2ca2970c1b30a5c7bac8471414b8bf89f92e113a5e4b8fa99b92e8cfa4e4bb6119d92e9896564b86689992e15a2464b84c49e92e2da25a4b8f449a92edd2a4a4bbb0e9c92e17ba524b8b899892ee96a424baecc9f12e15665c4b84199b12ef99a71cca625c7d4ce8971df12a25c36ecc8970bbb2225c5eecf097087b2c25c2b6cd0971edb2425c376ce097083b2825c336cc0970b7b2025c7e5cff1709272fc5c259cdf170a9727c5c83ecef170d152bc5dee2ccf17176d23c5d0a341a657b8b860096e2e3ea66b8b858e92e2e8aa2738b867994e2ea11a638bbcc190e2ea1c271ccbec5c2fc4bb17175336c5c240c9b170d033ac5c5f4cab170b3732c5c77dc8b1709c33cc5c326cb317099b34c5c282c93171f0b38c5c792ca3170b8b1efe5862e3be2418b85dd9fa2e2f765e8b8f6d9ba2e1bb64e8b85bd9da2e12ce568b907d87e22cd1709ed2345c335411e97a8b8bf896a2e3ea66a8b8bb392a2e3ece728bbaf694a2e15b6628b8f6d90a2e1b767c8b8b239722e2cce6c8b86339322e95221df0ba45c2004a91717153245c7c548917089f3c45d7e34b11708df3445d1b543fdd488b910387f4ae1171df72845c29dcc11725c72045c881c5f017f0b8b9597c2e3e566f0b850593c2e3c16770b84ad95c2e2cd6670b988c91c2e3d3e7b0b84cf96c2eba9a2e22b585c7fd49617510b3985c5d9ca6171f673185c239c86170ae73e85c2b6cba171edb3685c376c9a17083b3a85c36ecaa1716473285c369c8a1716673c85c319cb217167b3485c7f6c92171df13885d7a442be1510bb7f99842e1b76410b85dd9f82e2f765e0b8fdd9b82e10f64e0bbe489d82e15b6560b8f6d9982e1bb6460b8bed9e82e10765a0b84339a82e2d2e4a0b85bd9c82e3e8e520b84a39882e12ce420b86e39f02e152e5c0baa059b02e1a2a4c0bb8799d02e19a2680aaa05c5fc4c8171f532205c5e24f01716252c05cd9a41639680b8bf89202e3ea6700b84c49402e3d12600b858e9002e8aa27ff38bb997fcea7da5750b7f9c5fc49fe7089d3bf9c77c4afe715f133f9c33448fe709893df9c5b44b7e71e8935f9dba5497e70bdd39f9c7ff4a7e775f331f9c2b6c87e717473ef9c7b1cbbe7171736f9c23549be77f4506a95d7ce180255f38fa9997ce19b645f3863d9e7ce10ce59f3a8c89a7ce188249f384d09c7ce1b4251f3b779987ce163a41f3850e9fbce11e65ef38bb992092dde71e672779c259cede71edb2b79c376ccde71f472379c271cf5e708d50f5a56bcea0b24d8cb579c7ffc95e71f7f3979c33fca5e70d373179c57dc85e70ccf3e79c2e7cb9e716df3679c5bfc99e731193a79c256ca9e70b5b3279c282c89e70d0b3c79c372cb1e7090b3479c346c91e74b733f395c3ce180250f3844e983ce3ea640f38b729fdce3ee65f7386999bdcec18a4f7385ee9ddcee96a57738bbe99dce3ffa477384319edce2d665b738f5a9adcea18a1f88a5b9c2b44e6e71fc529b9c77c4c6e70dbb21b9c2eecfae717bb2eb9c21ecdae70adb26b9c7b6ceae7) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4fbb85f69deee1a6657bb859999eee1ada69daa3ddc2004f7770c012dddc5fc4d7776d3b25ddc2b6ce7770dbb29ddc591cc777082721ddc77c4fb7715f12eddc5944db770db126ddc7ec4eb7717b12addc7c24cb770a7b22ddc59ecf3771e7b2cddc7b6cd3770ddb24ddc5f6ce3771f3b28ddc77ecc3770d0720ddc7a9cfd7709db2f5dc5c9cdd770807275dc7f1ced770c412b5dc5834cd770a41235dc7b44f57716c12d5dc2f04d5777cbb255dc5c54e5770c95295dc5d7cc5771f6f215dc78b4bc717cbbaaa8972eef5ba6cbb8f16932ee146e74bb860f952ee2c7e64bb8ba9912ee3ea678bb8f88962ee649668bbab9d922ee1b4a70bb8699942ee166660bb86b6902eef9327f3b99c197cee2e866f3b854193cee3fa6773b9cb382f0aae77089d339dc34548e777c993d9dc790cb6770c39359dc28e496771719399dc2164a6770819319dc23f4867733833e9dc7df4ba77161d0b665b4eec27617f0a69dc5fc4ea7709d72a9dc227cca77179f229dd5774f2771e9f2c9ddf0ecd2775e3b249dc57c4e2770dbb289dc2b6cc2770c7b209dc33ecfc775c3b0f84578ee18026e3b8bf8938ee1b62763b8bd8958ee3e12663b863d918ee2cf67a3b856d968ee1bb66a3b86dd928ee13b6723b8ef8948ee1882623b8b28908ee3da263d8be1dca4acd9a55c3b86009b0ee113a4c3b86d89d0ee2fda543b8af8990eec4d2443b86dd9e0ee15b6583b86639a0ee164e483b8b539c0ee122e503b8b06980ee3d9a403b8bbe9ff6edfb65fdb8f50828d2dfb71ec927edc9f84843577db840095f6e17e267db8b4091f6e3d027bdb86c896f6e3f226bdb848492f6e3bee73db8ffb94f6e3c0263db867b90f6e3c5a7ddb85c29776e16727f20b6edc20049bb71e193aedc2ba4672555dbbced87ebacbb70dc322edcc524faf179db84619676e3ed27ae0b4edc57cc93b7169f38edc357ca3b7080130edd1b6c83b70b293f6dc5ca4bdb708a9376dc7d5c9db70b8f3b6dc263cadb74b5b336dc5b148f2946dba26d9eb6e166e5adb854e9ab6e71524adb864d9cb6e153652db8b4d98b6e133642db85059f36e3c165cdb86859b36e3e164cdb8f259d36e199654db8be59936e1716403ca26dc207cf1b70c37346d5636e13c61792b46dc200491b71753386ddf264a1b744a5306dc5d0c81b70d813fadc7f4cbeb70ae913355bd6eb9d217f0a7adc5fc4eeb709b12badc2a944211675b93358c4628eb7089d3dadc28e4b6b70af335adc7df410314b5b84009cd6e1652535b8b9498d6e1152435b84c79f56e548e5d5b85dc9b56e4f360bcaa6adc2fc4eab717532aadc3514cab70b4522adc797cf2b7099f2cadc5fbcd2b715f324adc5f8ce2b70dc328adc5fe4c2b728b1064d5056eb8b61f52bf2dc5fc4bcb71f53372dd316c9cb7431b3b2ddd06cacb71f09332dc31ec8cb70a7b3d2dc25ecb4b70adb352dc7b6c94b7083b392dc591ca4b71667312dc319c84b70b973e2dc3454b8b70da5362dd886c5dd54c5b8bf89d16e113a545b8fa99916e2d86445ba2cd9e16e1192585b8fa49a16e2e92485bb1cd9c16e9636505b858e9816e2cce405b8f339fe6e15b65f9b8f6d9be6e19b64f9b8bfd9de6e120e579b8ff399e6e2f0e479b910d9ee6e2e325b9b8bec9ae6e3c4a4b9b861c9ce6e16fa539b841982b0ac737089d21cdc7d4cfb3716c32ecdc3454db37791926cdc591ceb3708332acdc2b6ccb3717fb13535166e1802799b8bf89666e113a699b8fa99266e2d86719b8f849466e18f6619b853d9066e2cf67e9b8f3d97a6e12f66e9b856d93a6e3db6769b86ed95a6e2fb6669b841d91a6e19767a9b8b7d96a6e190e6a9b8b2392a6e1b4e729b8b3394a6e3e76629b8f5d90a6e1a0e7c9b85239726e18ce6c9b840b9326e110e749b84039526e172e649b8b8c9126ece36789b868a9626e154a689b86d29226ec436709b85389426e1a66609b858e9026e17027f1b855097c6ebeb26f1b8b5993c6e7a62771b856195c6e1aba0d68b38dc7d4c8e3716e53d8dd906cb6374ab3358dcb06416394b1bbd0d9cc6ec836531b910d98c6e76020da6a18dc7d4cfa370dd12e8dd146cda373057268ddf86cea370ddb2a8dc2eccca371f870f125146e2fe2791b8f849646e18f6691b853d9246e15b6711b8f6d9446e170e611b8b339046e18ce4e1abf0dc5fc4bc3708c9370dd728460ad4e1b8fa99d86e1ba2561b8f129986e1066461b8f36885d2f4371f532d0dc2eccd437641b250dc7894e4371fa7290dc20ec108d621ba14887d4a843716a50f495f06e134a5c1b97879b06e1a2a4c1bb20d82c72e83779192a0dc79b4d631641bbf8887d4a88372a070fb55e06e17e2581b8bf89a06e2ea6481b8b849c06e1112501bb3399806e3de6401b84f99ffae2be65feb85329bfae12ca4feb8bb29dfae11ca57eb867299fae17ea47ebb5799efaeb3d65beb85079afae3cbe4beb85ff9cfae2bfe53eb8f5b98fae3fa643eb84ad9f7ae2eb65deb85059b7ae3e164deb8b459d7ae16963dfcaaf5c5fc4cbd71e8922f5c5e24f3d70d8930c5567aeb5e669ebb585927aef51671ebbec5947aec9d661ebb575907aebdd67eeb845b9e5aabdd708013775c2fc49dd717533b75de5acadd709613375c35848dd70d093d75c7f4cb5d72e0d04ad5abae10024aeb8b409cbae3d0252eb8ffb98bae5f0242eb853b9f3ae12b65ceb85ad9b3ae14164ceb86859d3ae2e5654eb868d903aac9d70ad12275c77c4f1d70dbb2c75c5eecd1d7736b2475c2b6ce1d70ddb2875c5a5cc1d709273fe5503ae2fe27f6b844e97dae468e6f6b92e393dae1646776b8b1e95dae12ba676b8f5e91dae17ba7b6bb9b596dae3be26b6b866892dae3d126e94b9b5c36eca6d70bbb31b5c5eec86d7087b3eb5c2b6cbad71edb36b5c376c9ad7083b3ab5c5a5caad71f9732b5c259c8ad70a9725e55e5ae2ea6596ba0a59a5aeeb96496b8ef89c5ae1b76516b85dd985ae2f76416b843d9f9ae15b65e6b8f6d9b9ae1bb64e6b841d9d9ae19b6566b8483999ae3e0e466b8f439e9ae164e) (ReplayFast.packedGroup 6 0x1e7b34d3c2b6c934f1edb38d3c376ca34f17db30d3c36ec834f0c073f53c2e1cbd4f16473753c209c9d4f1e273b53c599cad4f1f3b3353c77ec8d4f0d073d53c795cb54f09db3553c7f1c954f1df13953c57c4a54f1fb13153c5ec4854f1f1f3e53c3104b94f0a413653c7b44994f16c13a53c2f04a94f0dc13253c2fbc894f08853c53d0c9cb14f16e53453c2ce4914f1f533853c5b0ca14f29713053c3694814f0d333f93d5c9cbe4f0caf3793c2d649e4f09b33b93c7e0c5f2157278f9f99c9e1ada472799c19ec9e75665b2786d49ac9e74264b2785419cc9e43a65327b3ad98c9ea2225e4ca193c3454fa4f17392e93d349cda4f792714b85349e3ea675278f129549e1766652786d99149e67061f3ebc93c2004b24f1f533493c2894924f0d333893c2fb4a24f1f113093d989c824f57013f13df264bc4f0d813713c33949c4f31193b13c2844ac4f3c0704ad5989e3c86475aa313c36c4f44f15f12d13d75ec1b756a27a9139289ed12649d8b913c906c2fe1522786009889e2fe24227af639f09e8b8e5c278f849b09e18f64c27853d9d09e2cf654278f3d9909e12f64427856d9e09e3db6582786ed9a09e2fb64827841d9c09e1b7650278b239809e3c4e40278b339ff1e3d765fc786839bf1e13b64fc784039df1e172e57c78ef899f1e2be247c7868a9ef1e13a25bc790409af1e18824bc7b3749cf1e154253c7859c98f1e52e243c78fa99f71e77365dc78bec9b71e2e324dc785129d71e1a6655c79fa79971e11e6171ca2e3cc15cf38f0ddb2ce3c7fecd38f0b0724e3c249ce38f096728e3c305cc38f2fd120e3c5ce4fd8f308f14b857b1e2fe26ec7920d93b1e2fe276c78f8495b1e18f666c7853d91b1e12f67ac7856d96b1e3db66ac7841d92b1e2cce72c7863394b1e172e62c7be6390b1e82b62970be63c24e4b98f415b06b75b31e2be64cc7a27d9d31ee68e54c7bc639931e3f1e44c7a5a38267af18f08012c63d1d1cd18f0b292463c5ca4e18f1f292863c22a4c18f1f572063c2edcfe8f16cf2fa3c2f3cde8f099d27a3c2d3cee8f0a2d2ba3ce01cce8f0d651ffd51d1ef50e7b47b5a396d1e16727946b5a3c28b411bd4b4785169ea1ae68f17f129a3dc044c68f468721a3c36ecfa8f17bb2ea3c2b6cda8f0ddb26a3c31ecea8f09272aa3c259cca8f2fd122a3dae1c3e1179478bf89651e170a6947bfc39251e3e127147863d9451e14f661478b3d9051e3cf67e4784bd9791e15b66e478f6d9391e1bb676478bed9591e1076664786dd9191e2c8e7a478f139691e2cce6a4786839291e18ce724784ed9491e100e624785cb9091e3be27c478af89711e8d0e6c4784e89311ecd0e7447ab439511e870e64478b369111e163a78478f8e9611ec4366847868a9211e7e9e704785169411e2c6e60478b7b9011e6fe61faebfc3cc15cbf0f0ddb37c3c7fec9f0f0b073bc3c249caf0f096733c3c305c8f0f2fd13dc3df61cb70f438735c3c5fb46b1d4b87844e9ce1e19265387857998e1e1afa0bcca1c3c28b43c7d7d878fa99761e2cda6d87bf7d9361efc367587b58c9561e8db26587858e9161e2be279878b729661e106669878bf69261e5e1e718786dd9461e15b661878f839061e3d0e7e87848b97a1e2d726e87991593a1e145a7687aaed8287aad0f0a2d043f59a1e145a17bea343c960418017a87b77d96a1e170a6a87859c92a1e850e7287b14394a1e13ae7f06b143d37ecfbf5428784009f21e2ea65c878b8a9b21e3e2a4c87844f9d21e3dbe5487849a9921ef802448785359e21e3cd6588784b59a21e1416488786859c21e1616508784ad9821e2d3640878b2d8d3eafe0f41072f83c5a7cde0f166d2783dcfecee0f0c012b83c5fc4ce0f1f092383c31ecf60f0a7b2d83c59ecd60f0adb2583c7b6ce60f0ddb2983c36ecc60f16672183c341cfa0f0c672e83c276cda0f1df12683c57c4ea0f0b1d2a83c2744ca0f16312283c3104f20f20812c83c5ec4d20f099f2483d356ce20f621b2883d894cc20f1e431dcd5041e2d3e7e078b369781ec40e6e07982b9381ed632760786ed9581e2dca66078ffd9181e160e7a0784b39681e182e6a07858e9281e2fda720797879481ec4a6099eb103c3004840f17f13e03c7c24b80f0c7b3603c29ec980f167b3a03c79eca80f0adb3203c7b6c880f0ddb3c03c5f6cb00f0dbb3403c599c900f0d073803c319ca00f09db3003c201c800f1df13ffdc57c4bff70b1d37fdc5c649ff709d13bfdc3104aff717b133fdc2a848ff709a13dfdc267cb7f7621b35fdc5f64c4a54bfbb10d83452e7f7305729fddac64c7f70ddb21fdc28948db17dfb8400977eeaaa26dfb8f0092f4a9bf717f13afdc3744abf71df132fdc36ec8bf717bb3cfdc2b6cb3f70ddb34fdc31ec93f7092738fdcbf44a3f71f0930fddfbec83f7166d32465fbee8db25efb84129ac62ddf71753277dc2974edf71fc32b7dc208ccdf708b7237dc7fdcf5f70b932d7dc216cd5f7165b257dc282ce5f70b0b297dc302cc5f71fcb217dc25acf9f70b852e7dc2004d9f70b39267dd9944e9f71e192a7dc3604c9f70d21059a513ee2ea678fbbbed963eef6f668fb852e923ee2cba70fb8fe1943ee104660fb85e9903ee116e7f7b8f5f97dee9bba6f7b85c993dee2cb6777b858595dee12d6677b8b9c91dee4d463daabdbdc2004b6f70b8535bddf5ec96f70b2939bdc5ca4a6f71f8f31bdc5b3c86f76ddd1c035f5ee16726d7aaebdc2b6cda756d7b8400935ee2ea6757ba69d955eee4f6657bb449915eeb4f6797b8b8a965ee3e2a697b8f6f925ee2ebe717b846f945ee126a617b93d5905ee14d67e7b84b5979ee17866e7b8505939ee1616767b84ad959ee2cb6667b8629919ee10a67a7b8b998901ab4f76cd3353dd7a5494f768e13c705c9ee1802527b8fa9989ee8cfa427ba3dd9f1ee5fa25c7b9a239b1ee1bb64c7b8bdd9d1ee3be2547b8af8991ee2ca2447b8b189e1ee3f62587b8bd89a1eea322487b86209c1ee18f6507b8520981ee3da2407b856d9feee2cce5fbb8f8e9beee2e3a)))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2a473f9bcce042bd15f379dc09bcde3d8a4f37854d9dcde4f365f56ab9bdbd5c2ea56737844e91cde3ea67b37afeb96cdea46e6b37b49b92cdeb26e7337bc9b94cde3be2633786dd90cde10f67d37856d974de10766d378bb3934de2d2e7537854b954de17ba65378489914de82e674b4bc9bc3744cf195937bb5099e32d26f089d249bd19f4e26f75ed289bdd3a4c26f55eb209bc2f74fc6f781b2f1bc2b44dc6f4fd5271bc324cec6f09e52b1bc77c4cc6f0bed231bc36ecf46f087b2d1bc2b6cd46f083b251bc595ce46f0a971fd6548de113a62378fa9908de2be27c3786dd970de10f66c37856d930de107674378593950de2d4e64378bb3910de2d2e7837854b960de17ba6837ba5a920de18c670378f31940de1a6660378b06900de12267fd7a56b8354abfaf089d37ebd575c3ea54fd7844e9df5e3ea657d78f7999f5e14ca47d784b29ef5e62325bd784ad9af5e1ab64bd785059cf5e3c1653d78b9598f5e2d5643d78fcd9f75ebeae5dd7853b9b75ee1ae4dd78bfc9d75e2cee55d79a809975ebcae45d786ed9e75e2cf659d784cb9a75ec5ae49d78af89c75e1b7651d7843d9875e15b641d7841d9fb5e164e5ed78b539bb5e2ece4ed7854b9db5e2c1a56d785ee99b5ee96a46d78f899eb5e18c65ad786a99ab5e1a664ad7b3c69cb5e2cfa52d785f687b32c5af17f1216bc26c4f9af0bb12e6bc7c24d9af781b266bc7f14e9af09e511c15535e18ee64d78af49135e154a78d7850c9635e2f5268d7843b9235e3e72255ab86bc2b8ca1af0a13306bdda8481af1f8d33c65fd5e12220c90afabdad5c17716f578fd293d5e2e4a77578fe995d5e770267578f5191d5e15367b5793cd87ee2b6af0b3925ab5ad5e2c7a1fb8a5abd4d5ce6af6657357054d5e193a4156b1abc26dc86af6d573eabdd55cbaaf17652e8b5b55e1ae24d5785b285dc2eaaf084b2aabc312ccaaf0a4b22abc282cf2af0d0b2cabc2c2cd2af1e1b24abc5a6ce2af096b3e025455e2fe26157be0b87d4a82af1df53f2bd995c8cad5e57844e9b95e1ba24e57bb509d95e3be256578f8990732ccaf176538cb5195ea0ae7a5785b29695e190a6a57ac2b9295e193672578b4d9495e1336625785059095e1a167c578f859715e2d966c578be59315e3cd6745785c59515e2e6a64578f1e9115e2c3278579d60857a2b0af0dc3342bc2f0c90af3b81382bd2104c72d5057abcb9815e17864057841e9fe5e187a5f97848c9be5e10564f978f859de5e1ad61734abcbc5a6ccf2f0d0b23cbc5f2cf72f1e6b3d4b56e5e18026b978bf892e5ef9227397b08894e5e9a227596b1cbc5d0c5f0143978b959f65e19365d979391821e2db2f0a0b26cbc372c1231759786ed9565e2be265978ef89165e2cf679978b689665e13a269978f849265e3d620c40b8cbcc464a32f095b30cbc2d6c832f0a0b3f4bc342cbd2f0dcb374bc29ac9d2f0d1b3b4bdea5cad2f6ca104ae59a5e3c324697843e82cd2f52f09192d4bc78f42e696a97841a83102952f17dd394bcf544a52f0b23314bc798c852f0a773e4bc21a4b92f0879364bdb56c12314c978ef89d25e2da23756aa4bd3f9c16a564978bf89125e3ea678978b3d9625e12ce689784cb9225e56a270978b8e9425e3cda609784b69b05a812f65173b8b5fc5e14165f1786e59bc5e19364f1791a987862ee2f17f12b8bcd9ccce2f3fd3238bd385cf62f1df12d8bc57c4d62f0ddb258bc59ece62f0967298bcad44c62f171d218bc2624fa2f08c90f845745e19ca6d17ba8b8c4629a2f250904ad5d45e12b6551792848829aca2f5e1706005145e2fe279178f639645e138e6917856d9245e1bb67117863d9445e12ce611795a89045e2e3a7e1785b6884a2bc2f1fa1370bc218418814e1784739d85e112e4816ab0bc5fc4cc2f1f53230bc5d9cf42f08e72d0bc2b6cd42f0ddb250bc599ce42f167b290bc265cc42f2b51210bc5c74f82f0b6d2e0bc35b4d82f3b510f845305e15d20d80ba0bc5d4ca82f17d3320bc2cdc882f1df73c0bce2a4b02f3e0d10785a05e3dd2095ca40bc2274e02f4fe7280bd8444c02f0b53200bc26d4ffcf0db52ff3c5df4dfcf16bd05ee53f9e74c6089cbbf3c2f74afcf1fa3069959f9e180247e78bf89ef9e44965be7a9849af9e3be24be78af89cf9edeb653e786d898f9e3d6243e7b58c9f79e2bea5de78b189b79e2e924de785189d79e148255e78b609979e1b8245e7acf39e79e2ffa4fa6acf3c2ce4d3cf71e724f3c5ff4bdcd71e78fa99479ee5b261e785769079e10667ee78b599519abdcf17533773c7d4c9dcf0c753b73c35b4adcf0b593373c34cc8dcf64d33d73c7eccb5cf26173573c2b8c95cf58533973df39ca5cf0c233173c21fc85cf534d2e7a5f39e2ea65ce7bbb39b39e89ce4ce7862e9d39e120654e786819939e2fa64792a273d439cf1cf57672c73c353cd1cf0b4f2473c5a3ce1cf1fcd18a15439e17e260e784849039ecf1a7f678b7b97d9e18ee6f67866a93d9e11864050bbb3dfb34442d576785f899d9e2ea647679bd59ed9e845a5b67afea9ad9ebace4b6786a29cd9e168a53678bf798d9e2c5e43678bfc9f59e74262012aeb3ceec4dacf21ab26b3c7ebceacf262b2ab3c9caccacf38d71f905159e2fe279679d2b9659e5fa2696786ed9259e13b67167855d9459e2f766167858b9059e3be27e678af89799e6eae6e67abd39399e180276678bf89599e3ea66667ae2c9199e88ce7a6786d89699e44366a6784d89299e1192726785189499e2e3a62678b609099e3cce7c678f6d9719e2f0e6c67b2339319e106674678f599519ee96a0992b233c865c3c4944678bf89e19e3ea658678f849a19e18f64867853d9c19e15b650678f6d9819e2cce406786339fe9e2e3a5fa785669be9e2ee60a1ca7d3c78d4ef4f0bf523d355e9e1a2a67a791258821a8f4f0c013dd3c5fc4b74f6cc735d3c283c974f1e5f39d3c2ffca74f15ff31d3c20bc874f1eb73ed3c30fcbb4f6a2736d3d19f49b4f73473ad3d189cab4f1f0932d3c31ec8b4f0a7b3cd3c59ecb34f) (ReplayFast.packedGroup 6 0xadb3097c7b6c825f16973f17c7e5cbc5f0d333717c58949c5f08633b17d42347aa1562f99fd87d4acc5f2f292de7518be3c967a2f86a5968be14166a2f8685928be1b96722f8485948be1a3667ceb117c5fc4845f1f533e17c7c24b85f0a313617c25ec985f083b3a17c2e5ca85f0d333217c218c885f1e6d0f465e0bee9d26268ac17c5c5cd05f0a972417c2b6ce05f083b2817c336cc05f0c7b2017c21ec94a17fcfa33e8d802bf9f560f37e7c2694650d4fcf84439df3e2d0e57cf8f5c85de2cf9f1e1923e7d6f3c5ead7bcf846482872b79f080135e7c7864979f3f29260b5cf3e113a53cf8fa998f3eebda43cfa33e9f73ee9d25dcf86999b73e2be24dcf86319d73e1b7655cf85dd9973e10f645cf856d9e73e3db659cf841d9a73e3e0e49cf85439c73e152e51cf8f5c9873e16a641cfba5a9fb3e69561778af67c7fd4ee2d6ecf864293b3ecd9e2a46bb67cce04ad9f314923a759b3e2ea646cf86e59eb3e2f965acf85059ab3e1a164acf85559cb3e2d3652cf9f0382fe2c59f44cf0ef850b3e19367ccf8b4d9733e14166ccf86859333e3c3674cf8be59533e12ba64cf8b7487862899f59f10bf85e33e2fe258cf982b9a33e2da21f08a467c2004e19f1e192867cecac2bd160cf85529033e9eb67f4f868a97d3e2be26f4f9d988251a9e9f64973ba7c376cae9f17bb33a7c225c992d474f84009ed3e2e525b4f8f948b81ad69f0b2925a7c5ca41431734f84499bd82a69f080131a7c2fc4869f17533ea7c5a04ba9f1e8136a7c36449a9f0b913aa7c5e44aa9f1f9132a7c78248a9f17b73ca7c5ddcb29f080934a7d193c929f0a7338a7c21cca29f0c7330a7c370c829f65db3f27c326cbc9f49113727c282c9c9f63913b27c2dacac9f1f6b3327c5ef45ad1464fa1278c16af49f1f532d27d19f4d49f70112527d1a1ce49f0d332927c5eecc49f1e6d2e505093e19367c4f854d9713e2d366c4f84cd9313e1416744f8f059513e1a16644f8f859113e1556784f84f59613e3c36684f846d9213e1736704f86259413e2f96604f8f359013e14b67f8f85c597e3e12ba6f8f8f5e93e3e1286778fb5c795e3ef71e678f84db91e3e10520970bdc7c59c4b71f4b8f334b5ae3e2e4a17f8a5c7c59dce71f608f29c7c29dcc71f488f21c7c7ec4fb1f428f2ec7c283cdb1f688f26c7c33dceb1f618f2ac7c376ccb1f088722c7c361cf31f16b92cc7c7864d31f0ce924c7c5da4e31f0c7728c7c2a943c09618f8bf89063e3ea67e8f8b3d97a3e2ef66e8f84b393a3e132e768f869995a3e3cda668f858e91a3e2dda7a8f8bf696a3e12e66a8f8f8492a3e18ca728f8b6894a3e41f6628f9e9487e22851f08933e47dbd84b91f0ddb3647c2464991f1e193a47c33a4a91f0da93247c31dc891f08773c47c2a94b11f1f3919435a23e2d461792a447c5bdce11f1eed2847c2f541299608f8fa99023e13727f0fabfb97c3e141e6f0fba8793c3e6a02770fafeb95c3e1bb6670f8b3d91c3e132e7b0f842b96c3ec5ae6b0f869992c3e2be2730f841294c3e10f6630fbfc890c3e10767d0f84499743e152e6d0fa8469343e3cda678cba87d303caa1f16f73287d9e348a1f1ed53c87c3744b21f1e633487c2534921f0d353887c5bb4a21f0d953087dc83c821f09f13f07c26c4bc1f560f3707c376c9c1f17273b07c2a9cd81d560f8bf89983e3ea6460f8b3d9e83e12ce5a0f84cb9a83e3e124a0f903482c72e41f0dbb2907c2eecc41f0adb2107c7b6cf81f0b272e07c329cd81f1e0d05c65303e1802740f8bf89503e3f62640f84499103eff22780fa3c89603edec2680f84f89203e1bb6700f85689403e3da2600f8b3d9003e15f67ff78f8497fde18826ff78b5293fde2fda77f78b9087b22afef179333fbc78b42f4547f78bf89efde4d525bf795a89afde2fda4bf78bb687c22e7ef175329fbc7d4cc7ef0c9d21fbc5f74fbef0b392efbd1adcdbef0a0f26fbc57ccebef69b72afbc29dccbef717722fbc59dcf3ef35012cfbc376cd3ef094724fbc259ce3ef099728fbc215cc3ef6b7720fbc7eccfdef08d32f7bc34ccddef0825277bdd3dcedef305b2b7bc326ccdef169b237bc282cf5ef0d0b2d7bc5b2cd5ef17cb257bc296ce5ef54d7297bc5e4cc5ef1f43217bc2294f9ef0ca32e7bd9bf4d9ef0cf7267bc5bb46dd574f78f71953de2dee64f78fd8913de2be278f785dd963de3db668f78543923de3e8e70f78653943de81ee60f78f16833da81ef0c013fbbc3744beef649737bbc79b49eef0b633bbbc5e34aeef17b333bbc23e48eef1e353dbbc5f04b6ef1fb50baa5addeef6e4b77b1bb9cdde7702537785168f322c6ef0c9b21bbc5a6cfaef0a0b2ebbc342cdaef16cb26bbc7daceaef179b2abbc5f2ccaef1e1322bbd535cf2ef0c4d2cbbc2134d2ef091124bbc230c3de97177844e945de3ea66177aedb905deef6e7e778571979de2fc66e778b7b939de8cfa7677baf6959de17ba6677b03b919de19367a778505969de15566a7784ad929de5f0272778599949de1a66627785f6909ded8ee7c77863b971de3ed23ea0b63bc330c98ef0da53a3bcc91ca8ef0af3323bc2b6c88ef1e573c3bc36ecb0ef1edb343bc77c490ef15f1383bc5b6ca0ef0a7b28c8581de2ea640779dc09fede17865fb78fe99bede187a4fb7b6cb8256aef6f17532bdbd2edccf6f3b8123dbc2f0cf76f1fd32ddbc7f74d76f5aa304ad52ede193673b78b4d94ede141663b7868590ede768e7db7852d85e4abb6f09e336dbc5c949b6f17f93adbc2aacab6f0a0b32dbc326c8b6f085b3cdbc2f0cb36f1fdd0bc95a6de10d249b7af9b9c6de154651b7a1cb986de10f241b785059fade3e565eb78b659bade12b64eb78f059dade5f0256b7862d99adeb1b650b6a35bc5d4cf56f0d932d5bd3f5cd56f6737255bc29dce56f0869295bd0e5cc56f0a0b215bc5b2cf96f0aab2e5bc256cd96f5f37265bcbe04e96f70b72a5bc21e4c96f1f2b225bc782cf16f0a9b2c5bd42dcd16f0dc3245bd5cdc592570b78fee8e0c2a16f0bcb305bc2a6c816f)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f532befc59b4b55d67dfa2ef9677a8fbf08013defc5cd4b7bf0b3535efc250478314bdf84009cf7e2e6a53df859a98f7ecebe43df8b6a9f77e19225ddf84a083602dbbf0ce526efd589c623175df86c09577e2bd265df8ba0858628bbf44a53cefc5a0cd50159df8b059a77e2e1649df8f059c77e3e1651df84759877e163656dea0efc2004fdbf17352f6fd940416696edf8fb5833d29dbf1f6b3b6fc786cadbf635f04ae59b7ea0ae46dfaecf9eb7e975e095cad6fde06c9f4d6adfa36c87c2295bf0801396fc2fc4a5bf0c81316fc2a0485bf0d613e6fc2d84b9bf0d09366fc580499bf0b013a6fc2ce49abd54df85f69937e1b4a44df868982bcaf1bf0aab2c6fc5aacd1bf0a0b246fc782ce1bf0c9b286fc246cc1bf0d5b126b5037e2d167f5f85c597d7e14166f5f8f8593d7e3c36775f84ad95d7e133624d6b3afc5a2c8ebf098b3dafc2e2cb6bf204335afc282c96bf0d0b39afc7c2ca6bf1e1b1de158d7e1a86435f856a82bd2fabf78cf0ef85757e14166d5f84ad8c4629abf705f3aafc5d94aabf0c8532afc5a148abf565f3cafc3274b2bf2d9134afc5a2c92bf098b38afc810ca2bf0a0b30afc342c82bf0c3d3f2fc5a0cbcbf16cb372fc5f2c9cbf16193b2fcdf1c2bd1565f8ba99997e5b22465f8b459e97e3d165a5f84c59a97e17164a5f90219c97e1416525f8f059897e1a16425f8f859f17e3c365c5f84ad9b17e19964c5f8be59d17e1336545f84ae9917e1b86445f84a19e17e177a585f8fe99a17e2c32485f84c1859a2e0bf405f282fcc464c0bf5a5104ad5017e5b227f9f8b4597e7e13166f9f85c593e7e1416779f868595e7e3e16679f8f0d91e7e2f967b9f84cd8f0cab73f2da32ad75ae7e1b964b9f8be59ce7e1416539f868598e7e3c36439f8b4d9f67edade095caecfdd67cdb3f0dbd26cfc2ef47da1759f86e19567ef802659f8b4d9167e166a799f86859667e10fa2730b4cfc2f0c933f232938cfc326ca33f169b30cfc282c833f0d0b3f4fc786cbd3f17cb374fc25749d3f087d0f0c5da7ea2ae171cab4fc2fc4cd3f1753234fd627cf53f0d092d4fc22dcd53f429f254fc2f0ce53f0dc3294fdb5bcc53f0983330050a7e19367c9f8b4d9727e14166c9f86859327e3ed6749f8f0d9527e2f96649f84ae9127e3c32789f85de942bab13f1753344fdcbbc913f6def384fc2f4ca13f491f304fc7864813f09193f8fc2ea4be3f7b1f378fc20049e3f0c9b3b8fc282cae3f0c0b338fc2dac8e3f1f6b2b375ec7e10025b1f85e19ac7e2d324b1fa68f9cc7e1b02531f860598c7e1216431f85059f47e1a165d1f8b459b47e1a965a28a68fc2004ea3f0a212a8fc3244ca3f168b228fc282cf23f0b6b2c8fc7dacd23f0bb533d75247e1002711f86e59447e1416611f86059047e3c967e1f85b59787e3ed66e1f85da9387ed43e761f86c09587e843e661f8508833d28c3f1e633d0fc59b4b43f0dd1250f5a87e63523592a50fcc544e43f095518645487e166a621fa3f09087e78320800be0fc5fc4b83f1f53360fc24b4983f162d3a0fc7afca83f087f320fc798c883f166d3c0fce1ccb03f0b1f340fc224c903f0953380fc5c5ca03f1f17300fc225c803f0adb3ff7c7b6cbfdf0ddb37f7c31ec9fdf16973bf7c7e5cafdf096733f7c2c748fdf17ed3df7c2fb4b7df4dcb0f845afbe1b524bef85629cfbe123253efb6ad85ee2c7df080121f7c7864fbdf09192ef7c2ba46d456defaaf7937be193675efb8378fac2abdf0dc332f7c350c8bdf08013cf7c2574b3df1e1b34f7c246c93df0d1b38f7c2c6ca3df0a0b30f7c782c83df0d0b3f77c7c2cbddf0dcb3777c23ac9ddf176b3b77c5c2caddf1e193377c24648ddf0bb53d77c2ea4b5df67af06c05abbe18824aef8460827c2e5df08012977c2fc4c5df17532177c2e44f9df17912e77c2424d9df1ff72677c5c04e9df5b6f2a77c786cc9df091b2277c346cf1df2da32c77c282cd1df1e0b2477c342ce1df0dcb2877c326cc1df1ecb2077c5aacfedf0b5b2fb7c7864dedf0bc327b7c370ceedf6d6f2bb7c260ccedf15e923b7cbe04f6df087335c756dbe12ba6b6fb6b792dbe1936736f850594dbe16d6636f8fb590dbe176a4d3cbeb7cbe04badf1fb329a75b5be2ea64d6f85e19d5be1b86556f84c1995be177a456f84a18b232f2df089d2cb7c34b4d2df092d24b7c58b4e2df0bff28b7c7afcc2df087f20b7dcd3cfcdf7caf2f37c224cdcdf74b52737c79f4ecdf1e631a43559be1b02666f8510919be1a422968bd37c2574b4df706f3537c2f0c94df0dc33937c260ca4df0bf13137c5d4c84df095d3e37c250cb8df0bbd3637c786498df0dcb3a37c5f2ca8df0a0b3237c342c88df095b3c37c2eacb0df1fd33437c251490df0d4505725c1be1002506f864d981be2d36406f85059febe1a165faf86059bebe2f964faf8f0c9debe123257af8f748da8acf5f080123d7c2884f75f0d21067a56ebe3d066baf8bd48e0c2975f080139d7c786ca75f0b1b31d7c282c875f1f0b3ed7c372cbb5f0a6b36d7c5c2c99f54daf859a9d6becca23562aad7cac84cb5f095d22d7c370cf35f0ce92d70566be1aa669afa0d782d4a935f0d5338d7d3abc16a551af9ec0986be430228f0a0d7c2274fd5f1f532f57c344cdd5f17133bf353abe113a76af8fa995abe14c666af843191abe17ba7aaf8489834cab55f0b1d3557c5fb4955f0bed3957c7c24a55f0d333157c83ec855f086317985f2be113a5caf84739b2be112e4caf86a99d2be16a654af8b898cd02c95f0c9b2257c5a6cf15f0a0b2c57c342cd15f1e1b2457c5f2cbce570af861283452a15f08013057c2fc4815f0d613f97c5d842de95f2f8bf89bcbe3ea64f2f8b129dcbe2f123928ab97dacbcce5f0b392397c2e3cf65f76cf2d97c2a942d1d6b2f840092cbe1652732f8b9494cbe1152632f859c9bb3a865f0b393e97c370cba5f570132975b4be3eca4d2f90789d4be7c1a0dc2aa97c35441b01652f8b4d914becc5e42cebc97c7d4cb25f096d3497c7c74925f16673897c799ca25f) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9981c0c0ba6074302a98186e5b2606179689818505bc6063c16b1818f0db46063e56918184aeb860610d217b8d0c0c786583030ae927c6606061816fe818b85afa061416de818f85a7a061b96ee81864daba061636ce819529824631d03166d7b40c7c756d0316676b40c2b6d2d0317672b7f79a063e7a0d68d340cc6a58d036575246761a064762fa819b08aea07b4023d2aed40c792d35030d4b7540c2d2d55030a0b6540c342d15031f0b7940c326d65030d1b6940c5d6c49ad92818f0db8a0612b638d6d140c57cdf901c2818f20a0a0614420d80fe40c2e1579039c816e40cc6a521019c818f25bb2061a96ac8185a5b320614168c818685bd2063e16b48186e5b520619369481868db92062eb6c480d240c240c5b25c481988ca12061b86f88185e1ae206706621d2ec40c326d3103099b7440c282d51031f0b6440c792d11030b8b7840cc6a53001b081c180b420613e690818400b82070a02a0819499b0207740280818f48bfc062d22bf01ce80b7c063c229f018508bbc07e802af0191d1b3c070e028f0186a1bdc0671aeb70184aeb5c065aa697018b4db9c061b02a7018685b1c062f963f28c380c2005f6030dc35d80d5c05b603169b4d80c3605d6030d0b5580c79044591cb018f08b600316030bf17980c5d4d66030dc36980c2f0d26030a997180c7a65460316996180cc41c15c98301c280bf4065266bd01dd00b7407ec029d0184adbb4061ab6ad0185adb340614168d018f05bd4061a16b5018465b54061b9695018f65b94061216a501868db14064746507ec280f8405f20331195c80c256db2030b5b4c80c5d6dd2030a0b5480c342d92031f0b4480c5a2de203090b5880c2d2da2031e914880e98042d21e101bfcfa84063d22c1018b48a0407bc02fe0191d1af806b75e7a6eef00c346d3c030b1b7700c342d5c031f0b6700c352d1c03170b53007d8066232d200db00c5ba45aa5d6018400a58063c32e601851093e334c0308016300c2fc50c030ae17d00c33844d65ba018b48b680617e29a019a60ba8061822aa01fa00b280647468a019231bc8066792b2019c6082c23a40308014900c2fc5c4037f9f5100c7a45840316914100c7845f8030a115e00fd005b80323a34e00d1295d8030d815600ce30598031e414600c874c1611f4018400ad00617e2d401868da50061636e4018685a90063e16c40186a5a10062e16f8018584ae00671820d80ec00c338445a598018f48ba0062d22a8018570b200619c221b2c400db7fc1001f0018bf8ac0063ea6d0018419a40061adae001bde782c734003089d6000c7d4d00030a633fffc218c76e95fff8ffa9bffeac2e4fffab3f9dffe83fe57ff86ed99ffe138e7afea3ffc7d4cf7ff0b532dffc354cd7ff08631b3452ffe2fe273ff8fa994ffe17da63ff8bf690ffe1a667dff8f84977fe10c63d26b6ffc5c549bff1f153affc3404abff1f0132ffc5e74d9fd45ff84aa87a32f3ff1f532cffc5fccd3ff1df30699527fe3e3a71ff9f4882dd2a3ff0ddb30ffc34ec85fd41ff84ed9fbfe7d925eff86ed9bbfe2cf64eff84cb9dbfea2ae2b50ab7fc2954cdff2b8b35b051bfe188a62cebd7fc3004b5ff089d357fc36d495ff09b5397fc5954a5ff1e55317fdaa5c17b942ff86009f3fe2cc25cff85c082982d9ff17fd2a7f533fe2f0a74ff86968f122a9ff68ff327fcc6a489ff1e4b3c7fc282cb1ff0a6b069a5a3fe1a6a48ff85359c3fe2cd650ff8f35983fe1ad640ffbe009fdfe14165f7f8f059bdfe1a164f7f8f859ddfe3c96577f8b6599dfe12b6477f86659edfe3e565b7f84c59adfe17564b7f8b4d9cdfe1056537f988c98dfe3d22437f8b489f5fe17865d7f85f89b5fe2ea64d7f94789d5fe2e86557f8f08995fe3fa6457f85849e5fe178a597f8b999a5fe1306497f86449c5fedd7e517f9ea9985fe15ca417f848c9f9fe2bd25e7f857c9b9fe3f721668a73fc5fc4ecff167b356f559fe2cf6667f84b3919fe132e7a7fbb4f8ad42b4ff17fd353fcad2473a54a7f8ba99c9fe2ffa527f9ce9989fe14d6427f98939f002f8ff1f532e3fc259cd8ff09971775531fe1bb67caeba3fd58bc5fa1547f8494991fe53264096a23fc599cf0ff09672c3fc2b6cd0ff0ddb243fc31ece0ff17bb339f541fed77e0918b03fc786480ff65bf048c5fefe3f524c16afdfc336cdf7f09db27dfc7f6cef7f0adb2bdfc376ccf7f083b23dfc5c5cf77f09972ddfc2b9cbb7d6bbf840092efe3d2273bfb6ed94efebce663bfa46790efe3c827dbf864e859a2bb7f4fe736dfd34449b7f0b533adfd3abcab7f41af299f596fe100245bf8fb89e6fe11e259bf8f109a6fe1a820d80a4dfdad3c100171bf8400946fe165261bf8b94906fe105e7ebf952397afe16724cbeb75fc32149d7f16853b5fc57a4e97d56bf841799afe2be646bf859c9eafe997e1618ad5fc5914d57f0a45255fc2114e57f160f295fc263cc57f0b8f215fc2ce4f97f16192e5fc372cd97f2f8705e5532fe170a21faba5fc59a42c3154bf86dd992fe12f6673ea25fc2004f17f0c0b2c5fc786cac7d68bf8535922fe3cd670bf84b5942fe141660bf8685902fe16167f3f8f0d97cfe2d366f3f8b2d93cfe12ba773f97f88370aae7f173931ab59cfe155a7d5ea39fc5fc4f67f1f532d9fc7d14d67f08c5068a52cfe3cda733f843185e32a67f17f1319fc59ec867f1ffb3e9fc2c1cba7f0947369fc5e9c9a7f0a673a9fc259caa7f0c17329fd44fc8a7f693f3c9fc7c24b27f09a517875a4fe2fe2493f8b849c4fe184a4bfaa89fc7d4cc27f5fcf209fc2c74fc7f08332f1fc3694dc7f70af0576538fe124e763f84069925aac7f095d331fc37541b01463f8b1083602f47f15f32d1fd415cd47f5d9f2c70528fe1002723f85f8948fe807e623f8f00908fe2e027c3f8404970fea6ae6c3fb32b930fe9dbe743fb3af950fec07e643f8505910fe1922783f85b2960fe1916683f86e5920fed33e703f848c940fe2d3216e0b01fd9d7c2d21403f8b9c9ff7edbbe5fdfbe409bf7ecfbe4bdea7efc5fc4efbf) (ReplayFast.packedGroup 6 0x82b4e50c282dd9431e0b5650c342d99431f0b4650c226de943098b5a50c5a6da9430d6b4a50d487dc94398015250c360c1385c4a18400a12861232f8a18f0cae2875142d8a184c5a62861a16e8a18f35936bb514308016450c7a451143c2810b487c2861002b0a185f8b4286181690a18b05b82861216a0a18505b02863c1680a18685bfc862d16bf218465b7c861b969f218f65bbc862d56af2186a5b3c8612328f218f0cbdc866352b7218bfab5c863d2297218b48b9c863c82a7218510b1c862cd2872197a9bec87b002bb218af4b6c863c929b2186a485fe3d64308015590c2fc5964309b94590dafbde64395215990c302da643090b4990c282dc6430d0b5190c5a2d86430dcb4190c5cadfa430d4b5e90c7865ba4331a94e90c5fd5da431e915690c5a459a430a214690f5485ea431fb95a90c3224fbe9d5218b629f7d32a430bf17290c5fd54a43be216290c25950a430ce57c90e048572430dcb6c90c2f2d324317cb7490c282d52431e0b6490c342d12431f2b7890c262d624317b96890c7ee522431e917090c5a4542431fa96090c322443658121a7c6bf88734420800df10e3885bc4331a94f10c792ddc430a0b5710c7c6d9c430c9b7d1063886975ef621dd10ad886909ad62185e5a58862f96e6218f05a98861a16c621844da18862d36fa2186c182f0b744308016d10c280514419a218f0cba887ac02aa218690b288663621690c510c2005e4430d815910c86ada4430bc34910c360dc443089b5110c782d84431e8b18e9608861802fc218620af0864102dc2185d8a708611421e04f610c591558431f856610c311518430bff7a10c2c7d68431def6a10c7e4d2843085b7210c596d48430a0b6210c2c2d08430c0b7c10c7f2d4301b8218605b60861216982199f1ba0861416a8218685b2086126288218425bc0861a96b021dca08f303a0435fff4810c7fd58041e021ce40a80866352b080e010d585c9fcd80218f57bff066086bfc1848887b63bf8347df0f4867f061002efc18615abf073002cfc1858ca3f063d16f7c184c5adf063c16d7c18685a5f062c56e7c18f35a9f062e6ac7c1dfc0a1f068fbefbc186c0aef062e820998ede0ca3c53783091119387af061816abc18b85b2f0614168bc18f85bcf0614d6b3c1864db4f0616367c04c9e0c2005c7839dc151e0c360587830a6b41e0c2845fb8316d55ee0c282cddbdddc1ed408c6a33b8347df76e0d077d5b830b3566e0c7a451b830ad57ae0cfac42d15b5c18b4db5706133695c18685b97063e16a5c18625b17061716f9c0c2e0e4a041b85f9c18fb8ae707bd8208f0ece0c20053383b38174e0ceacc53a5a9c18bf8b27062f8a89c1868abc706134ab1c18552b47063e1291c18f5cb87063fa21f78d0e0c239d838308972a4b6070612bafec1a25fafb0610fa2d28ef60c20053d831e917760c5a455d8316411a1473b0614d68ec184b5bdb061ad6b6c18505b5b06161696c18f85b9b061816b640d360c30058d83089d4360c7c4df58308935d60c2f75b58316bd4d60c2ad5d5830ca10b1a6ab062fea573ee560c251d158309677960cad456583171d6960c5fc525831f537160dd1fd45832fd16160c33cc53f582c184a0918fbf9831e4b5e60c352db9830a0b4e60c342dd9830dcb29176b30617e2ccc18584a330617ea38c0fa60c22cc15c9b4c18400b530617e294c18b45b93061096a4c18f48b13062d2284c18478be3063ee2b8c18644b63062c8298c18610ba3063c922be0d460c326d9183099b4460c282de1831f0b5860c2e2d3001d0c185faa43061222e0c191d885a434183171d6060c79b4603180c18f0cbfd061232bf418574b7d062dd254d4cfa0c7ec5de83089357a0d43259e8376a1313463d061936f7418b4dadd061416d7418685a5d061816e7418f0da9d062f962fa2e3a0c3614111d87418bf8bed061a2abb41907db6d063e129b418bf687b23d683089d55a0c224d9683734f45a0c254de6830d5359a0c59f5a6836f0d49a0c3735c68316b951a0c798c2c19c34186508310306830d2572a07f5061002bd418f25b75061a969d418505bb5061a16ad4186e5b350614d68d418485bd506cca2b541dfc083603aa8308934aa0e4504e69de5418fb48d24b4a8375df04007150612328541bfdf87863f28379ff068a6e5063ca208f0eca0c7e2532830d7574a0c5b443ea9a9418b22827c392832157062062506a0aef14184aeac5061a86d141856a8f0c32283095370a0c77a4ecdda141844eb0506f95e81418689bf906a9bebe41863e9bd83bc83089d4f20c2fb5dc830d135720c5b359c830d534720c59f4dec1f6418b6887e236c830a4b6b20c20acc0fd96419b2b85ffbcc830b355320d077cd601c6418600a1906113afa418560ae906d2661f54ed20cf045348320b11ea87a9061062aa4186aa85e3394830a0f4520c36b4136df2418fb489fcb648308016920c2ea5248317a91d40789062be6a241ba0bb090671528241864dbf1061536bc418b4db710614169c418f05bb1061a16ac418605b31062f368c4185cdbd1061896b441852db510610a694419b948314bc8830ac55220c36a5888309194220caa341331f841841299c33708316250fc4761062ff698418483bce03d083792f0f846a1061002c8418425a21061496f0418505ac1061616d0418605a41063c36e0418fe5a81061b02c041848ca01063c32ff818bd49a05b7f031df5240877e0610029f8185f8bbe0619caaf81988cb3e0612b68f8185adbde062eb6b7818505b5e061a1697818f85b9e061096a7818485b1e06169687818478bee0797021f70ddc0c5fc5b7031f534dc0c5cb45e8deb818620aae067602093ae5c0c2d451703095110047ce062e3217d8d9c0c302da703170b49c0c282dc7031f0b51c0c372d87030b1b41c0c2465fb031e195ec0c21a45eaddd818bf8a76063ea6ed818b3dab60612cecd819560a3606175af5818bd6834736b031f536ac0c57c52b0326a972c0c36ed4b0317bb62c0c2fb50b030adb7cc0c376d73030d336cc0c31ec8fed)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdf118f0da7c462d36ef119c54825735e2317536788c7f0d1e2308237b88c288d6e230dd36b88c2f4d2e23169d7388c2e754e230cd36388c34b50e23092d7d88c58b576230bff6d88c7afd3623087f7588c202d562317f56588c20a5162386117988c5d656623dd116988c2915262308457188c77bd46230b1f6188dafbd06238d117e88f6a857a232f2950c07744774229d118457bb4463e72ad11ec88b3447ea228d11f7108302bea23daa15a88c342daa2317cb4a88db76dca231e8b5288c2e2d8a231e0b4288c7c2df223089b5c88c266df441d9118400a64475c22e911ed50aa4461a16c9118565a24461396f1118be5ac4461232d1118f0ca4446919ee1118bb4a84462bd2c1118b45a04461b16fe118500af8461416de118585a78461356ee118bd5a3f835c230c0b6708c582d1c230a0b7b08c782d6c23168b6b08c372d2c231ecb7308caac54c231e196308c28442bd186118f37be84647c23ac0dd08dafbdb423a8c14d08c77bdd4230bc35508c2cfd94230a833e0f628461002f21185f8ac8477fc2d21186eda4846110ee2118b43a8846112ec211be57a0847ffc2fc11d408af046163edc118f5ca70463bdeec118574ab047a022cc1186c0a30462c16f4118485ad0463c16d4118685a50462d56e41186a5a904641e2c411dc08a10463ce2f8118f2891333702309716c08c7ee5302309317408c5b147981a811844eb20463cc688118be2bc0467aa2b0118f9e93f3ba02309a94808c7ea5c0231def5008c798c9c61c0118574a004616626aa0fff0c2a94f2ddbfe18b3db7f86132e9fe1842bbbf8612aeafe1a5ffb3f86a9be5fcec7f0c2005efc30d815bf0c59a5afc30ae94bf0c26e5cfc30b1f53f0c2a958fc3089343f0cf61debc1fbe18600aef86113adbe184eda6f862f76ebe18463aaf862d8ecbe184e3a2f8611cef3e1d0e0acf86c222d3e18ef8a4f862be2e3e1a7f3a8f87bbc2c3e18620a0f861b42fde18f5aaf7862d7a08d4eef0c30053bc3089d76f0c2e055bc30bc166f0c7ad51bc3177d0b1a7d7862fe2b5e18b3db5786128e95e184b3b9786132ea5e1868ab178641f685e18662be7863e12b9e18572b6786109299e18bf6ba786194aa9e18fd99f1fb93c331a944f0c7865e3c3091958f0c2fd55141d1e18bf8a47863cdae1e185b1a8786163ac1e1847ca07862fda3348ff70c3274d36dbee18b0a9ff3bbdc316154f70cd805ddc316975770c265d9dc30b974770c2b6dedc30ddb5b70c20eca97dd6e18555a5b8612b6e6e1b5c78be034dc30a0b6370c342d0dc30b0b7d70c302d75c317cb6d70c362d35c31e197570ea2841231aae185faa8a0395c317854570c20a5e5c34cff5970ef385a5c3c6614970ce925c5c30dc35170c2f0d85c30a0b4170da2fdf9c31e1b1abf6f3862f0ab5c0ee70c2e14f47d9ce1eed0bb38617eaace18ba9b338769c28ce18be9bd3862e72afa0da70c2ce58ec1d4e18552a7d0329c316510fdc79387bec2a4e1a06fb1387bb8284e18400be3862d22b8e18508b63863c2298e1fa00ba38701c2a8e18505b2386193688e186e1bc38671aeb0e186a1b43862eb690e184aeb83863e16a0e1a2efb03861696a760c070c2005fec30c0b5fb0c792d4ec1df618400a7d8613e6ef618672abd866232cf61a252a3d8612b6f7618badadd861416d7618f85a5d862d16e76185a5aaa834ec3acc106c071d861002876185f8bed87bac2bb618484b6d862e029b61be40bad86166aab61856ab2d86ccae8b61a9abbcd8612bab3618f0db4d861a3693618505b8d861a16a361864db0d862ed6836186e1bf586176abd618bba928fbbac3e9614eb0faf05dac3f66156b0e25059ac3e64146b0c2d95eac30a6b5ab0c79adaac30a0b4ab0c342dcac30b6b52b0c262d8ac3169b42b0c2ed5f2c316915cb0c370db2c31f754cb0c350d52c1e9618bb2b698352c3080164b0faf0512c351af78b0fd98562c3e64168b0c257522c3894170b0c29ad42c30d6b60b0c2d9502c30c857f30c282d7cc31f0b6f30e4f053cc316cb7730c20ad5cc30a016730c31a51cc315e90b0c7d9863c36b661a5d7b59861416966185b2b1983ccc31eaf5330cd0250041c6618b45a198614d6fa618b9aae9870d420b34ed30c7bcd34c309f37530c339554c392616530c5d4d14c329337930e1a0564c31fd36930e14053a0192618400b898617e2a2618604b0986975e8261cc30bf18748c2bc618505b718618169c61e250bb187c0c2ac618be5b318610568c618685bd1863e16b46184c5b51861ad694618f48b918612821734d230c322d88c3168b4230c372df0c30a6b5c30c7a45b0c366510b70661866b26e861f030aa1861816c8618505a21861b96f0618535ac1861232d061859aa41862f5281c0f030c200540c3c4a16030c360500c317cb7fd0c20ad7f430d0b6fd0c7c2d3f43098b77d0c35ac4b95afa18ba9b3e8612068fa18681bde863bee6740dbd0c57cc557dd7a18600a5e861ba2e7a18b36a9e8613e2c7a18f90a1e861882fba190abaee87d482dba18fa0a6e861982eba18560aae863c1acba18bb1a2e8693fef3a18fd8ace864162d3a18be289803274309b171d0c5a943c09a3a185f0bf6838743095b41d0d68bc16b5fda185b6af686184a1f88eed0c5d4d3b431fc376d0c208d5b430a2366d0c374d1b430bd37ad0c7fdd6b43169d6ad0c2e752b430cd372d0c5ce54b43b2a162d0c2d950b4317657cd0c599573430bf56cd0c32153343080174d0f6f055343bea164d0eb88513430a0b78d0c302d634316cb68d0f6a8523438a2170d0c342d43430a0160d0c5f2d03431e6b7f50e95042e69bea1db50b7a8618169ea18505bba862d16aea18535b3a863d228ea18b48bda877f02cb00db50f6a85ad439fc14b50c342dcd430a0b5350c79ad8d43168b6fe061a861002faa18f48aea8705821690ed50c20053543098b7550c352d554316916550c284515430d817950cb7f55981b2a1f590b4a87e14292a185fab8a878542a2a1fea08c6a38543c4a14150c372df9430bcb5e50c5f2db943) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x66e1387078cc62ea6a331b9fbb0cc6f9028331cc98bf4c61a86bd31856ab74c61b869d31869abb4c61936ad31854db34c614168d318f05bd4c616d6b531850db54c612b695318435b94c6fadea5318469b14c63ffe853185dabe4c618aab931de28b64c63f9a1deccc98c5d4dd263095d5498f024592631e1b4498c346de26309195898c282da2630d0b4898c232dc263172b5098c326d82630b5b4098c2f0dfc637d6f5f18c5ccdbc6308b34f18c260ddc6325c70b346b8c617e2ce318ba9a38c7ff22f631f168ad8c6128ad63186a2a58c6168ae6318ba2a98c62f3ec631862fa18c61812fa318b04ae8c62da6da3184e9a68c6121eea31c928aa8c76da2ca318bfaa28c76462f231ce28b10c364635adf6918c797d246355dd7118c28b54463099f6118dc045046346877e18c5eed78630ddb6e18c249d386309677618d925d586316c36618f99851863080d7a18c7ce56863166d6a18c58bd28630b1d7218d6ebd486316ed2c4f710c63ffe843186c9be0c77fa2b8318505b60c61b9698318fd5ba0c614d6a8318f8db20c619368831848cbc0c72ba2b03185e1b40c6187a9031848db80c63c16a0318b0db00c7ffa280318ef6b3143ffa3b75104006ff4619d6dfd1850da7f463c36efd1cae8abf461796cfd18be5a3f463f96f7d18415adf463c16d7d18685a5f461616e7d18f85a9f461516c7d18b75a1f461036fbd1844daef461316dbd18b4da6f462fd6ebd186b5aaf461786cbd186e1a2f461002f3d18fffacf47eba2d3d18fc6a4f46165ae3d18506a8f463bdac3d186a1a0f4614dafdd1e628af747f122ddd1add7a7746107aedd18feeab7461922cdd18b86a37462c8216e0fae8c267d6ba30d436ae8c335456a595d18fa9b9746bce6a5d1b3e7b17463c3285d1848cbe7465f46b9d18bb7b67462fde99d18bb4ba7461352a9d18f57b2746154a89d19a80bc7461bb6b1d18b3db4746132e91d1b16bb87462be2a1d186ddb0746177681d1856dbfb463db6bed18f43b7b46150e9ed18b82bbb461126aed18589b3b46ba9a8ed18699bdb461ba2f840db68c5915ada31f854b68c3115cda31e5f5368c5fbd8da3176f4368ece05f5a380c15d68d92bdb5a30dcb4d68c282dd5a30aab5568c5fd595a30dc34568f4b45e5a3c0915968c2a8d3301d2d1b370a4b46177a0bf8f168c5d4d45a3d6516168c7f0d05a308237e68c288d79a30dd36e68c5a7539a30b9d7668c334d59a3088f6668e494519a31df57a68c200569a388d16a68c591529a31f857268c311549a30bff6268c2c7d09a31def7c68c5e4d71a3085b6c68c596d31a30a0b7468c2c2d51a30c0b6468c7f2d8a8188d1f0a8bc3461b26b0d18400b43478aa290d1f2a8b83461a16a0d184e5b03462f9680d18635bfd463cd6bf5185f5b7d461a369f518f0cbbd461232af51fea8b3d462eb28f51f3a8bdd4610feb7518fe6b5d4619aa9751fd48834d3cea317f153a8c7ffd8ea31f8d43a8c2cb5f6a3090d5da8e0d45b6a309e54da8c5f95d6a31f3955a8c22bd96a36bef45a8d8fbde6a31def59a8c2c7da6a315e949a8e7d05c6a3082151a8c5c2586a3088911c160d46f036cd50fea8c20057aa31e6f6ea8cb1c53aa323e176a8c24455aa31e41064873547a9c28d51858fbd546c7deb5518574b5546115e9551c62892133caa30d4b52a8cc6a5b541c5518605a15461216f9518505ae5461a16d9518b45a65461b96e9518f8daa5461936c95186a5a25461232f15185e1ac5466352d1518f48a45462d320d82f0a8c2ffd42a3179360a8c216d02a30a5b7f28c596d7ca30a0b6f28c342d3ca30b0b7728c302d5ca31e4b6728c262d1ca31fcb7b28c78656ca38251048c7594700a29651854eb99461b3aa6519c54b194781228651864dbe9461536ba5184cdb694614169a518f05ba9463e16aa518605b29463c968a518b65bc9461996b25185c5b49463beac250c928c202dc4a3bee15128f7b84d125c2519190a9a0304a331a954507f1462c82170cde28c350db8a3441b269e671461816ec51bf8ba060358a35baf2b4f73146ad3e0d82c628c5f15e8a3782f5a28d833da8a30d1339e7651461002e45185e1a91461b86c451c2e0a1146107af85186a1ae1461416d851e048a61463f56e851fd488246350a31df55140721462fe288518b3dbc1463ff6b0518583b4146128e90518bd3b814612cea051860bb0146f8361f08c028c2fd57901ff91d788afe4617e2df918ba9a7e474f22ef9184a2abe461a8a8f90e7c8c2a95aa818f918bfabde461052b7918572b5e461b56979185d5b9e474dc217aad3c8c2fd58f23092d43c8ff645f72374175dc8eae45b72320f14dc8db4bdd723c8910f256ae470302cb919078a2e463c96f39186a5ace4643a6d3918505a4e461a16e39186e5a8e461a36c3918f0ca0e47d522095cfec8e96457b230a9d6ec8c36753b2338a976c8f02455b230c9b66c8c266d1b2309197ac8c78656b230a0b6ac8c7c2d2b230c0b72c8c2e2d5141a591e248b1646123285918f0cbe6461002b9918ba9b664799229991c0c0ba6476522a991f548b264612ba89918f0dbc6461236b191868db4646141691918f05b86461a16a1918425b06461b5681918fd5bfa4614d6be91864db7a463d969e9185adbba461786ae91c348b3a461a6a8e918690bda477522b69186c0b5a461a8296918ba1b9a4612e2a6918fe9b1a463df2f4c0c348c2005f5231741062a6ea461002da918690a6a46118615e8f548c200555230c3d6548c78f515230c697948cd58cb4fdb2918400b4a46865e929186e1b8a46f802a291864db0a471e8282918505bf2462d96bc918f0db72462bd29c9184aebb2461a42ac918f1e834d3992308014648c2ef5e923087d5a48c7ba5a92357014a48df005c9230d355248c5d041b01c49186e5a1246693e17cafc48f02457123083d6c48c5dd41a6998918605ba246ae02a89196a9b22461416889185de8d4a3e1230c0b5848c282da1230dcb4848c326dc1231e195048ce2a56c01c09186e5a02462f96ff118505afc461a16) (ReplayFast.packedGroup 6 0xc456484c7e15121316f17884c2bc5621317fd6884ee0252213ee097084c5f0d42130cb76084c203d021317cf7f04c297d7c1317df6f04c7bfd3c13a8510bff7b8261802ae098bf8b38263ea68e09f404bd8274412b6098bf6b582617da96098f84b98261a66a60985f0b1827c8e286098fc1be8262ef6ba098fbdb682611f69a0986edba8262fb6aa09841db282613f68a098553bc8263c0eb209852bb482616b29209b19eb882619820b68d104c3005841317f14104c7d4df8130b1d5e04e8ec5b8131e674e04cec45d8131edb5604c7c2598130c274604c329de81316175a04c94ada8130c414a04c3555c81317b55204c35d58813178d4204c2acdf01317830fb16e0263d9ed80984efa602737e21dfef404ca5c5501358536404fc02510131ecf4df87c0261802b0098bf8b40263e329009c7f8b8026163aa0098f33b00263db6800985bdbffc6140ebff1f238b7fc63e129ff18f64bbfc62e42aff18620b3fc63e8231d0c7f8c5fc5efe31f535bf8c5fb5afe30bed4bf8c7c25cfe30d3353f8c2f858fe3e47143f8c7e0df7e309595df8c7dedb7e317db0f0366fc62c06ebf18b9baafc617eecbf18fcfa2fc613fea850f9f8e0bc567e39df169f8f47c527e3160371f8c5cdd47e30bf761f8c7b3d07e31f9f7ef8c277d7be309ff6ef8cbec42cdd9df18be1bb7c6196eadf18407b37c62f9e8df1852fbd7c62fbeb5f18f7fb57c65f62096ecaf8c5fc5cbe30d7b52f8c599de3e1c5f18bf8a17c61b76f9f185ddae7c62f76d9f1856da67c63db6e9f186edaa7c618f6c9f185bda27c612cef1f1f238ac7c642520b1ce8f8c300523e317f170f8edbc543e3bef160f8c2c7503e317ed7f78eb3c43e11bef18bf8b7bc63cce9ef184b3bbbc63db6aef186edb3bc616f68ef18bddbdbc7c8e2c5b0db78c3005ade317f14b78c2305cde30cf15378c5b458de31f094378c5fb5f5e30b1d5d78c599db5e31e674d78c2b6dd5e31edb5578c336d95e316a74578c7e5de5e30c415978c3285a5e317214978c7b35c5e3a4715178c824585e30a8d179860bc61802fcf18bf8af3c7f1e2dcf18bf6a73c63e12ecf18b68ab3c7c8e2ccf186bda33c616f6f4f18bbdad3c615b6d4f18f6da53c61bb6e4f1866da93c61776c4f18553a13c76f6209f0fc78c300571e317f16c78c2c7531e316677478c799d51e309676478c2b6d11e31edb7878c376d61e30cdb6878c33ed21e30b7b7078c5eed41e3e4716078c7c2501e30db17fb8c26957ee3252b357777dc610029f7185f8bbdc65266af71c028b3dc61b228f7185c8bddc62f22b7718f00b5dc62e0297718404b9dc6141ea7718516b1dc63c5a87718b7bbedc619eebb718b36b6dc7e6e29b71c1b8badc6188aab718fc2b2dc614ee8b71eb98859dbe6e30c7759b8cca45a6e3a37149b8c21ddc6e35baf2dcf68dc61132c3718b709fd5b06e30c017eb8ee5c57ae30a7b6eb8c59ed3ae3c07176b8c7b6d5ae30ddb66b8c23051ae30dd17ab8c261d6ae309db6ab8c221d2ae30a7772b8c5ae54ae3fee162b8e5cc50ae316777cb8c2a950441b9718bf8b65c75ce299718b76ba5c62fdaa9718f84b25c62da28971f738bc5c63e72b1718612b45c747429171cbd8b85c616f6a171853bb05c63db68171ff70bf9c61776be71cb98b79c613e29e718fd8859dbdce3ac51043b6b9c6113ace71858ea39c62ccef6718f33ad9c612ced67185b3a59c615b6e6718f6da99c61bb6c671841da19c619b6fa718b9dae9c62eceda7185bda69c6150eea718bddaa9c6168eca71d638a29c62fcaf2718f9cac9c610eed271add7a49c6d73ee271cc98a89c61232c2718f5ea09c61352fc7186d4af1c617badc71853ba71c61ba2ec718bb1823e358e317f16638e21c518e3c4717a38e91c568e30d156a38c269528e31f097238c5b454741a4718612b76c388e308774238d6ebdf0e399315c38dae7db0e31e194c38c5da5d0e316e95438f610590e30aa50b3b621c61802f0718b90ac1c61882d07184e8b81c320e30db10f88781c63e22a07186d8827c380e30c014038c31edff63167b5fd8c2b6dbf630ddb4fd8c36eddf6308a757d8c599d9f6309db47d8c27c5ef630b1d5bd8c5ec5af63174d64a065ec62fe2e7b18fa9a9ec62fdac7b185f6a1ec63e12fbb1bfdcaeec61af6dbb185bda6ec62ef6ebb1856daaec63db6cbb186eda2ec63e0ef3b18b4bacec63c8ed3b18b43a4ec61a66e3b185b1aa70347630c0161d8c5fc507630be17ed8c37857b63352b0f84776c6144a2090ced8ccca41639edb18bf8ab6c63ea6cdb18419a36c63cdaf5b1be3fad6c62fdad5b18f84a56c62c4af640f2d8c26c54b63332904c6716c6cfc209f0c2d8c59edf36309675cd8c265d7701d9b1844ea66c63ea6e9b18b61aa6c62e4ec9b184d3a26c613cef1b1844bac6c61aa6d1b1859ea46c61806e1b1846ea86c62cfac1b186e6a06c6179afeb18b06afac617dadeb18431a7ac6111a3928f758fdac55d6309536758c5fb51d635f61044b7dac62fe2b6b184a9b5ac62e2e96b1844bb9ac615b6a6b186edb1ac618f686b18b4bbeac612cebab18f84b6ac777029ab18f8ebaac612da16bed558dc0448d0dcab1857ea2ac617faf2b18b2985ffb656317f16958c225d25630a977158ce95d45630ddb6158c20ed056309677e58c21ec6dcdbcb18600b72c62fe29cb1866dbb2c618f66996d658c3005996309db4658c5eede9630c415a58c27443de1d4b1a06fa138329632b310699792c61002a4b185f8b12c75c6284b186c8be2c61722b8b18bc8b62c6121298b18efbba2c63feea8b18f00b22c62e0288b18404bc2c61412b0b18bfab42c6526690b1e058b82c6136ea0b1c928afcc38163478f4058c212dfe63349f06256fcc62ce2df31f198a7cc62c8aef318fc2abcc6188acf318507a3cc62ceef731853badcc63c5ad731ff70a5cc6f902e731bc6fa9cc72662c73184aea1cc78122fb318f0daecc61232db318505a6cc61b52eb318645aacc61936cb3186e1a2cc728a2f3318b70accc61a6ad3318bba832432663))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8028d314e48a58c530cdb4314c276df4530adb5d14c376db45317974d14e3725d4530b335514c2895945399c94514cbcc5e45394295914c2d8da453278b51c4648a76852e22985b2a88a62ecac2298b42a08a7e852fc29cce4af0a71b92dc29dae4a70a61bb6ec298bb7ab0a62e4ecc298553a30a63cc6e1c8fa14e50a5a961b429d214b50a76b9294298f2fb90a6145a099ed214c3005885399c94214e3725f0530ddb5c14c5eedb05317274c14c2a9dd0531e0d5414f67259053cdc94414c3105e0530b235814c798da0531f214814e7725c053165104f8680a6166ec029845b92b7b005308017fe4c5d4d7f9387c96fe4c288d3f930dd377e4c2f4d5f931ff767e4c5a751f930cd37be4c77bd6f93416d6be4c7ee52f93087973e4c25954f931fa963e4f15441b0187c98400bef2617e2bbc9c9e4b6f262f229bc98484baf263beeabc98f00b2f26952e8bc9cc98bcf263de6b3c984f9b4f2612ca708ac9e4c5d4dc7939dc951e4c240d87930d0341e4c5f4dfb9322535ee4c270dbb933e0d18d46772617e2edc98ba9ab727a712b5c8e6e4d17fc7aa18dc98bbdbd727c8e24e7edae4cdec5ab93a5c94ae4c2d95cb9317656a58697265266c5c9ce40a17266352f9c9ce80ae72662328050ece4c274442ad99c98512ba72610c6a9c99798b27262f2e89c9842bbc72615b6b1c986edb4726164e91c98553b87267aa2a1c98f06917fb83931f8d40e4f17c5fd939d895f64c31edbd93167b4f64c25eddd930adb5764c376d9d93083b4764c24eded9308a75b64c599dad9317174b64c5e5dcd9309db5364c239d8d930b974364c7c75f5930b1d5d64c57d5b5931ff54d64c2fb5d593cd495564c2ce59593b1494564c5d4de5931f535964e9325a593e4c94964c2975c59317c35164c7f0d859308234164c2f4df99308b75e64c7fddb9931fdf4e64c34cdd99346875664c5ff599930a254664cbcc5e99308635a64c7c15a993ec214a64e8d2417fde4c9e464b432349931f536264c293d099317cf7c64d1a1d71930d336c64c5ff531931f057464c591551930b337624723263ea688c98befbc3261a66b0c98599a5123a1930c014864c2275c1931f535064f5d2581930a954064c2655fe931fd75fa4c5dddbe930c9f4fa4c377dde93083f57a4c7a359e930d3347a4c5ff5ee9308635ba4e8a04147dd7498ba9a5d263ea6e749a343a9d263e0ac74985f2a1d262c8afb498622aed275a12db498bfea6d261a66eb498599aad265e62cb498591a2d278692f3498be9acd26166ed3498efba4d262bfee349d7d0a8d262be6e2d0e1a4d2b7d0693eb097ea4c7bcd7a9315f36ea4c25953a930ce576a4dc22d5a931e5f653073526113a8d498fa9bd527fb12b549859cb552762929549e724b95262f86a5498b11b15263c468549865bbe526101eb9498be7b652614be99498befba5263dfea949999bb2527956289498b78bc52745029640d8a4c7ffda293160348a4c5cddc2930bf750a4c7b3d82931f9f40a4c277dfc9309ff5f24c5ff5bc93dd614f24e8a05dc93df615724d36cc1659ce49844ea39262ea6f6498fa9ad9261a66d6498599a5926144ae6499798a992610c6c6498591a192612c6fa4985b1ae9262ffada4985eea69264f16ea498f5eaa927d892ca49ce24a292614baf24986e9ac92617a6d249845ba49263feee2498b4ea892617fec2498af9a0926ffbafc49e2a8af12614b6dc498685b9543389394497c247b1262d9eac4984ceb3126937e8c498417bd1261796b4498be5b51262be6e620ca24c2005c89317155224c7c558893089f4224c7b7c94fdf8498ba9ae1275f12d8498481a61261a06e8498be9aa126166ec8498efba2126153af0498affac1261386d0498af9a41261936e04984cda81278122c0498505a01263e16ff898f0cafe261232df898605a7e263c96ef8985c5a09435f134adf67c4ed3851f139b897bc4c2fc56f1317536bc4e2e252f13a38973c4c59454f13094563c4c35150f130b457dc4c797d7713c0716dc4c57cd6da19b8985f8bae261212ab898507b2e262be6df70c5c4c2fc5e713175359c4e8e25a713094549c4c2d15c7134fcb0bb768e27bee2c3898f79a0e2619caca60fec4c30057b1317816ec4c210418c19d898600bb6262fe2ad89844eb36272be28d89856dbd62619b6b589867db56262ff6958985e3b96262d4ea5898bb3b16262d2e85898b2bbe6278d12b989858ab6626152a99898b4aba626132aa9898febb26262eee89898527bc626193eb18986efb46263fbe9189fb44b8627dd12a18984c6b0626194e81898553bfa263db6be8986edb7a263cce9e898bbdbc7c3dd1317f15744c33c59d1316d14744c84a43d99f6898b9cada274d12d6898b22a5a26147ee6898bfeaa1434d134fe10bf871a26180286898bf8bea26113aba898fa9b6a270a129a89a37fbaa268d0eaa898f82b2a26182a8a898f72bca2617cab2898b22b4a263f0a9289d684b8a279612a289858eb0a263cce828984b3bf2263db6bc8986edb722616f69c898f7dbb226140eac898613b32263f2e8c89f238bd2263e12b48986d8b52263d9294898f78b92275962a4898b28b122613a284898f50be2262e22b889859cb62263d9a98898646ba226151aa8899798b2226b2868889f044bc2263e06b0898641b422616ba908985b485963c113089d5044c7d4d81139d094044c5ed5fe130d335f84c5ff5be1358534f84d2e1dde1329715784c2f759e1315f34784c5e0dee131e755b84c57d5ae13c7094b84d2d6dce13168f5384c7995b781c7098ba9a1c27d612fb098481aec261a06db098be9a6c26166e4792f584d2b7d5613e4b15a7072c2618028b098bf8bcc262fdab3098f84b4c262da29309f238b8c263de2a3098bbdb0c262f6283098ba6bf4261bb6bd098620b7426154e2156ce84c7fd5da13451747406b4262f86cd09865ba3426101ef5098be7ad42614bed5098befa54263dfee5098bffa94261672c50985feaab830a130b397c84fcfc572130c156c84c7b9532130be57484c59155213) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4e6f06a975066180294198fa9b9067b7d2a419cff4b1067528284198f90be06793d2b8198560b6067e3d298198431ba0661a66a8198b4bb20663d2e881984cbbc066172eb019856db40663db6901986edb80661076a0198453b00663d7680198b93bffa612f6bfe98538b7fa63c1adae8cff4c7d4ddfd30dbb57f4c2eed9fd317bb47f4c2b6defd31edb5bf4c376dafd30b274bf4c5a5dcfd30ca753f4d925d8fd31e0d43f4c34cdf7d3161d5df4c218c1b19dbe98bf8a6fa6113aebe98b68aafa613a2cbe986e8a2fa63e12f3e9863dacfa62cf6d3e984bda4fa615b6e3e986eda8fa61076c3e9865da0fa62e8efde98453af7a62e2edde98b93a77a6172eede9a3ffab7a63c1acde9b117a37a62e7a1754faf4c5fc56bd31f536af4f67a52bd31f0972f4c31ed4bd3097b62f4c2b6d0bd3083b7cf4c599d73d30b971775767a612da99e98b68ba7a6163aa9e99e73827c393d30c0144f4fae0418c1f1e98600ac7a62fe2d1e98fa9a47a63e82e1e98560a87a69c1ec1e986eda07a62cf6fee98bbdafba6132edee9b24ba7ba6f8feeee98f84abba61a66cee98b0eae1031dd31e3f7b74f13a43e7db6e98efea7383add3089d4b74c298dcdd3493305c669ba62c06c6e985fba1ba63d9efae98fcfaeba613feaae8ed74c5fc535d30cf172d87aba62cdaf8e8d574c5ff5c9c1cae98400a2ba7b9d2f2e9fa74acba61652d2e98b94a4ba63f1ee2e98b67a8ba6179ec2e985a7a0ba6105efce98efeaf3a6145a46beee74c2f7d39d308df7674c30fd59d31dfd6674c28b519d30b8521437d3a62ffab4e9ce70b53a7285294e9c334b93a774d2a4e9db94b938389d31dfd4274c28b539c1f8e98bfeb03a371d325436c74c786d31d30d1b7474c282d51d30d0b6474c5a2d11d30d4b7874cc6a561d3e0e90b48743a63fea90e99ce282ad3c1d32dfd5074c2845e801c0e9d014a03a79ed2ff698f7bafda63e9edf6986cfa7da615beef698f3fabda61afee4e0e7b4e9da51ed30b577bb4c335d6ed30bd76bb4c20dd2ed31f3773b4c2addc9c1a769f5b4b1da63c8a876984bbbeda6109ebb69854fb6da610be9b698b2fb9383d6d31e3555b4f8da596d3160345b4c2fdde6d31ecf59b4c7e7da6d309df49b4c27fdc9c1e369d394a8da61002c369dab4a0da62e2afd698f8aaf5a616eedd69844fa75a63dbeed6985efab5a61a02cd698f80a35a63d3af5698bce953fb6ad3f1696ab4e73852ad3856972b4ee5a54ad31fcf62b4c7f7d8cd1856984e7be5a61bbec668dcb4f25a5b2d3a9694cb4f19a5d2d317b772706a5a62eeee4e0e4b4c313d12d30c9f6d347c5a6113ab1698fa9b45a62f8691698b11b85a61246a1698407b05a614be81698f7fbf9a618febe69f334b79a62ffe9e698b22bb9a66caeae698f8bb39a63db68e698653bd9a63d1ab66986cab59a619aa9669be40834d3ccd30a2d5334c2e156f41c669ed34a73830cd316f77d34c28b4141dba69ab4382ffbb4d308014d34c3005d4d317535534f41a594d31fc34534c208de4d30a235934c374da4d30bd34934c7fddc4d3169d5134c2e7584d30cd34134d5a1df8d30bff5e34c5915b8d3fca94e34c77bdd8d316855634dafbd98d308af4634e6725e8d38dc95a34c376da8d309db4a34c5eedc8d317275234c2a9d88d31e0d4234f6725f0d30c415c34c2085b0d3416d4c34e21a5d0d31f215434ea50590d316516be4621a711a2f0698ef8ac1a612ca94e0e834c200520d30bf17034e86a540d3cba96034c364500d30b917fd4c5e457f5309096fd4c77dd3f531e0177d4c5c055f53080967d4c5bdd1f530a2d7bd4c33556f537c816bd4c283d2f5339d373d4c59154f53fca963d4c29dd0f5316857dd4f92c5775373f76dd4cc46537530c5575d4c256d57530a0b0fd572ea701528ba9c9d4bcea7ad52b3a9e854b4ea62c8a9428c9d4e76a5c753942951d4e8a058753297141d4c7ce5fb53df615ed4d6b7dbb531f057168676a617e2eda98ba9ab6a62c8acda9fe54a36a73392f5a9c6e4ad6a61bb6d5a98bdda56a62e4ee5a98553a96a660aec5a98ef8a16a63c1af9a9b7f4ae6a62ca2d9a984e8a66a79b92e9a98fd9aa6a64102c9a98591a26a6bfaaf1a9f258ac6a613e6d1a984b2a46a619cae1a9c9c4b29834353ef2960d4f02a50353d6a97f54c5bdd7d5308776f54c28b53d530a0f7754ff2a55d530a776754c5a151d530da97b54c2b156d536c9711a375aa617e296a98ba9b9aa70152a6a9e854b1aa6128a86a985a2beaa62e8abaa98604b6aa62c5e9aa9ca14baaa7f952aaa98bb7b2aa62d0a8aa986d4bcaa7c882b2a9848cb4aa619c292a985e5b8aa63c16a2a98bc5b0aa63e5682a9846882ee3f9531f535e54c3745b953461f4e54c798dd95390a95654c376d9953177b4654c299de95309675a54c265da95308574a54c2c75c953a8a95254d39fd89530d334254c7f15f1531f895c54c5dcdb15308754c54c254dd1532911203c6a2a6104ac8a9f800a22a6b642f0a9d4a0ac2a63f6a720ee854e5725c04190a98b93b82a6154ea0a98f0683633815308995194602a62ea6ff298481afca61a06df298581a7ca62fa6ad28f794c7c155e5316456794e50a51e53e7297b94f5ca56e5366870aff75ca74712972984f9b7dc3ce531df74dc469ca61002c72984c0a1ca61652fb298b94aeca61202db2984cea6ca6169eeb298b0caaca619aacb2985e5a2ca61056f3298f05acca63e16d3298435a4ca61ad6e329862a8e74b46539ce16194c5d4d0653f9297e94c240d7a530d036e94c2c0d3a5317d37694c77dd5a5317bf6694c270d1a530cd57a94c326d6a53099b6a94c282d2a531f0b7294c7dad4a530b8b6294d90450a53668b40707e4a61002b92985f8b64a6113a9929d314ba4a61b22a9298484b24a62e0289298b7bbc4a6145ab129866ab44a6f90291298507b84a673a6a129cce4b04a61b2a8129c6e4bf8a61bb6be298b93b78a6154e9e298473bb8a63c1aae298f46b38a616468e298f31bd8a614c6b629853bb58a617ba96298b42b98a63d7a) (ReplayFast.packedGroup 6 0x803984e9bff663cbebfd98bb7b7f662c5e9fd98ef6bbf661b52afd990638286b9fb3175347ecc3175efb309035becc340dafb317d34becc77ddcfb3172f53ecf62041385c7d98600a1f662fe2fbd98ba9aef663ea6dbd98b76a6f662fdaebd985f6aaf6765b2cbd986eda2f6613b6f3d98bddacf66154ed3d9cf6ca4f662da2e3d984e8a8f661ba2c3d98f84a0f661882fdd993c5af76612f6ddd98410a77661076edd985cbab7661a66cdd98599a3767e3b2f5d9e4ecad76618bad5d98481a57661a06e5d98b81a97662fa6c5d98efba176644a6f9d984f7ae7662e5ed9d984e1a67663ccae9d985e4aa7661b523f6ae4ecfbb6513b3d1d94e707c7662ea6b1d98fe1b2363a3b3e72970ec647661132c1c8f0ecea36543b3d72960ecc797d03b3176f7f6cc58bd7db315f36f6cc2a8cb13d9ed9d6ac83003ddb30801576cc2ca59db30bb7476cc7e3dedb30bcf5b6cc20bdadb333014b6cc57cdcdb30b85536cc372d8db317cb436cfb125f5b30a0b5d6cc342db5b31e4b4d6cc262dd5b30bab556cc5a6d95b331a9456cc5a45e5b38b010f486cb662fe2d2d98fa9a4b662cf6e2d98bbda8b6612cec2d984cba0b6610aefcd9ab3faf367a3e2dcd98f84a73661a66ecd9907dab3661666ccd9f6d8a33663ec2f4d9853aad366b642d4d98591a536616c6e4d98400a93662ffac4d993c5a136721b2f8d9e46cae36751b2d8d98f94a6366131ee8d9f220bb12351b3d0d94e70723662ea688d98511bc3663bdeb0d9b5f7822bba1b3e729406c643662ea6e0d98b81a836613dec0d9f22085cbb01b30bf17facc5d4d7eb3a3896facc2d153eb3176f77acdafbc2c5daf598fa9b3d6610168f598b22bdd670cb2b7598b36b5d676ab297598bf6b9d6617daa759c5acb1d661bb687598b3dbed662ef6bb5984cbb6d6610ae9b59c2d8bad6697feab598699b2d6614eaedb0c5acc3005e6b317f159acc7d4da6b317bb49acc2a9dc6b3089751acdf2bd86b3805941acc34cdfab30b975eacc20edbab3097b4eacc7c25dab316d156acc27c59ab3174d46acc7c85eab3215764f46d5663ea6d559858ea55662ccee5598f33a956612cec559856da15663db6f95986edae56618f6d959867da65662d2ee9598653aa56617cec9598fcba2566112ef159be57ac567a3e2d159ed20a456782b2e1598699a85661a269798e0acc300502b317f17f2cc22757cb308636f2cd6c853cb33d51772cc254d5cb3cdc9672ccf49d1cb316e57b2cc5cf56cb31f4d6b2cc7c252cb31ec9732cd2cfd4cb31721632cc274593d186598600be9662fe2ba59844eb69663ea69a59e7ccba967b832aa5986edb296613b68a598553bc966112eb259be57b4967b0b29259dc2cb89661a66a2598f36b096610c68259858ebf1667aa2bc598b33b71663cce9c598b9ebb16615b6ac598f6db3166967e8c59863dbd16619f6b4598fcbb51662da2945984e8b9166a322a459a846b11663e128459e4f4be1662dca77f6dc2cc5b0de131d8598bf8a61663ea6e8598b61aa1662fdac859c02ca21661a66f0598b4bac166172ed059856da41661076e0598f13a816612f6c0598406ba10300b3089d7fccc79b57f3308636fcccf5453f33095377ccc5cf55f330b4d0f4673e663ea68f998419bde661a26b79985f6b5e672e3297998600b9e662fe2a799844eb1e66134e8799844bbee66f95ebb99ef20b6e66dec29b9984a9bae6618faab998b3eb2e66151a8b998446bce66179ab399858eb4e661b6293998f90b8e662ccea3998f33b0e6793d28399856dbf6663db6bd998fa0b766618f69d999923bb66616f6ad998f84b36662dca1f88c6cce9665eb3395995accc202dab33eae90f2765666105ee5998af9b2ba34b33b99962ccc58550b3316457cccfaba51dd1b999ccccb66661016f4e8ccccc5fc5d3331f5354ccc5b0d9333eae944cce3ba5e333d51958ccfd265a333ea9948ccc20cdc333de9950ccc376d8333ae9940ccc5b45fd331f095f4ce2c6418f5de998bf8a7a662cf6ee9984b3a76c35d330c01674cc26ed1d3317bb7b4cc5c9d6d330aa76b4cc225d2d3309f1734cc78354d331f21634cff0650d33d6e97d4cf27a575333f756d4cc7a9535330ac14e0c7aa661802aa99faf4b2a66f8fe8a998678bca663e42b29986edb4a6793d2929984ddb8a662e4ea2998553b0a6615828299f8f4bf267f832bc998f06b7266967e9c99d000bb2663e26ac9984c6b326738328c9984b68f8a3e9330c015a4cc5fc5a9331f534a4cc5b0dc933f719524cc33c589331f21424cc7d25f133c9e95c4cc2b05b133b0994c4cdf1fdd1330ddb544cc2a9d91334b3f444cc34cde1338b190b4b6c2662d86d099c58ca4266113ae0998593a82662ecec0998b4ba02662caeff198f06afc67b832df1986eda7c66154eef19844babc669c1ecf19eb74a3c669d5e206cfb8cf9c656e33a9416b8cc5eed2e330ddb6e0c79c661802a7198b61b1c6613a2871986e8bec6793d2bb198450b6c662e429b19c98cbac66174aab198f64b2c6619f68b19856dbcc663c4eb3198b33b4c66101a171cc98cc7d4dc6337c7f518cc376d86330887418cc361dfa330b175e8cc225dba3316b94e8ce4e85da33b519568cc218d9a33168d468cc34cdea333511058e6d466e96a23e6ea8cc30052a3317f1728cc7d4d4a3316c3628ceb8650a331fed7c8cc5b25723308c96c8cf706532330ddb748cc5eed52330887648cc361d12330b17788cc225d623309f1688cc274522330dd1708cf27a5423316b9608cc228502331e057f0cc895d7c3308636f0cc5a353c330d33770ce88642d2dae198bf8b3866113a8e198fa9bd8662d86b619ea0cb586619e696198bb9b9867b832a61986edb1866137686198bddbe866112eba19b7b0b68661aa69a1984a9ba8663cfaaa198f31b2866690e8a19fe0cbc86613e2b2198b68b48662d1a92198f84b886618f6a219856db08663c4e82198b338be43f8330c015e0cc7c8414e1dc198b61938fb3833089d760cc26ed58330897660cd383d18336f617a0cc29c56833))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd3f9a9a6a4fe68cfae3f9baf6a8fe7baf2c3f9e77ca0fe76b02fdf98af8af7e61b76ddf985dda77e62f76edf9843dab7e615b6cdf98f6da37e61bb6f5f9841dad7e618f6d5f9867da57e6198ee5f98593a97e62d4ec5f98fcba17e6124ef9f984b3ae7e6152ed9f98b06a67e6101ae9f9e0fcaa7e641f6c9f985b6a27e6163af1f985f6ac7e61a66d1f9a846a47e617bae1f9853ea87e62cfa0dcce0fcc5fc503f31f097f7cd89a57df317ed6f7cc26953df3252b777cc5c4d5df30a350f6673be62c628ef98fd8bdbe6163eb6f98642b5be7c5a296f98532b9be619caa6f98bfcb1be62d5686f98f55bebe63c16baf98685b6be62c16daa0cd7cee3a5c9c1eaf98be1aabe63dfeaae8e57cf8be515f317c3797cc203d65f317df697cc7bfd25f33f4304b778be61002a2f9e67cb0be62e2a82f98f8abf3e63dbebcf985efb73e6135e9cf98bfebb3e673a6acf984619f00399f3b8f9467cfe3e5e9f3e7795a7cc7bdda9f31df74a7cc7fddc9f30a0f527ceb5e589f31dfd427ccc92d39c1f8f98405b23e371f31fff6c7cc7dfd31f30cff747cc57dd51f33f430637723e6100288f985f8bc3e63ffeb0f9f3bcb43e61b2290f985c8b83e62f22a0f98f7bb03e62bee80f98efbbfde63feebf798f00b7de62e029f798404bbde61412af79863bb3de62ffa8f79adabbdde64762b7799d60b5de619ca977985b2b8cc3cef3f37953bce1de58ef31e6f557461de62ffafb798fffaede746f2db799dd8a6de619feeb79eed0aade70c22cb798672a2de616cae4b0f9bcc5d4d66f31f9d69bcc240d26f30d0371bcc8b0c14dda3798f3fb0de61afe83799dd8821bbfaf317535ebcc2c0c1769dd79a33ea75e6ebdaed79ac17966bb5af3090d66bcfd5e51af317fd50147d5e78af2b5798f22b55e612ee95798427b95e610bea5798b2faaba38af3a6e942bcecae5f2f3dee14cbc6e5e6beaed97986d193f2b32f3175374bcc7ffd52f385b964bcf2ee512f30d9378bcc591562f34f4f68bcd11fd22f317fd70bce738542f3f27960bcc7f0d02f308237f3cc288d7cf30dd36f3cc2f4d3cf31ff7773cc5a755cf30b9d673cc334d1cf39a797b3cc2cb56cf31f8d6b3cfaba52cf3d719733cc77c54cf30dd1633cc77bd0cf316857d3ce21a574f3172b6d3cea9e411559a798ef5ba9e617d6aa798505b29e61a168a798605b9543e4f31fff593ce3ee5a4f31f8d493cd19f5c4f3aab1513cc2cb584f30dbb413cc2eedf8f317bb5e3cc77adb8f30beb4e3cc5fadd8f30adb563cc7b6d98f30ddb463cc282de8f30d0b5a3cc2c2da8f30c7b4a3cc7e5dc8f30c0b523cc256d88f3098b423cc5a6df0f31fcb5c3cf3ee5b0f388794c3cc7bcdd0f309f3543cc5d9590f32f816fdc621e61b86f07985e1ac1e63c86d0798541a41e697fee079858ea81e6f49ec079ef4ca01e63cdaffb98689afee6e44e3246efdcf92c53f73091977dcc78655f730ce5545073ee749021752c7dcfaba5ef73d7195bdcc5b0daf7315f14bdcc77c5cf7316d153dcc27458f73584d5e5861ee61b76fbb9843daeee615b6dbb9841da6ee62eceebb98b4baaee6152e49aee5dce8ee517731df779dcc57fd677315f369dcc77f527739ce171dcc2e155c61a3b98bfeb0ee739c283b9f2dcbf6e62ea6bdb9fadcb76e63f869db98411bb6e63feeadb985ffb36e62be68db985c2b8543eb73d5b95adcc283dc9c1d5b98af9a56e6170aeb08f2dcc797d4b7315f362dcc2e15c96185b98400be6e61652b9b98b94b66e63e5299b98fc7ba6e62d9ea9b985e7b26e7ab3289b98bfebc6e70d72b1b98b22b46e688fe91b9a33eb86e75562a1b986ddb06e6177681b9856dbfae63db6beb9863db7ae63f2e9eb98f27bbae62c32aeb98b36b3ae61b968eb98be5bdae6163ab6b98505b5ae61a1696b9a5ffb9ae612b6a6b98b4db1ae615063ab8c35cc20bdf57333015d5cc793db5730bcb4d5cc59b5d57391d9555cc782d9573eed9455cc2a3de573162b18036cae61002d2b9c6cca4ae63f1ae2b9d7aca8ae7da72c2b98b79a0ae63bcafcb9840aaf2e62c2adcb99b00a72e62d2eecb98f4bab2e6132eccb9856da32e63db6f4b986edad2e61b76d4b984c3a52e613b6e4b98443a92e62ffac4b9de9ca12e64f16f8b98b5cae2e7ba72d8b9f05ca62e61652e8b98454aa2e62d9ec8b98417a22e6937ef0b984c7ac2e7ddb2d0b985e5a42e64f36299af05cc5d4d4173f739605cfbce501730bd37f9cc7fdd7e73169d6f9cc334d3e73824905ff7bce61002af3985f8b3ce7f6728f39f19cb9383ee7317535b9cc7e75ae7317d34b9cc77ddce730a9d539cc36758e7309ef439ce94e4123dfb3986c8aece61722db398bc8a6ce61212eb398f00aace62e02cb398404a2ce6141ef339853bacce62ceed339ff70a4ce6ff3e9730f19cc2fc546731753619cc251506730d457e9cc2d15cda1bd3986e8b04e3ba731fb14e9ce84e50441ed398400ab4e62ffacd39c29ca34e62cdaf539c8ecad4e76c72d539e7eca54e63e0ae5398622b70e34a73f091629cf0245430185398f27be4e62ea6b939d71cb64e63f3a99398481ba4e61a06a9398be9b24e63bee8939854ebc4e61b3ab1398affb44e6138691398af9b84e6170a9048d09cc274413e1c1398600a04e62f76fe3984f8af8e63e42de398fd8a78e793d2ee398660898035c7308f7671cc2cfd1c73169f7b1ce8a043e7db6398b36b58e723b296398400b98e62ffaa639e3ecb18e6163a86398b33be8e63cceba3984b3b68e61ace9a39856dba8e63db6aa3986edb28e62fb68a39866dbc8e618f6b2398593b48e616f692398653b88e617cea2398bddb08e61a4e8239e7ecbf0e7c872bc3993c5b70e7e3b29c39ea1cbb0e61152ac398417b30e7ddb28c398547bd0e6131eb43984519afbba8739ce14a1cf9ca59071e4398600a90e62fe2c43986e8a10e7af42f83984f8ae0e61b62d8398f90a60e63e12e839e4f4aa0e63f8a3bf4e41cc5d4d1073d039781cf2765607316d36b94740e617e290398ba9b80e63ffea039eb94b00e62c12) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe9c58413aa7163c4ec9c58b33a27162f2ef1c58fe3ac71612f6d1c58f84a4717688ae1c5853ba87179d8ac1c58406a071616dafec5ca2282c737d8b16c36f62c20353d8b17b57762d74f55d8b0b6d06ba73b16113a8ec58bb6bdb162c4ab6c5a846b5b1617ba96c58b89b9b17c58a0d52d362c7d4d8d8b59af4362c34cdf58b0b335d62f0d15b58b0a774d62f8b15d58b0a255562c7acd958b08774562c254de58b0da95962c2b8da58b09194962cdc25adc1e2c58bf8a8b179e8ac2c58f84a0b162edafcc5847baf3162fe2dcc5844ea7317b18aecc586aeab3161a7accc5a846a3316dec2f4c58bcbad3163f2ed4c5862ba531615b6e4c58f6da93162fb6c4c585e3a13163ccef8c58b13ae317888a0b1cec62c2275318b1f537462c2f75518b3d516462c5c4d118b167d7862c2c8d618b0ab36862c3735218b6bef7062c33c5418b08776062e8e85018b0be17fa2c35ed7e8b1f7b6fa2c2b6d3e8b17db77a2c2f1d5e8b162719c173d1618028f45844ebdd163ea6b7458b61b5d1618f697458f3db9d1615b6a7458bedb1d16104e87458f13bed162f2ebb458fe3b6d16101a9b4586b6bad16a11aab4585eeb2d167aa28b458b89bcd162cfab3458559b4d161b9a934599c1b8d163e42a3458fa0b27a3868bd945044e60d1617e2fd45844eaf5162ea6dd458fa9a7517c9c2ed4584a2ab516168acd458604a35162c12f5458b69ad51613a6d5458bf7a55163d3ee5458642a9517ec8ac545acd7a15161a66f945f4a2ae5162eded9458631a6516104af010f4a2c7ffd528b80c164a2c372d128b0bcb78a2c282d628b1e0b68a2c2dad228b1f6b70a2c33ad428b0a1b60a2c786d028b081b7f22c28357c8b1ded6f22c7ffd3c8bfd797722c29b55c8b4d3d6722ebc151c8b17957b827d9162fe2b645844eb59162d8696458b4bb99161b2ea64585cbb191615b686458bedbe9161076ba458413b69163c4e9a458b33ba9162f2eaa458fe3b291612f68a458406bc9163e12b24585b6b4916163a9245da22b89162edea245ca22b0917018282458b12bf116a11abc4586e5b711617969c4585eebb1167aa2ac458505b31163c168c458f5ebd1161646b180da22c2b45a88b1fc5609c651162fe2e4459d25a9116c9a6c44599c1a1116159af8458b44aa503708b089d6c22c5c4d308b167d0b667a1163f62eb40d422eb5e48299c845ca42a2117e90af0458405ac117008ad045d022a4116121ae0458efaa6663408b678d6022d0535bf098045c2d8bfe175eb2bf85c7c2bee13bf0b17f54fc2eb5e5df0bc78557c2e1e159f0b85b147c2c7ec5ef0b0ddb5bc2c221daf0b0d874bc2c5c9dcf0b09a753c2c225dd681c785fdc2a1e16ba9ae4e0fdc2c3005770b089d6dc2c7d4d370b16c375c2e16c5570b344765c2c376d170b0abb79c2c5eed670b088769c2c5a1d270b172771c2c269d470b08e761c2c279d070b1e177ec2c225d7b0b1eb96ec2c58353b0bde4176c2f1a155b0b9e8566c2d7cbd1b0b91857ac2c599d6b0b1e676ac2c2b6d2b0b1edb72c2c5a5d4b0b0b7b62c2c7e5d0b0b59af7cc2c34cd730b176d6cc2d4235330b0c0374c2cf545530b171364c2c59f5130bd9b178c2d8075630b0cf168c2c7d043f1191858bf8b86163e3aa1858b8eb06162eda818584c4bfa1613e2be85e09cb7a16159a64d2cf42c5fc5dd0b1f535742ef2159d0b1f094742d66bded0b0d335b42c31edad0b0adb4b42c599dcd0b1f1d5342c2ecdd509c6858600a1a162fdafa8586d8aea175282da858f66a6a161182c340f542c3005550b089d6542c7d4d150b1f1d7942c5c75650b16b36942cf545250b09537142c7cf5450b0acd6142c5de5050ba9417e42c23041461bc858bf8b72162d2e9c8585cbbb21615b6ac85841db32162cce8c8584bd8c4a3e90bf8855a42c283da90b1e5f4442652161b26e485fc42a9217b10ac4858bfaa12175af260f6fc42deb75710b17f556bc762162fea9885d6bcba216abbaa280d442c2f5d910b1f374442c5fd5c9c1f0858b9cac2161052f9c0e842cab05210b0c7b7042c59ed410b097b6042c2b6d010b0ddb7f82c20ed7e0b17176f82c239d3e0b0b972cd77bc16170a292ad782c20059e0b0c0b4782c7dacec3df7058400adc1612bad7059f94a5c161796e7058be5a9c161056c7058f05a1c161a16fb058f85aec162dd6db0584c5a6c162d36eb0586b5aac161a6acb05d182a2c162eeaf30586e1acc161386d3058672a4c163fbae305fe2887a43460b08016182c5a45060b0c917e82c33957a0b16416e82c2f0d3a0b1fdd0b867b4161002ad058645b34162d168d0586e5bd4161936b5058b48b54163d2295058f0cb94161232a5058b70b1416144285058b4cbe4176482b90585de8270bb20b16d54c82c2845d20b2ab15482ca32419e9c9058af9a24163bfaf105f5e0b2b83620bf3796882c3615220b17fd7082c5d65420bcfb96082c326d020b0a9b7f02c5a6d7c0b099b6f02c282d3c0b1e0b7702c342d5c0b1f0b6702c792d1c0b16cb7b02c332d6c0b17cb6b02c2e2d8d0196058fa9b981618f6a605853db181612f68605856dbe8163db6ba05841db68162cce9a058f2bba816172eaa05868eb281742828a05c02c834cbe40bcec15902ed305a40b17354902c282dc40b21495102c302dc0c1c2058400a0817d80a0bf0fe02c354d780b0b536e02d66bd380b4eaf14b17b0161612ac058b70b30163c928c058b2091e3be80b1e35657c6d0162fe2d4058614a50162c521f08f202e5fe5480b0a9d6202c3675080b17fd7c02c2005700bcfb96c02c326d300b0a9b7402c5a6d500b099b6402c282d100b1e0b7802c342d600b1f0b6802c302d200b1e4b7002c5b2d400b0ccb6002c5f2d000b0b8b7ffccc6a57ff34b516ffcc5a453ff3a8a177fcc28855ff3091967fcc32142bd18ff98affbdfe6f5bab7f98af9b5fe63bfa5e94cbfcc5d4dcff39af953fcc208d8ff30a2343fcc35fdf7f3ad795dfcfafe5b7f30bff4dfcd37756dd1ebf9844eaafe63ea6cbf98b61a2fe61016f3f98bfeacfe7bb42) (ReplayFast.packedGroup 6 0x8934b72c247dcdcb0c85201e69b962fe2c6e58fa9a1b97c9c2fae5c972aeb9612a6dae5f7b2a6b961a26eae59e08aab961a66cae59e93a2b963e12f2e58bf6acb96163ad2e586b68357b25cb17f17172c227545cb1f536172ed39505cb0d337e72c344d79cb0bed6e72c354d39cb0b1d7672c2cf559cbe7656672cacc519cb0ba57a72cd84c3e11b4e58fa9b53961066c8c8ca72c2275c9cb1f535272fa39589cb0d334272df1fdf1cb08635c72d2ffdb1cb47ff4c72c34f5dec9e8e5844eaa3961a26c8e585f6a23961aa6f0e584a9ac397bd32d0e5859ea4396174ae0e59598b9d9341cb089d6072c344d01cb54df7fb2c354d7ecb09536fb2c31f53ecb0b3d73b27bd9616a6af65ba5ab9d939ecb17f147b2c2fb5eecb2b315bb2c2c75aecb0ba54bb2d52343e11e765844ea9d962d86c76585eea1d965d8e0c02fdb2c5ce45561bb658600b6d961a269b6585f6bad962d9aab6584e6b2d961b420a34c5b2c354de6cb0b5359b2c5c4da6cb0d13500064d962e72e4e0f1b2c276d46cb0d3b61b2c5eed06cb08877eb2c361d7acb08c76eb2c5c9d3acb0aa776b2c269d5acb08e766b2c785d1acb08977ab2c2ce56acb17fd4ab27559611420c40cab2e80a5cacb0c0152b2c5fc58acb089d42b2f7995f2cb08515cb2c3145b2cb0a514cb2c35ddd2cb1f7754b2c5fdd92cb0c0f44b2ea505e2cb0db758b2c3615a2cbfe6548b2c2bddc2cb7caf50b2f5ba582cb0bdd40b2c5c4d43f1fe658496af997bf0266deef32c20053ccbad257732d0bfd5ccbf3a56732f44951ccb17537b32fc8956ccb9ce16b32e89952ccb1fc37332c208d4ccb0a236332c2f4d0ccb088f7d32c361574cbff916d32c24b534cb08297532c7afd54cb86116532df2bd14cbcf917932c2c7d64cba1a56932ce1cd24cb1def7132ea044115da265fe32b09961b0a82658487b9383f8cb08015e32c2fc5b8cb17534e32f92c5d8cbb3a55632c7bcd98cb0a654632c2595e8cb0ce55a32c2d15a8cb0c094a32c5825c8cb090f5232c24b588cb1e9f4232df2bdf0cb87a55c32c5fbdb0cb462f4c32fc195d0cb0a0b5432c5a2d90cb0dcb4432c8e4dda09f0658fffac1961816d0658555a419616d6e0658fb5a81961436c0658f0da01962f36ffa5febcafe963bdadfa5b3e7a7e975e0aefa5a69eabe97b20acfa585e5a3e966b26f7a58509ade963c16d7a58b17a5e962ff2e7a58f95a9e975022c7a58f389ee330f4b0c017dd2fad05774bcf916dd2c21c5374b1eaf75d2c3105574b0a4165d2ce2cd174b0a0b76827ce9610beaf24d9d2fc895a74b9ce149d2f92c5c74b1ef351d2c27cd0711c3a5d408a0e963bdefda5d0d2af6978b4adda5848ca76963c32eda5d0c0ab6961816cda58505a36961096f5a58b95ad6961936d5a586e1a56961786e5a58f21a969615068a10e2d2c20050b4b0dcb7cd2c2f2d734b1fcb6cd2c282d334b1e0b74d2c2c2d534b0c0b64d2c792d134b0aab78d2c7cad634b0a4b68d2c83c5234bb81170d2f0044aa5da1a58532b069619ca81a5cb52bfa974302bea586e5b7a9617969ea58fe5bba961416aea58f05b3a9616168ea58f25bda961556b6a58f95b5a961496aaa4cb52c302dcd4b160b5352c242d8d4b0a0b4352c782df54b0d0b5d52c212db54b172b4d52c5aadd54b0d4b5552c9b8d7021caa58400a2a9617e2f2a58ba9aca97814ad2a5840fa4a978742e2a5d452a8a96128ac2a586a2a0a96168afca58b69af296121edca58496a72963d3eeca5be57ab2975022cca58bb7a32976702f4a5c060ad2961b96d4a585e5a52961416e4a58f05a92961556c4a58f95a12961736f8a5dcbcae2961aa2d8a58f38a62961b02e8a58574877e3514b98916452cc465114bfcc17852f1245614b09196852c7865214b170f7052c24b5414b20f17cc8702962d3e80a5cc48bfc96103ebf25e1d0b7c9662329f25e248bbc96c7de092ed792c21759e4b1f0f4792f3ee5ee4b9ce15b92c3615ae4b092d4b92c326dce4b169b5392c2afd8e4b0a0b4392c342df64b7caf5d92c302db64b17cb4d92c2465d64b1e195592ecc95964b091f4592ff495e64b63ef0b976cc961802d325f5a0a4c9610e2e325e7c8a8c961882c3258537a0c9614822c70fe92c20057a4b091f6e92ea0453a4b0ae97692cbf1c13ddad258ba9b34962ce28d25f892bd49610bab5258be9b549610be9525854eb94979f72a525f422b149619368525854dbe4962d36b92584cdb6496123e99258505ba4963c16a9258685b24963e16892586429336be24b08015892e8495a24b17154892c7c55c24b089f76b4684961802c125c912a04962be2fe258ef8af8968d0ede258bd8a78962c1aee258620ab897bc82ce2585e0a38962d82f6258b61ad897e44ad625a211a5896a322e625d912a989618f6c6258f3da189615b6fa258bedae896104eda258ef3a68963f8eea258406aa8961adaca2599c1a28963f06da40f912c791536d1b2258fa9b48968cfa0d32c912f8f15c44b165f5112ebd65844be8454112f1905f84b160d5e12c2c7db84bc6854e12f7905d84b0c855612e0d05984b1e6f4612c2cfde84b17f15a12e9f15a84b0d6d4a12ee095c84b1f095212e4215884bc3454212f3d15f04b0a2578ec6e0961802d825844ea6097688ae8258b12aa097e3b2c8258f9ca20963f06f02585f0ac0975f8ad02585eea40962e26e02586a9a80962cfac02586e6a00963e42ffc58678aff1793d2dfc5fed0a7f161982efc5cbe287deb5f8b089d67e2c7e8d1f8b508d7be2c2d4d6f8b0c576be2c7cf52f8b17db73e2c781c16b1a7c58bf8b1f163ea687c58699bef162d2ebbc586cbb6f16172e9bc5856dbaf162fb6abc5841db2f16104e8bc58b33bcf163f8eb3c584bdb4f163e1293c5da22a0713c78bad7951e2f1905878b160d41e2f1a15fb8bde415ee2e7715bb8b1e45727067717d08aedc58400ab71617e2cdc58bf8a37162d86f5c5c1a2ad7161722d5c58bc8a57162ceee5c58642a97174d8ac5c58b4ba17161b2ef9c585cbae71615b6d9c58beda67161076))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd2d58591a4b574e2ae2d5d58aa8b561a66c2d58f84a0b5618c6fcd58fd1af35614eedcd585eea73562d0aecd5b5f7ab357712accd5843ba3356a322a3a0fa6ad66bd69ab0c016a6ac5fc529ab089d726ac7d4d49ab9755626ac31dd09aba0e57c6ac34cd71ab0d6d6c6ac2c7531ab17ed746ac7c2551ab20fb646ade06d11ab0d15786ad423561ab0aa5686afbd9521ab0bdd706ac59dd41ab0b23606ac2acd01ab0c637faad06bd7eab167d6faac32153eab0a7777aadafbd5eab087767aae8e851eabbec57baac23056eabc6416baacad64c039975591d8b9d57a182a7558488b1d56652287558672bed5616cabb558648b6d57c6e216e0cdaac5fc5d6ab1f5355aac5d9d96ab1f6745aac239de6ab0ce759aac2b9da6ab0adb49aac7b6dc6ab0ddb51aac5f6d86ab083b41aac36edfaab17475eaac209dbaab1e274eaac285ddaab171756aac5e5d9aab1ea746aac795deaab167b5aaac5f1daaab09974aaac7c9dcaab1fdb52aae53958aab160d42aac33ddf2ab092d5caac26ddb2abab154caadd7b5d2ab1f0954aaf190592ab20fb44aafb955e2ab0bed58aac5875a2ab0d3348aad4235c2abef6550aac2c8d82ab0ab340aac318dfcabbec55f2ac29ddbcab08774f2ac5a14d7ddee55858eab956ac1ece558bb6a39561a26f655b269ad95612a6d65586a9a59562cc6e655dc22b9d934cabe365632ac376d0cab08bb7d2ac59ed74ab177b6d2ac2bed34ab0947752ac5f1d54ab0a27652ac249d14ab0967792ac265d64ab0857692ac255d24ab9315712ac5c5d44ab1f17612ac2a5d04ab0adb7e2ac7b6d78ab083b6e2ac336d38ab0cc7762ac2c9d58ab16a7662ac5d9d18ab1efb7a2ac2a1d68ab0ca76a2ac21ed28ab17fd622a791564a86a455975885a2b88aba029422afa155f0ab0a9f5c2ac217db0ab473f4c2ac78e5e449e855859caa157162ac85585f8a21562ea6f055d2caac156128ad05585a2a4156113ee0558bcfa815618bec0558604a01562c12ff95ce70afe563ea6df958b4fa7e57cf2aef958b06abe563d3ecf958496a3e56121ef795d38aade57112ad7958699a5e561646d914f3cac30054f2b17f163cac7d4d0f2b166d7dcafa255772b4fdf6dcac2c75372b889575cac58bd572b17ed65cac2fb5172b4bff79cac243d672b1f0969cac34cd272b0db371cac29d5472b0d8561cac20a5072b1f897ecacd64d7b2b16516ecac5f453b2b1fd176caea1055b2bed0566cac31051b2b176f7acad1e3d6b2b0a0b6acac20852b2bd9c172cac7e2c2d61a5958400b1657732a85958b8abe6563e2a9d68dccac2005b32b9ce14ccae3a55d32b0a9d54caf3ee5932b0c9b44cac2a6de32b169b58cac266da32b0a0b48cac782dc32b0d0b50cac7c2d832b1e4b40cac332dfd2b17cb5f4ac2e2dbd2b31a94f4acb7f5dd2b1691574ad2d459d2b0a21407063a562ea6f695f270ada563f86d695d14aa5a56111ee6958496a9a561b0ac6958f5fa1a57b832fa958fa9aea57d12ada958b36a6a569fbeea95858eaaa57e3b2ca9585f6a2a5697fef295f520aca561a66d29586d9a4a561706e29586b4b4783452b17f1614ac2275052b1f537e4ac59c5792bad796e4ac5835392bab15764ac7c25592b648d664ae2255192ba7157a4ac34cd692b1fa36a4ac318d292b0bdd724ac77bd492bb895624ac5a15092b51917c4ae8e8591b1b8958600b625752829895a2aa8f36bd12b1f53544ac59b5912b086313bd622561802f0958bf8ac256113ad0958fa9a42562ce2e095d6bca82562c1ac095d38aa02561a66ff1586b6afc56163adf158bf6a7c563e12ef15907dabc567a4ecf1585c1a3c5614eaf71585eeadc563f12d7158668a5c56a322e715a2aa831034e2b0d13638ac2fb50e2bbb657d8ac5b35762b09cd6d8ac2c75362b2811758ac30d520e1ab15e342b2c561b6215f0c58ac35dde62b1f77598ac5fdda62b0c0f49b264c571af2e315ee8aa8c561aeec3158fbba0c562feefd158607af4562ffa9364ee8ac2fc53a2b1753768aff0555a2b1e45668ac25151a2b0b457a8ac227d6a2b179f6a8ac317d2a2b94e5728ac2ce54a2b17fd628ac7a7d0a2b9ce17c8ac24b5722bbe150487764562fe299158fa9ba4563d66a9158b59b245618c68915858ebc4562edeb1158bf6b44562d0a9115b5f7b84569f96a1158f84b04562c5e81158b28bf856ba7a1f88df0ac5fc5bc2b1f534f0afa055dc2b17f1570ac7d4d9c2b0b23470ad9235ec2baa155b0ac34cdac2b16b34b0ac318dcc2b0b1d530ac5dbd8c2b17ed430ac5a15f42b6bef5d0ad3f2db42b1f094d0ac58bdd42b165151d06a8562fe2ca15844ea28561a26f21585f6ac85741cad21586a9a4856163ae2159408a8856167ac2158448a08561992e0e4fe0aeb055782b0a9f6e0ac217d382b0b39760ac5ff5e449ac15ca72b30562ffa8c158bf8bd0562ea6b4158fa9b505616729415f6f2b90574dcaa415852eb10563f8684158f5fbe05739c2b8158496b6056111e9815e00aba05612a6a815f7b2b20561a2688159e08bc0561a66b0159e93b40563e1290158bf6b8056163aa01586b699233802b0c01400ac5fc5ffcb089d5ff2c7d4dbfcb16c34ff2e0f95dfcb0d3357f2c7e8d9fcb0ab347f2c7acdefcb16b35bf2c318dafcb0b1d4bf2c77bdcfcb17ed53f2c5a158fcb17b543f2c7c25f7cbc8d95df2d74f5b7cb1f894df2c3345d7cb080d55f2f650597cb174745f2c2b6de7cb0cdb59f2c2c9da7cb16a749f2c5d9dc7cb519151f2c310587cb4d5505ee60f96113afde58689af7961aa6dde5859ea77979ecae764f6f2c5d4d5bcb1f5366f2c21751bcb0d037af2c2c0d6bcb0a9d6af2f3ee52bcb0c9b72f2c2a6d4bcb169b62f2c266d0bcb0a0b7cf2c782d73cb0d0b6cf2c7c2d33cb0c0b74f2c792d53cb1f6b64f2c332d13cb17cb78f2c2e2d63cbb6e568f2e879523cb0d3370f2e8395e6f1a1e58400b07963ea681e58b59bfb9618c6bee5858eb7b9613de9ee58b76bbb962d0aaee5848cb3b962dea8ee5847abdb963f52463edb72c254dadcb) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc8f58496a23d6169ef0f5d7ba8353b61eb0bf1687ac331521eb17c5707ad2d6d41eb0ae5607ac322501eb0d4905847fdd62ea6bf758492b7dd615ca9f758459bbdd6ae5e1fd2d7bac5b0d9eeb0d1547bac591deeeb1e475bbac351daeeb0b474bbac2b6dceeb1edb53bac5f6d8eeb083b43bac31edf6eb16975dbac7e5db6eb0d274dbac2d9dd6ebbb8155bad3f7c1019cb75844ea2dd61392f3758af2acdd63fcad375850aa4dd63c2ae3758494a8dd65582c3758b07a0dd618f6fd75853daf5d62cf6dd758f3da75d612f6ed758bfaab5d615b6cd758f6da35d61bb6f5758bedad5d61076d5758603a55d62e2ee5758efda95d61a0ec5758473a15d6100ef97585cbae5d774ead9758be6a65d62c5ae9758496aa5d7f80ac97585a7a25d61a9ef17586c2ac5d63c32d1758be5a45d61a16e17584c5a85d61756c1758b4da05d7f6cafe758f48af9d61b86de7585e1a79d63fc2ee758fb0ab9d71602ce758f21a39d61506f6758547ad9d612b2d67585aca59d63e32e6758f9ea99d79f22c675851ca19d617bafa7585f48ba9b74eb0bf16d3ac361534eb1e19753acd31d54eb0dcb653ac2f2d14eb17cb793ac7f2d64eb0a0b693ac782d24eb0d0b713ac2c2d44eb1e4b613ac2a2d04eb098b7e3ac2ead78eb169b6e3ac292d38ebfb65763ac7a4558eb8b01663ac322584098c758400bd1d63ffeb47586c9b51d62be694758efeb91d71f6aa4758694b11d6165284758b94be1d63eaeb875866bb61d63f6e98758fc7ba1d6149ea8758fa7b21d6199e88758b67bc1d6179eb0758be7b41d780ea90758494b81d62c1ea0758bfaa3cd380eb9fb5403ac583dff6b17855fdac34b5bf6b1df538df67ed62ce2efb5859cabed63beacfb5fb9aa04d31f6b17537bdac7ffd6f6bf5b56bdac5f0d2f6b1fc373dac208d4f6b0bd363dac22dd0f6b0ab77ddac7fdd776b0c0f6ddac7f3d376b1fdf75dac35fd576b0cff65dae4ed5176b088f79dac24a5676b173969dac5fd52e6993b58bc2b8ed61a5aa3b5bfeeb0ed610b683b5852dbf6d63cb6bdb58505b76d61a169db58f85bb6d61816adb584c5b36d62c968db58bfabc213eb6b17535adac7ffdab6bbeb54adac5f4dcb6b0b3752dac7cdd8b6b1df742dac5fddf36b09cf5cdac377db36b1e7f4cdac7bfdd36b0a9d54dac3675936b0ad344dac7b4de36b1f7f58daf06d5a36b1f0f48dac5e15c36b0d2d50dac5ce5c481c1b58494a06d62e72feb58bfabacd37d6b86b56f5af9ad53d6bb6b5775af3ad55d6b1e37515a73ad63ffe8eb5f95abdad61a6ea2b4db5ac7ffdad6b0d9f4b5afcad4173de6b58fffa9ad63deec6b5f95a857db0d6b16717d5ac5e15756b0d2d6d5ac5ce5356b17f5755ac20a5556bbe35655add55d156b20a764827cad7856ab2b58494b4ad62eae92b584dbb8ad6121ea2b58b9ca2213856b0b394e5a60ad62fe2fcb58fa9af2d63cdadcb584b68e8a3396b8cb5765ac5d5d596b09b7665ac243d11098cb5f25abd2d7896ab4b584c8b52d61aae94b586bba2213c96b1e61525ac2d5d5109c4b5cf9aa12d7fc6af8b5cc5aae2d62eeed8b5864faa143316b80b5745ac79dd516b0c4f645ac5fd5116bd0b5785ae7385616bad792aee742d62f9a90b58556b82d63e5aa0b58f4fb02d7de0a099ec05aea145fe6b17b75f9ac5fd5be6b9b356e7067cd6196eef358407abcd614becf358efababe31e6b0d2d2b5f7dcd62f9ab735b6eeb5cd63c5af578cb9ae8cd5ce6b0b93539ac216d8e6baa79052d61cd61002fb3585f8aecd61b22db3585c8aab03366b17cd62427acd610baab35862eb2cd71ff28b358efebccd75f42b3358486b4cd62f9a93358696b8cd7eaf21f0ed19ac5f35866b0d2d419ad3775fa6bad7904476f4d62cf6dd3584a3a74d6132eed35da02be5035a6b1691669ac7a451a6b1fe17a9ac7d856a6b0c016a9ac2f0d2a6b0dc3729ac2a0d4a6b1e43629ac2d650a6b0a397c9ac3305aac9b935adb093f9bb26b0bf57270664d67152e935e048aa4d61936c93584cda24d61416f1358f85ac4d61816d1358f25a44d61716c9e0f09ac24a5426b41ff328b704d617eaa028c09ac2e14700dfe358bfaa80a37c6ba0296f1ac77f43d6d9e358600bb8d62fe2ae358f68b38d615a22608c71ac2005ec6b0bf15b1ac364dac6ba6554b1ac7a05cc6b0991531ac36458c6b0b91431ac5e45f46b1e095d1ac2425b46b09774d1ac77ddd46b1ff7551ac7805946b1701451ac2025e46b0a09591ac2ce5a46b17fd491ae7385c46be435511ac599d846b1e67411ac259df86b0adb5e1ac7b6db86b0ddb4e1ac336dd86b1f07561ac7a1d986b0b27461ac5a9de86b17675a1ac7d1da86b16174a1ac5eed1fa9e435cdaaa90d7406ac4358b4ba10d63d2ef83584cbae0d615b6d8358f6da60d61bb6e83586ddaa0d62e8ec835850ba20d62e2ef03584c3ac0d63d4ed03584eda40d6110ee0358b93adf53406b93d5601ac376d006b09db7feac5eed7fab08876feac361d3fab08c777eac5c9d5fab09a767eac785d1fab08975bea7df575af209b6dbeaf3755afab09b74beaeb5e5cfabe84553eac58358fab167743eaf7905f7abab155deac3215b7abd3d54deaec2c5d7ab73f755eac299597ab311945eac9fcde7ab0b5b59eac5ba47d4dd3d5e320bb71327ab08bb71eac59ed47ab177b61eac2bed07ab09477eeac5f1d7bab0a276eeac249d3bab085776eac255d5babd5d566eac36151babc0b17aead1e3d6bab5d5f042575756136e95d5d6bcb97562d86a5d5eb6ab17562fca85d58406be7563ea6b9d5cbaab675618ee99d58f9cba75610eea9d5e0eab275615b689d58b8bbc75741cab1d58699b47561ada91d5a846b8757decaa1d58591bdb5383ab1f5340eac336dfdab0cc75f6ac2c9dbdab16a74f6ae2255ddab160d576ac2c8d9daba715476ac34cdedab0c635b6ae795414edd6d58bf8a5b56113ae6d58fa9a9b56c91ac6d5fa6aa1b562e2efad5854baeb5615b6dad5841da6b5619b6ead58663aab56164ecad58b53a2b5610f6f2d5c44aacb562c1a) (ReplayFast.packedGroup 6 0x162d4da6c5efdd69b16f746866ad3617e2cb4d8ba9a2d361a8af34d85a2acd3613aed34d8f3ba4d36189ee34d864fa8d362f3ec34d8604a0d362c12fd4d8b69af53613a6dd4d8f1abb5333a9b8ca504007b5362feaad4df326b3537f29a8d4ddaa6bd5362ce2f50cdaa6c243daa9b08294aa6c3615ca9beb8d52a6c58b58a9b9b8d42a6d47fd9581f94d8400ae5363d3ed94dc726a6536121ee94d8414aa536125ac94dce70a2537d71af14d84feac5364a86d14d8f42a45363c36e14d858da85361416c14d8f85a05362d16fe4d8575af9363fd6de4d86cda79362e16ee4dfdb2ab9363d22ce4d85d18e28b1c9bd64d7b26d75356c9b17fd4e70759363f1a964dc71aa0113cc9b17fd5326e73858c9ba24d4326c7a7df49b5d4d5d26c24b5b49b1fcd4d26e38d5d49b090f5526de06d949b467d4526ed605e49b74e95926c7ec5a49b176f4926d7f55c49be9450bf7689363ea6c24d8486a0937b71afc4d8b38af1361052dc4d8b16a71361b0aec4d84cfab137371acc4de560a3136688ef44d86edad1361576d44d8443a51361b0ee44d8b93a9136134ec44d844ba1136f95ef84dc3d2ae1362fded84de552a61362cdae84d8f8eaa1362ccec84d8f33a213615b6f04d8f6dac1362d2ed04d8b2ba4136184ee04d8fcba81375f1ac04d8431a013614a6ff8d8699afe37b362df8dd072a7e362c62ef8df92087abb5f1b0c0167c6c7d4d1f1b3d517bc6fbac56f1b4a1f6bc6cf0452f1b095573c6c344d4f1b0b7563c6c34cd0f1b16c17dc6eb435771b0825284676e3732f2090ecdc6e38d4133deb8dce70aae364a86cb8d8f0da2e361636f38d8505ace363e16d38d8b45a4e361096e38d8b85be703471b089d61c6d66bd071b17137ec6c5a5d7b1b0bdd6ec6c2b6d3b1b16bd76c6c599d5b1b0ab566c6c23342e398d8deac6bd636113eb58dee868797bab1bb98d4ac6c30fdcb1b082f52c6c7add8b1b0a0f42c6c57fdf31b0bff6b466e6361002d98d8af9a6637531ae98d84c0b7433531b898d64c6c2975ba19898dff46bc63610bab18d859bb46363bee918d854eb86361b3aa18d8b9cb0636170a818d85fea64d3fd1b8e8d5f46eba35bd1bdd0d4f46c2ce5dd1b17f55b466ba361002ce8d8540b74331d1b08017b46c7a05ba19b68d8f4ea2003ad1b17f5468665a37fa1ae68d8bf8a9a361b26c68dcc46a1a37711afa8dfc46aea37591ada8d8bfaa6a37051aea8d8fc6aaa368cfaca8dc71aa2a376b02f28da2b3aca361b62d28d8b72a4a363e12e28db36ca8a3618f6c28d856691d43051b0b397e46e35e5791bf50d6e46c5ff5391b9ce17646d9e3535f1ac8d8400b32362e2a8c8d8f8abd2362faeb48d85bbb52361a02948d8f80b92363d3aa48d8bceb12362fea848d8b9c9b3fbf11b17fd3c0d6e2361002d88d84c0b1433311b17f17446d51fd511b5ecf6446e6c35111bb08d7846c5c24d615b08d8bf8b4237561a908dadcbb82376e1aa08d8ef8b02362be2808dcb86bfc363d62bf0d8f84b7c362cf69f0d84bdbbc361bb6af0d841db3c3611ce8f0dd0e0bdc36172e4eaedb86c36edae1bb93543dc65c361802e70d84e8a9c361882c70d866da1c36bf7efb0d856daec361b76db0dbf2d857c3361b75ed7586d3f9dbaf1ab0de428b2c361bb68b0d84edbcc362f76b30d8473b4c37f7c2930d8ef8b8c362be2a30da7f3b0c37210a5190c186f74358a19fd0d8bfe96b7b7a1b248d188c774363c6a8c74ce86c212dda1b5d5f40586b4362fe2cd0d8b44830c31a1b17394d7c7d436155aad78da86c59c5aa1b7ca14a86cd28d0e69e50d86eda16c34a1b1f8d471a714361002850d8fffbe4361a52b90d8594b64362e52990d8454ba4363eaea90d866bb2436176e890d8fdbbc436109eb10d8527b44363e9e910d8667b84362d9ea10d8f67b0436179e810d8be7bf836105ebe0d8405b78362ffa9e0d859cbb837ac1aae0d8bb2b383662328e0d84adbd8361416b60d86e5926fbac1bcb754b06eafd5cc1bcbf55306c5f958c1b9ff54306c583df41b0dad5d06fc035b41b0b654d06c3215d41b16855506c2e3d941b098f4506c77d5e41bad795906c353da41b1f534906c5b0dc41b16195106c5f2d841b082b4106c342df81b1f0b5e06c262db81b169b4e06c35add81b16915606c370d981b0bc34606c790de81b0a835a06e9bd5a81b1fcd4a06c2d3dc81bf6f55206c376d881b09274206c265df01b08575c06c255db01b85b14c06fafd5d01b54df5406c34cd901b080d4406c35b45705f00da4dfac0361b96d00d8be5a40362feae00d8505a80361a16c00d8f25a00361316fff585d5affd62d36dff598d4a1fd33feb0d8577fad26fd5feb0dcb67fac5f2d1feb0a0b7bfac342d6feb1e4b6bfac262d2feb0bab73fac5a6d4feb20f163fac5fd50feb1e917dfac5a4577eb8b016dfac2a3d37eb1f3975faca3c42d1dabf58f8296afb97eb17f545fac5865e7eb0dcb59fac2f2da7eb17cb49fac7f2dc7eb082b51fac282d87eb1e0b41fac342dfbeb0b0b5efac7c2dbbeb1e4b4efac256ddbeb0a8b56fac262d9beb0bab46fac5a6debeb0a4b5afac35adabeb31a94afac7a45cbeb169152fac370d8beb0bc342fac7d85f3eb1fe15cfac2a0db3ebe4f54cfac583dd3eb0dad54faeb5e593eb0d4f44faf1bd5e3eb0c8558fac2e3da3eba6f548fac7f35c3eb0b4f50fac7ec583ebf6f540fac376dfdeb167b5f7ac2bedbdeb09474f7ac259dddeb0997577ae1d059deb0aa5477aceb042d1df6f58443adbd61b0ed6f58b93a5bd6134ee6f5844bba1134deb1775059a71bd62fe286f5c580bebd7feeabaf58547b6bd761ea9af5de9ababd61a2aaaf586edb2bd62c8e8af58f23bcbd613b6b2f5855db4bd62f7692f585fdb8bd63c2ea2f5858bb0bd6112e82f5856dbf3d63db6bcf5863db73d62ff69cf58483bb3d62d2eacf58503b33d6174e8cf584acbd3d63e32b4f5d69ab53d6f03694f5b3f387c23c9eb0bf1527ac361589eb8b01427ac2a3df1ebff755c7aec3d5b1ebe8f54c7af31d4698de8f58be6aa3d62c5a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9296cb6c78d532dbdd0d74b6c57fd52db080b64b6c36b512db164578b6c77d562db17fd68b6e738522db09c370b6ea11542db0c9b60b6c2a6d02db169b7f36c266d7cdba50d6f36c282d3cdb1e0b7736c342d5cdb1f0b6736eab350b618e6d8bfabd9b61052b104db36e59b5acdbee8d5336659b61002e66d8f40a99b62ffac66dc9d6a19b734dafa6d84c8ae9b61aaeda6d8fdbb5a3334dbe3ad7536e29b554db17376536c2fddad198a6d8fffbc9b724dab26d869bb49b62beed934c936f09b5c4db1e375136c7bddad19c26d8400a09b617e2fc6df9d6af1b61b22dc6d85c8a71b62f22ec6d8f04ab1b612eecc6d8bbba31b6101ef46d8f00ad1b62e02d46d8404a51b61412e46de236a91b71d1a0a0ee236c364d08db080b7c36f61b570db17cd51d6761b63c6a986d8bfaba1b7e0daa86dc3e6b21b6136e886d8494b26b3e0db87cd5836c26dda0db16454836c24a5c0dbf50d5036e7f3580db9ce14036d9e35ff5b09e55fd6c5f95bf5bc8454fd6e16c5df5b467d57d6ecac59f5bcaf947d6c376def5bb5815bd6c7ce5af5b08874bd6c361dcf5b172753d6c269d8f5be84543d6c36c5f75b17b15dd6c21ddb75b16774dd6cefcdd75b0c8555d6c29dd975bb0b145d6c36a5db99f3ade09ab5a33675ba0e569d6e0ad52c0993ad866bb76b3c75b1e35418668eb61002c3ad85f8a0eb61b22fdad85c8af6b76a1aca40eed6c79853b5b0b5776d6c2f5d5b5b1f3766d6c2add1b5b0b396c9a7d6b63ea6b5ad84b3b56b6132e95add0608ad43cb5be681044e696b6122add80e2d6fa5142edd85ad8487be6b62c8ab9ad8494b66b7ea9a99add286ba6b6ba9aa9ad8bfeb1d83935b0b5744d6eacb539c1f1ad8f9ba3433635b175368d6c2975235b1fc370d6c208d435b0a2360d6c374d035b08b77f56c2add7d5b1ff76f56c303d3d5b169d7756c334d5d5bccad6756e12b51d5b0a657b56c33956d5bcaad6b56f1ab52d5b088f7356c59154d5b17fd6a5671ab62ffa86adea56beab6108abaad8522b6ab6163e9aad8ef7baab78b4aaaadd696a8603955b1f534556c7f95e55b0a155956c24a5a55b091d4956cab05c55b088f5156c31ed855b0a7b4156c59edf95b097b5e56c2b6db95b1edb4e56c376dd95b083b5656c5ff57e59ccad8f82a32b62ffaf4adea56ad2b61252c740ea56e9435295b9ce17256c21fd495b9b2d6256c58b4111d84ad8bfebe2b63ea6b8adf396b62b6139298ad8ff2ba2b6142aa8ad8494b22b6123a88ad9560bc2b6111eb0ad863db42b614f690ad8b3db82b612f6a0ad856db02b63db680ad86edbfcb61076bf2d8b8bb7cb62f2e9f2d8f2bbbcb67aa2af2d85cbb3cb7e40a8f2da846bdcb62c5ab72dc308b5cb61a66972dd072821fbce5b9ce15396e6cb58e5b088f4396c20a5f65b162d5d96c21fdb65bd311471a66cb62c8a862cf596c24b53a99ab2d84dbb2cb7efaa8b2d8b22bccb74a1a678cd996c24c4f199d32deec09925b265b0a15684278cb617e2a32d8fdcb0cb63ca2832d86a8bf4b61612bd2d95f0b74b612969d2d8f05bb4b62d56c010d696e5a957041cd2d8ba9a34b71b1af52d86c9ad4b7745ad52d852ea54b62cbae52d8fe1a94b61046c52d8511a14b6116ef92d8ffbae4b63c6ad92d8bfaa64b7425ae92d8447aa4b7ea9ac92d8bfea24b739c2f12da9a6ac4b74a1ad12deb26a44b68cfae12de77cad603425b08296096c5ff5025b9ce17f16c36157c5b162d6f16c24b53c5b86117716c21fd5c5b1ebf6716e94351c5bcac17b16c376d6c5b08976b16fff852c5b7caf7316c2c7d4c5b38736316f0e94115d862dfaa6be8b74a1a534cdd16c2005b45bd22d4d16f7f35d45b17155516c7c55945b17d74516c2ddde45b089f5916c7b7da919d22d8400a48b61a52e22d8594a88b62e52c22d8454a08b63eaefc2d85dbaf0b63f1edc2d8527a70b7711aec2d8b9cab0b63c9ecc2d8ffaa30b7a042f42df09aad0b7279ad42de560a50b67fa6e42dab0ba90b62c1ec42d85a7a10b61bb6f82da7f3ae0b61b0ad82d8b63a60b74382e82db088aa0b7579ac82d860ca20b74d82f02d86a7ac0b61b96d02d8fe5a40b6171ee02d8505a80b61616c02d9b43a00b63e62ffcd8525aff3612a2478eefe6c2ce53f9bab4d77e6fdf355f9b1fd767e6c5ddd1f9b0ddf6b467df375b9ab7cd846bb5f362f6e97cd84e7b5a33cf9b16c353e6c7b9d8f9b17172e6c61f361b0afbcda3c7aef361096dbcd8505a6f363c36ebcd91d1a7433579b089d65e6c298d179b166d79e6c2955679b0bdd69e6c5df5a1d193cd8ffab8f36ac2ea3cda28bb0f37958283cda7f3bf7361bb6bdcd844bb773743829dcdd1c698443db9bbd0d048c6b7363c6acdcd8efaa3737259af5cdcf66ad7371af2d5cd8400a573617e2e5cdc686a97361b22c5cd85c8a173619eef9cdf4e6ae736136ed9cdd4e6a6736cf1ab64cf4e6c24b56a19a9cd8bf8b27374a1a89cdeb26bc737baf2b1cda33eb47376b0291cd857eb87363f62a1cd86d8b0736f03681cd8f84bfb368acebecd8b72b7b372d1a248acf66c2cdddd9b1df75766c2a759d9bfccd4766c5ff5ed9b9ce15b66f3ee5ad9b414d4b66c326dcd9b0a9b5366c5a6d8d9b099b4366e9435f59b0a0b5d66c782db59b0d0b4d66c7c2dd59bcac15566c792d959b0ccb4566c5f2de59b0b8b5966c376da59bf6f54b7264b37ea9ae2cde7a6a8b37899ac2cd859ba0b363beefccd8f87af3362ffadccdce70a73362c5aeccd8bdfab3374a1acccd9a23a33379582f4cd86edad336110ed4cd86c3a53362e4ee4cd84d3a9336112ef3a4e266e35e5099bb8cd7c66c26dd1a19b8cd8400b633617e298cdefa6ba3361b22a8cd85c8b23362f2288cd8f00bc3362e02b0cd8404b4336141290cd8bfeb83361b0aa0cdce70b0337616280cd8672bfd366232bf4da68b825c3be9b17fd4fa6e7385de9b0d8557a6f8e954f21cf4dcba6a3d374e9af74d859badd374052d74df22a8b6432e9b1f8d73a6e38d50a99a74d8bfeb1d3739c2874deda6bed363e1ebb4d84dba6be3b69b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xddb408eed605fc3b17bb5f0efdbd5bc3b0db14f0ec5ec5dc3b1df1570ec5fbd9c3b9e3562d6638762ce2f61d8496ad8762c5ad61d8f4fa5876133ee61dcdc6a9877a65ac61dfaf6a1876688efa1d86edae87613f6da1d8443a68762d0eea1d86c3aa8762e4eca1d8553a2876134ef21d844bac8770f4ad21d8bf7a48763d72e21dcea6a8877954ac21d8bb7a08762cdafc1d8f31af0775022dc1df520a7077cb5a1778f60ef1075583bf81d660ec3055183b17f57a0ee3e45683b090f6a0ec36b5283b9ce1720eeb8c5483b85ad6fc2710761252841dc7c88243bf03b9ce15c0ec5f35b03bab4d4c0ec2915d03b1645540ec2115903b176f440ec243de03beb2d0bf76c07717dad01de00ea40762c06e01d84efa807613fed68ce00efffb5003b08cf7ef67ffb73fdabfed8b27b7fb63f9e97cccff6e3fb5dfdb1f7757f6c5fdd9fdb0c0f41f663fb63ffef7edf3f6adfb63efed7ed867fa5fb62dbed68cf3f6eefb54fdbcbed63f6f0fb50fdb17c37df6c7bfdad19bbed841bb6fb6156e9bed8b5bbafb62e72abed8bfaa37b397db17df61f662fb63ffef3ed8f30acfb61aaed3ed846ba4fb61a6ee3ed8b9ba8fb6196ec3ed859cad7b307db0b3953367f7b612febded859cb77b63ffe9ded849bbb7b613eeaded8b3fb37b616feb5ecc6f6fc6b57ad9f5eda63fbd6b36bdbf9ed6af6c78dd2bdb1ef772f6c7d3d4bdb0adf62f6c79fd0bdb0d7f6b467e7b61002b9edccf6b67b61302e3acccf6c5d4dd3dbbd6d54f6c297593db1fc344f6c208de3db0a2358f6c22dda3db1ff748f6c597dc3db1fdf50f6c78d583dbdd0d40f6c2ffdfddb080b5f76fabb5bddb088f4f76c24a5dddb0dad5776c59159ddb1df54776fd535eddba6ad5b76c5ff5addb9ce14b76d4d35cddb85b15376c376d8ddbf6f54376c2c7df5db0c855d76e0115b5db83414d76f9015e809eaed8bfeaabb61b0acaedd876a2bb62feaf2edce70acbb62f9ad2ed8496a4bb62c5ae2ed8f5fa8bb610fec2edf276a0bb61392fced9560af3b61452dcedc996a73b78edaecedd2d6ab3b70c22cced853da33b61bb6f4ed8f6dad3b6154ed4ed844ba53b63caeb3acf276e38d549dbcd2d6276f4cb509db09e57c76c376d71db08976c76de5bd31db0b1f7476e0d0551db1e6f6476c7ce511db08297876ce1cc115db0ed8422b43b6148a90ed858fb83b63bdea0ede2d2b03b6123280edd0c0bfdb61816bf6d8b05b7db612169f6d8505bbdb63c16af6d8685b3db610968f6d8b95bddb62d56b76d86a5b5db7665a976d9078b9db77022a76d86dcb8cb38edb1f5343b6c5795f6db0a155db6cab05b6db1e1d4db6e4cb5d6db0c7b55b6c29ed96db097b45b6ec6b5e6db0adb59b6c7b6da6db083b49b6c298dc6db086351b6c294d86dbe7cd41b6c795dfadb0b974a586f5b61002dd6dd6b6a75b61502ed6d859ba99b35adb175366b6ed9b51adb085d7ab6c240d6adb0d036ab6c77dd2adb085f72b6c377d4adb0a9d62b6c36750adb8e6d7cb6c7c3d72db) (ReplayFast.packedGroup 3 0xc857f8ec5a157e3b090f6f8ec5fbd3e3b176f778ec24a55e3b0dad678ee73851e3b17f57b8ee16b56e3bdf856b8efd5352e3b3501738ef9434ba99a71df60eb1c7619ca871de28ebec762bcabb1d8ff2b6c76142a9b1d8f0abac761252ab1d9560b2c7648528b1d8487bcc7618f6b31d853db4c762cf6931d8bfab8c7724c2a31d856db0c763db6831d86edbf4762f9abd1d8496b74762c5a9d1d8b7dbb476114ead1d8b8bb3476130e8d1d8f53bd47613b6b51d8443b54762e4e951d8f4fb9476133ea51dd90ea2d938a3bf81d428ec5f95f23b0c155c8ec5fd5b23b92614c8ec5f35d23b8e1d548ec243d923b85ad448efd535e23bc845588ec7a7da23b5d4d488ec7f35c23b85b1508ed19f5823b))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x17537e4ec7ffd793bb01d6e4ec7915393b0945764ec3515593b0b45664ec275d193b0bd77a4ec35dd693b0c4f6a4ec227d293b0c9f724ec367d493b0b9f624ec5e7d093b1f9f7c4ec317d713b0a5f6c4ec3025313b1609744ec5b4d513b09d3644ec78d5113bdd0d784ec797d613b080b684ec2ce5213b17fd704ee9c75413b1f05604ec3615013b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1f8f5d4ec333db53b1ecf4d4ec5f3d87d9ea9d85f8aaa763ffeca9de14ea2a761322f29d8484aca7616aed29d8bdba4a762beee29d85fba8a76101ec3ece14ec2fc5053b) (ReplayFast.packedGroup 0 0x4b4ec7ffdcd3bea9d534ec34a58d3b0cd7434ec7eddf53b)))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 4 ||| neg 8 ||| neg 20 ||| neg 32 ||| neg 36 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| pos 72 ||| pos 84 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 4 ||| neg 8 ||| neg 20 ||| neg 32 ||| neg 36 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| pos 72 ||| pos 84 ||| neg 96 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [23, 17, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [23, 18, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [45, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 54, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 33 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 3 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 4 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 23 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 4 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 39 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 61 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 4 ||| neg 8 ||| neg 20 ||| neg 32 ||| neg 36 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| pos 72 ||| pos 84 ||| neg 96 ||| pos 103)) (b4 : f 4 = false) (b8 : f 8 = true) (b20 : f 20 = true) (b32 : f 32 = true) (b36 : f 36 = true) (b38 : f 38 = false) (b39 : f 39 = true) (b45 : f 45 = false) (b49 : f 49 = true) (b56 : f 56 = true) (b72 : f 72 = false) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [8, 17, 41, 65, 73, 76, 79, 90, 99, 113, 144, 168, 193, 206] := by
    by_contra hno
    have : (pos 4 ||| neg 8 ||| neg 20 ||| neg 32 ||| neg 36 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| pos 72 ||| pos 84 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 8 : Nat) ||| 2 ^ 17 ||| 2 ^ 41 ||| 2 ^ 65 ||| 2 ^ 73 ||| 2 ^ 76 ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 99 ||| 2 ^ 113 ||| 2 ^ 144 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 206).testBit k = false
      have h8 : (2 ^ 8 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h73 : (2 ^ 73 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h76 : (2 ^ 76 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h8, h17, h41, h65, h73, h76, h79, h90, h99, h113, h144, h168, h193, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 8/2=4 by decide, show 8%2=0 by decide] at ek; simp [b4] at ek
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

end Packed33Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L1Proof : Packed33Bank.R3.H2 := by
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
  have b4 : CertH5.Sinz.extAssign p w 4 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (4 : Nat) = CertH5.slot 3 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, true, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b4 b8 b20 b32 b36 b38 b39 b45 b49 b56 b72 b84 b96 b103


namespace Packed33Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (leaf 192)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 96 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 96) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  (sz.lift (by decide) (m.pinC 31 1 (by decide)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 96)) (b96 : f 96 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [192] := by
    by_contra hno
    have : (pos 96).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 192).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 192/2=96 by decide, show 192%2=0 by decide] at ek; simp [b96] at ek

end Packed33Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L2Proof : Packed33Bank.R2.H2 := by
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
  have result := Packed33Bank.L2Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L2Data.link m sz extraU0 extraU1)
  have b96 : CertH5.Sinz.extAssign p w 96 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (31, false, false) (by decide)).mp ⟨i, (coord (q i) 31 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b96


namespace Packed33Bank.L3Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (leaf 98)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 49 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 49) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  (sz.lift (by decide) (m.pinC 48 0 (by decide)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 49)) (b49 : f 49 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [98] := by
    by_contra hno
    have : (pos 49).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 98).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 98/2=49 by decide, show 98%2=0 by decide] at ek; simp [b49] at ek

end Packed33Bank.L3Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L3Proof : Packed33Bank.R1.H2 := by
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
  have result := Packed33Bank.L3Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L3Data.link m sz extraU0 extraU1)
  have b49 : CertH5.Sinz.extAssign p w 49 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (48, true, false) (by decide)).mp ⟨i, (coord (q i) 48 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L3Data.block (CertH5.Sinz.extAssign p w) result b49


namespace Packed33Bank.L4Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (leaf 64)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 32 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 32) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  (sz.lift (by decide) (m.pinC 31 0 (by decide)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 32)) (b32 : f 32 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [64] := by
    by_contra hno
    have : (pos 32).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 64).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 64/2=32 by decide, show 64%2=0 by decide] at ek; simp [b32] at ek

end Packed33Bank.L4Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L4Proof : Packed33Bank.R0.H2 := by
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
  have result := Packed33Bank.L4Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L4Data.link m sz extraU0 extraU1)
  have b32 : CertH5.Sinz.extAssign p w 32 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (31, true, false) (by decide)).mp ⟨i, (coord (q i) 31 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L4Data.block (CertH5.Sinz.extAssign p w) result b32


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 :=
  (Packed33Bank.R0.main (Packed33Bank.R1.main (Packed33Bank.R2.main (Packed33Bank.R3.main Packed33Bank.L0Proof Packed33Bank.L1Proof) Packed33Bank.L2Proof) Packed33Bank.L3Proof) Packed33Bank.L4Proof)

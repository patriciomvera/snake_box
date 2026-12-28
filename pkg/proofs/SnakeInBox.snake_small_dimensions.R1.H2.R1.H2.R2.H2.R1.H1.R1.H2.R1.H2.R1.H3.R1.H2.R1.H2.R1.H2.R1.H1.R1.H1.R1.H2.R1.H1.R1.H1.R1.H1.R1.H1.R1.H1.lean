import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (∀ z ∈ ([(35,true,true),(11,true,true),(31,true,true),(47,true,true),(27,false,true),(41,false,true),(41,true,false),(38,true,true),(7,false,true),(7,true,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(35,true,false),(11,true,true),(31,true,true),(47,true,true),(27,false,true),(41,false,true),(41,true,false),(38,true,true),(7,false,true),(7,true,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ (s i == s 0) = true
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (leaf 738238467) (.fork (leaf 2348851203) (leaf 4496334851)))) (.fork (.fork (leaf 738254851) (.fork (leaf 2348867587) (leaf 4496351235))) (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611))) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 10939850883) (leaf 13087334531)))) (.fork (.fork (leaf 10939883651) (.fork (leaf 10939949187) (leaf 955748349207967563039883952259))) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467)))))) (.fork (.fork (.fork (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))) (.fork (leaf 108311090339971) (.fork (leaf 90719172731011) (leaf 12645390409731)))) (.fork (.fork (leaf 21441483431939) (.fork (leaf 21442020302851) (leaf 39034206347267))) (.fork (leaf 39035280089091) (.fork (leaf 78624276406403) (leaf 83022322917507))))) (.fork (.fork (.fork (leaf 109411004637315) (.fork (leaf 1122313) (leaf 22541666164743))) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 22541666164741)))) (.fork (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 40134926082057))) (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207))))))) (.fork (.fork (.fork (.fork (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 110510650499205))) (.fork (leaf 110512261177481) (.fork (leaf 118482109776551452418818180) (leaf 1138699)))) (.fork (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))))) (.fork (.fork (.fork (leaf 1155085) (.fork (leaf 24740957888517) (leaf 42333143932933))) (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)))) (.fork (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253))) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 1171471)))))) (.fork (.fork (.fork (.fork (leaf 43432789794823) (.fork (leaf 43433863667727) (leaf 81604190059559036492267526))) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 96217938927759)))) (.fork (.fork (leaf 120295719893927177397289094) (.fork (leaf 79724190736521) (leaf 114908697043081))) (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))))) (.fork (.fork (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771))) (.fork (leaf 14844950634499) (.fork (leaf 1220629) (leaf 15944596496389)))) (.fork (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 83418980840616371454885892))) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 84023517546408279781031942))) (.fork (leaf 13745439023113) (.fork (leaf 48929945346069) (leaf 84628054144109948558278664)))) (.fork (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))))) (.fork (.fork (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 6107144219))) (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 1812094987)))) (.fork (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171))) (.fork (leaf 6107127819) (.fork (leaf 6107389979) (leaf 698225385127853240133640929290)))))) (.fork (.fork (.fork (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410))) (.fork (leaf 15944730714125) (.fork (leaf 51129237069845) (leaf 33537051025421)))) (.fork (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 124527476834463938610626700))) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935))))) (.fork (.fork (.fork (leaf 52228882915351) (.fork (leaf 52228882915343) (leaf 52231030431771))) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293657))) (.fork (leaf 106113677910161) (.fork (leaf 106113677893777) (leaf 1335331))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291)))) (.fork (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853))) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))))) (.fork (.fork (.fork (leaf 55528894308389) (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860))) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413499013) (leaf 126945623585573977877397636)))) (.fork (.fork (leaf 30239724216359) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120685952352403462) (leaf 1384489)))))) (.fork (.fork (.fork (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120))) (.fork (leaf 89464347826474012186542088) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 128154696961127348041973896) (.fork (leaf 90068884532267569981440010) (leaf 128759233702949702855835786))) (.fork (leaf 1417261) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))))) (.fork (.fork (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188))) (.fork (leaf 90673421238059478307602444) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)))) (.fork (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 61026184060943))) (.fork (.fork (leaf 61027123585039) (leaf 91277957943850287122169894)) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 91277957943849737030778894) (.fork (leaf 131403384971407) (leaf 35737416622125))) (.fork (leaf 35737416622121) (.fork (leaf 35737416605737) (leaf 91882494582086001678942224)))) (.fork (.fork (leaf 106114751766673) (.fork (leaf 106114751733905) (leaf 132504104607913))) (.fork (leaf 132504104607889) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))))) (.fork (.fork (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 64324987412517))) (.fork (leaf 64325524299797) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (leaf 93091568025198314593222676) (.fork (leaf 65424633258023) (leaf 65424633159703)))))) (.fork (.fork (.fork (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 132386453901670706190794902)))) (.fork (.fork (leaf 1515577) (.fork (leaf 35737953558569) (leaf 35737953558553))) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 35737953443865))))) (.fork (.fork (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541))) (.fork (leaf 106115288719529) (.fork (leaf 136902151184567) (leaf 106115288703145)))) (.fork (.fork (leaf 136902151184565) (.fork (leaf 136902151184553) (leaf 136902151184537))) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 35738221977645))) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093)))) (.fork (.fork (leaf 68723839311917) (.fork (leaf 106115557138605) (leaf 106115557073053))) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 35738356211759))))) (.fork (.fork (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 69823350956063))) (.fork (leaf 140200686117047) (.fork (leaf 140200686117039) (leaf 192)))) (.fork (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 8657575999))) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 8657575997)))))) (.fork (.fork (.fork (.fork (leaf 4362543153) (.fork (leaf 8657575993) (leaf 4362477601))) (.fork (leaf 8657575985) (.fork (leaf 792320313167227029817276104736) (leaf 12953559225)))) (.fork (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449))) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 1597507))))) (.fork (.fork (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893))) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55530236715013)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 97926681115943859833552900) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 47834058006599)))) (.fork (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56629748359175))) (.fork (leaf 127008023060679) (.fork (leaf 127007083520135) (leaf 1646665))))) (.fork (.fork (.fork (leaf 57729259987013) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896))) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 137826103662177163849269384)))) (.fork (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722))) (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 51132458688581)))))) (.fork (.fork (.fork (.fork (leaf 59928551710789) (.fork (leaf 59929625469003) (leaf 51132458688525))) (.fork (leaf 59929625468997) (.fork (leaf 51132458639373) (leaf 59929625468941)))) (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 139035177109791426989342916))))) (.fork (.fork (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708))) (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 52232104501263)))) (.fork (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438))) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 1712209))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53331750412365) (.fork (leaf 53331750412361) (leaf 53331750395977))) (.fork (leaf 132505178579089) (.fork (leaf 132505178546321) (leaf 102158438020455122562727954)))) (.fork (.fork (leaf 121510330785989) (.fork (leaf 65427317907527) (leaf 52232641372183))) (.fork (leaf 65427317907479) (.fork (leaf 103367511432038939215151174) (leaf 142057860602720521998090390))))) (.fork (.fork (.fork (leaf 53332287348761) (.fork (leaf 66526963769417) (leaf 53332287234073))) (.fork (leaf 66526963769369) (.fork (leaf 119311441764553) (leaf 1794139)))) (.fork (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072629275))) (.fork (leaf 138003542139035) (.fork (leaf 138003407790235) (leaf 1810525)))))) (.fork (.fork (.fork (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693))) (.fork (leaf 105181121517887267174711324) (.fork (leaf 139103053717661) (leaf 1826911)))) (.fork (.fork (leaf 53332690001999) (.fork (leaf 69825498701911) (leaf 53332690001951))) (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855))))) (.fork (.fork (.fork (leaf 106389051217826615441096736) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471083827036192))) (.fork (leaf 106390194929469984315408416) (.fork (leaf 98) (leaf 226)))) (.fork (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851))) (.fork (.fork (leaf 6778806339) (leaf 6778806307)) (.fork (leaf 7181492323) (leaf 7718363235)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 6913024067) (.fork (leaf 7718396003) (leaf 7181459523))) (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403)))) (.fork (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15772459235))) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313699))))) (.fork (.fork (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549)))) (.fork (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 64328209031237))) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 128108474425509)))))) (.fork (.fork (.fork (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482279))) (.fork (leaf 65428391780451) (.fork (leaf 65427854876743) (leaf 65427854876711)))) (.fork (.fork (leaf 56631493189671) (.fork (leaf 131407277777123) (leaf 1908841))) (.fork (leaf 66527500755017) (.fork (leaf 66527500754985) (leaf 57731273269289))))) (.fork (.fork (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 57731139051561))) (.fork (leaf 66527500509225) (.fork (leaf 108807751488355205487820840) (leaf 136905372803303)))) (.fork (.fork (leaf 132506789404873) (.fork (leaf 132506789404841) (leaf 136905372803301))) (.fork (leaf 132506789388489) (.fork (leaf 132506789388457) (leaf 136905372803241))))))) (.fork (.fork (.fork (.fork (.fork (leaf 147498100627510491568734376) (.fork (leaf 1925227) (leaf 67627280851043))) (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723)))) (.fork (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728683))) (.fork (leaf 1941613) (.fork (leaf 59930162339885) (leaf 68726792233005))))) (.fork (.fork (.fork (leaf 110016824881924623630630956) (.fork (leaf 139104396091621) (leaf 132507057823949))) (.fork (leaf 132507057823917) (.fork (leaf 139104396091597) (leaf 139104396091565)))) (.fork (.fork (leaf 132507057627309) (.fork (leaf 1957999) (leaf 110621361578709332567834670))) (.fork (leaf 140203907735783) (.fork (leaf 132507192058031) (leaf 140203907735727)))))) (.fork (.fork (.fork (.fork (leaf 132507192107241) (.fork (leaf 141303419363561) (leaf 132507192074449))) (.fork (leaf 141303419347177) (.fork (leaf 132507057856721) (leaf 141303419314385)))) (.fork (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880))) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))))) (.fork (.fork (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 2007157))) (.fork (leaf 68727597867109) (.fork (leaf 68727597867061) (leaf 66528306044981)))) (.fork (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434528969722038816768052) (leaf 112434676543674628493180980))) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023))) (.fork (leaf 113039213253971786519593046) (.fork (leaf 113038991888536552793096246) (leaf 113039213249465437307715638)))) (.fork (.fork (leaf 140204444672215) (.fork (leaf 2039929) (leaf 66528440393833))) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848))))) (.fork (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775456441) (leaf 136905641238713))) (.fork (leaf 136904835801273) (.fork (leaf 122) (leaf 250)))) (.fork (.fork (leaf 8523849851) (.fork (leaf 8389615723) (leaf 8389615707))) (.fork (leaf 8389615675) (.fork (leaf 8523833451) (leaf 8523833403)))))) (.fork (.fork (.fork (.fork (leaf 8255332459) (.fork (leaf 8255332443) (leaf 8255332411))) (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818)))) (.fork (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845))) (.fork (leaf 68727732084829) (.fork (leaf 68727732019261) (leaf 68727731888189))))) (.fork (.fork (.fork (leaf 114852675792886373586534460) (.fork (leaf 153543024963568506460930236) (leaf 2089087))) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959)))) (.fork (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))) (.fork (leaf 140204578889967) (.fork (leaf 140204578824415) (leaf 140204578824383))))))) (.fork (.fork (.fork (.fork (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023611969))) (.fork (leaf 70926889394241) (.fork (leaf 70926620958785) (leaf 141304358904001)))) (.fork (.fork (leaf 141304224686273) (.fork (leaf 141303956250817) (leaf 4210947))) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))))) (.fork (.fork (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095))) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4243725)))) (.fork (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227349))) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119)))))) (.fork (.fork (.fork (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043))) (.fork (leaf 4325663) (.fork (leaf 4227365) (leaf 4243749))))) (.fork (.fork (.fork (leaf 4210983) (.fork (leaf 4227369) (leaf 4260137))) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441)))) (.fork (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))) (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4292913) (leaf 4309297))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (.fork (leaf 4227381) (leaf 4243765))) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4227393)))) (.fork (.fork (leaf 4292929) (.fork (leaf 4358465) (leaf 4227397))) (.fork (leaf 4243781) (.fork (leaf 4227401) (leaf 4260169))))) (.fork (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))) (.fork (leaf 4211019) (.fork (leaf 4227405) (leaf 4243789)))) (.fork (.fork (leaf 4292941) (.fork (leaf 4211023) (leaf 4260175))) (.fork (leaf 4309327) (.fork (leaf 4276563) (leaf 4211031)))))) (.fork (.fork (.fork (.fork (leaf 4276567) (.fork (leaf 4227421) (leaf 4243805))) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961)))) (.fork (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4358499))))) (.fork (.fork (.fork (leaf 4227433) (.fork (leaf 4276585) (leaf 4243821))) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4227445)))) (.fork (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4227449))) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4243837)))) (.fork (.fork (leaf 4211071) (.fork (leaf 4407683) (leaf 4432411))) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))) (.fork (leaf 4424073) (.fork (leaf 4473225) (leaf 4407695)))) (.fork (.fork (leaf 4489615) (.fork (leaf 4424081) (leaf 4456849))) (.fork (leaf 4489617) (.fork (leaf 4538769) (leaf 4407707)))))) (.fork (.fork (.fork (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))) (.fork (leaf 4424093) (.fork (leaf 4456863) (leaf 4440485)))) (.fork (.fork (leaf 4424105) (.fork (leaf 4473257) (leaf 4407723))) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))))) (.fork (.fork (.fork (leaf 4555181) (.fork (leaf 4522419) (leaf 4407735))) (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4407755)))) (.fork (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4424141))) (.fork (.fork (leaf 4440525) (leaf 4538829)) (.fork (leaf 4407767) (leaf 4407779)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083))) (.fork (leaf 4555235) (.fork (leaf 4424169) (leaf 4424177)))) (.fork (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4555249))) (.fork (leaf 4407803) (.fork (leaf 4489723) (leaf 4522491))))) (.fork (.fork (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4456959))) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 286731)))) (.fork (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067)))))) (.fork (.fork (.fork (.fork (leaf 11677319179) (.fork (leaf 12080021515) (leaf 12214255627))) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))) (.fork (leaf 1597579) (.fork (leaf 13690830859) (leaf 13691347020))))) (.fork (.fork (.fork (leaf 14362001419) (.fork (leaf 745483) (leaf 1794059))) (.fork (leaf 1138779) (.fork (leaf 876555) (leaf 1925131)))) (.fork (.fork (leaf 1138795) (.fork (leaf 16107044875) (leaf 16107266160))) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 286739))) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443)))) (.fork (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075))) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))))) (.fork (.fork (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))) (.fork (leaf 1597587) (.fork (leaf 13690830867) (leaf 745491)))) (.fork (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 876563))) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267)))))) (.fork (.fork (.fork (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099))) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 16643981331)))) (.fork (.fork (leaf 16644202616) (.fork (leaf 11274616867) (leaf 11275624488))) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203))))) (.fork (.fork (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868))) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363)))) (.fork (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))) (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13690830883) (leaf 13691543628))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14362001443) (.fork (leaf 745507) (leaf 1794083))) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 876579)))) (.fork (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 942115))))) (.fork (.fork (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819))) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 94569274638376)))) (.fork (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176))) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056)))))) (.fork (.fork (.fork (.fork (leaf 13087604776) (.fork (leaf 112161460944936) (leaf 11275034664))) (.fork (leaf 14698217512) (.fork (leaf 11275165736) (leaf 15771959336)))) (.fork (.fork (leaf 131952670539816) (.fork (leaf 11275231272) (leaf 16308830248))) (.fork (leaf 136350717116456) (.fork (leaf 95669054717996) (leaf 11543207980))))) (.fork (.fork (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 112161729380396))) (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 11543666732)))) (.fork (.fork (leaf 136350985551916) (.fork (leaf 11677425710) (leaf 112161863598126))) (.fork (leaf 12080078900) (.fork (leaf 12080144436) (leaf 112162266251316))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080341044) (.fork (leaf 12080472116) (leaf 15772057652))) (.fork (leaf 12080537652) (.fork (leaf 136351522422836) (leaf 12214296630)))) (.fork (.fork (leaf 12214362166) (.fork (leaf 112162400469046) (leaf 12214689846))) (.fork (leaf 12214755382) (.fork (leaf 136351656640566) (leaf 548923))))) (.fork (.fork (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))) (.fork (leaf 13690830907) (.fork (leaf 1794107) (leaf 1531995)))) (.fork (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))) (.fork (leaf 16107044923) (.fork (leaf 942139) (leaf 1990715)))))) (.fork (.fork (.fork (.fork (leaf 1532019) (.fork (leaf 16643981371) (leaf 16644530296))) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 14362001475)))) (.fork (.fork (leaf 14362894422) (.fork (leaf 745539) (leaf 1794115))) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 876611))))) (.fork (.fork (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315))) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 942147)))) (.fork (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 117661435084876)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13690953804) (.fork (leaf 13691084876) (leaf 15772254284))) (.fork (leaf 13691150412) (.fork (leaf 136353133035596) (leaf 876635)))) (.fork (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 16107044955))) (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747))))) (.fork (.fork (.fork (leaf 1794163) (.fork (leaf 16643981403) (leaf 16644792440))) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16107069552) (.fork (leaf 136355548954736) (leaf 16643981427)))))) (.fork (.fork (.fork (.fork (leaf 16644989048) (.fork (leaf 37716295688) (leaf 38790381618))) (.fork (leaf 38924746820) (.fork (leaf 39193231434) (leaf 39461732434)))) (.fork (.fork (leaf 39595999320) (.fork (leaf 39730249820) (leaf 40133034092))) (.fork (leaf 40401535092) (.fork (leaf 40535769206) (leaf 4964915))))) (.fork (.fork (.fork (leaf 5046879) (.fork (leaf 5128809) (leaf 5210739))) (.fork (leaf 5292669) (.fork (leaf 5374599) (leaf 5456529)))) (.fork (.fork (leaf 5538459) (.fork (leaf 46176444995) (leaf 5718705))) (.fork (leaf 46981849669) (.fork (leaf 5800635) (leaf 5817021))))))) (.fork (.fork (.fork (.fork (.fork (leaf 5882565) (.fork (leaf 48324190793) (leaf 5898951))) (.fork (leaf 5964495) (.fork (leaf 5980881) (leaf 6046425)))) (.fork (.fork (leaf 49666531917) (.fork (leaf 6062811) (leaf 50337702479))) (.fork (leaf 50471936591) (.fork (leaf 6226671) (leaf 51143107153))))) (.fork (.fork (.fork (leaf 6243057) (.fork (leaf 6308601) (leaf 6324987))) (.fork (leaf 6390531) (.fork (leaf 6406917) (leaf 53156618839)))) (.fork (.fork (leaf 6488847) (.fork (leaf 6570777) (leaf 54633194075))) (.fork (leaf 6677085) (.fork (leaf 113) (leaf 9060786307)))))) (.fork (.fork (.fork (.fork (leaf 9866092675) (.fork (leaf 13087318147) (leaf 13087367299))) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 1089541)))) (.fork (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595))) (.fork (leaf 37933755179011) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243))))) (.fork (.fork (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 81923079708803))) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108312969388163)))) (.fork (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))) (.fork (.fork (leaf 12644987756547) (leaf 39033266823171)) (.fork (leaf 39033669476355) (leaf 79187223900077411688054791))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691))) (.fork (leaf 91818818592899) (.fork (leaf 91819355463811) (leaf 109412615250051)))) (.fork (.fork (leaf 117877573070759544562450567) (.fork (leaf 79791760605864921497911300) (leaf 94018647187587))) (.fork (leaf 111610833232003) (.fork (leaf 86321394720901) (leaf 112711552835717))))) (.fork (.fork (.fork (leaf 112711552966797) (.fork (leaf 119691183188135269071143044) (leaf 43433863536647))) (.fork (leaf 114908697059465) (.fork (leaf 120899075936032527735685256) (leaf 28039358603267)))) (.fork (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 116008879808643))) (.fork (leaf 29139004465157) (.fork (leaf 117110136316053) (leaf 117108525670533)))))) (.fork (.fork (.fork (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 122108149311589196837830788))) (.fork (leaf 1237015) (.fork (leaf 47832447000599) (leaf 47832447049751)))) (.fork (.fork (leaf 118208171532423) (.fork (leaf 122712686017380005652349062) (leaf 1253401))) (.fork (leaf 48929945346057) (.fork (leaf 48929945329673) (leaf 48932092846101))))) (.fork (.fork (.fork (leaf 48932092846089) (.fork (leaf 84626873552489231146975240) (leaf 10671595675))) (.fork (leaf 10537361555) (.fork (leaf 12550643867) (leaf 14698127515)))) (.fork (.fork (leaf 10671579283) (.fork (leaf 12550660251) (leaf 12550627475))) (.fork (leaf 14698111123) (.fork (leaf 14698373275) (leaf 1286173))))))) (.fork (.fork (.fork (.fork (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 121506572230805))) (.fork (leaf 121506572230797) (.fork (leaf 122606218076311) (leaf 122606218076303)))) (.fork (.fork (leaf 124806046703747) (.fork (leaf 29140078338053) (leaf 125906229502117))) (.fork (leaf 125905692565637) (.fork (leaf 126945623549545180858433668) (leaf 126945623585576176900653188))))) (.fork (.fork (.fork (leaf 1368103) (.fork (leaf 25841275035655) (leaf 56628003282983))) (.fork (leaf 56627600613383) (.fork (leaf 56628003266567) (leaf 88859811120682653817520134)))) (.fork (.fork (leaf 127004935774343) (.fork (leaf 127005338427527) (leaf 127550160291364786691915910))) (.fork (leaf 127550160291368085226799238) (.fork (leaf 22542605918217) (leaf 57727112241189)))))) (.fork (.fork (.fork (.fork (leaf 26940786663433) (.fork (leaf 26940786647049) (leaf 90068884532266470469812234))) (.fork (leaf 128759233702948603344208010) (.fork (leaf 24741897609229) (leaf 130303739125901)))) (.fork (.fork (leaf 129361999467265690067828876) (.fork (leaf 34637770743847) (leaf 91276186993368266130636814))) (.fork (leaf 91277957880799342247591950) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))))) (.fork (.fork (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))) (.fork (leaf 1450033) (.fork (leaf 106114751783057) (leaf 132504104607919)))) (.fork (.fork (leaf 132504104607917) (.fork (leaf 33538661834789) (leaf 33538661834773))) (.fork (leaf 29140480991253) (.fork (leaf 33538661720085) (leaf 131781917195878797998850196)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1499191) (.fork (leaf 65424767508519) (leaf 34638307680295))) (.fork (leaf 34638307680279) (.fork (leaf 30239992635415) (leaf 34638307581975)))) (.fork (.fork (leaf 35737953558581) (.fork (leaf 35737953542185) (leaf 106115288703129))) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260044443))))) (.fork (.fork (.fork (leaf 1548349) (.fork (leaf 68723839311901) (leaf 139101174472885))) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 106115691372719)))) (.fork (.fork (leaf 140200686117023) (.fork (leaf 4362592317) (leaf 12953575609))) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 17248559281)))))) (.fork (.fork (.fork (.fork (leaf 17248559265) (.fork (leaf 97926681115941660810297348) (leaf 117111747322053))) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 1630279)))) (.fork (.fork (leaf 56630687948871) (.fork (leaf 47834057990151) (leaf 56630151012359))) (.fork (leaf 98531217821732469624815622) (.fork (leaf 118210990497927) (leaf 137221566992417901034094726))))) (.fork (.fork (.fork (leaf 114912455614661) (.fork (leaf 110514274869385) (leaf 128107132035271))) (.fork (leaf 128106595147913) (.fork (leaf 128107132035269) (leaf 128107668906121)))) (.fork (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103698205960868233352))) (.fork (leaf 130306960629901) (.fork (leaf 139034586759936223286427788) (leaf 61029271330891))))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232104534031) (.fork (leaf 61028197556239) (leaf 100949364644899552838074382))) (.fork (leaf 132505178579145) (.fork (leaf 114912724066449) (leaf 140848787191138354948751506)))) (.fork (.fork (leaf 134705007206611) (.fork (leaf 134704470319301) (leaf 117112149942421))) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628))))) (.fork (.fork (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896928613806145684) (leaf 141453323896930263274913940))) (.fork (leaf 1761367) (.fork (leaf 65426915254295) (leaf 65426780905495)))) (.fork (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638))) (.fork (leaf 103367511432038939215052822) (.fork (leaf 103367511432038389123694614) (leaf 135804653068499)))))) (.fork (.fork (.fork (.fork (leaf 122609976631447) (.fork (leaf 135804116164807) (leaf 142057860602721072089546950))) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)))) (.fork (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 136903762043093))) (.fork (leaf 136903762043081) (.fork (leaf 136903762026697) (leaf 119311307448473))))) (.fork (.fork (.fork (leaf 67626072694811) (.fork (leaf 138003676356763) (leaf 138003407855771))) (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 143871470702081848601313436)))) (.fork (.fork (leaf 140202699579551) (.fork (leaf 144474900589715786290544798) (leaf 144476007398866557538517150))) (.fork (.fork (leaf 1843297) (leaf 53332690051161)) (.fork (leaf 53332690051153) (leaf 53332690018385)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70925010329689) (.fork (leaf 70925010313305) (leaf 70925010280529))) (.fork (leaf 106390194929471084095471648) (.fork (leaf 6913024035) (leaf 15504023779)))) (.fork (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15504007363))) (.fork (leaf 15504007331) (.fork (leaf 16309313731) (leaf 59930430972003))))) (.fork (.fork (.fork (leaf 59930162520101) (.fork (leaf 64328208785445) (leaf 107598678076773038304034852))) (.fork (leaf 130307766132963) (.fork (leaf 134706081079523) (leaf 130307497681093)))) (.fork (.fork (leaf 130307497681061) (.fork (leaf 134705544192165) (leaf 125909316706469))) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 57731273482311)))))) (.fork (.fork (.fork (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 108203214782563847118569510))) (.fork (leaf 128108608643271) (.fork (leaf 135805726941411) (leaf 131407143526599)))) (.fork (.fork (leaf 131407143526567) (.fork (leaf 135805190037671) (leaf 127008828350631))) (.fork (leaf 146893563953245979992965286) (.fork (leaf 108807751488355205487820872) (leaf 108807456308923179341512744))))) (.fork (.fork (.fork (leaf 108807751488355205353373736) (.fork (leaf 136904835915977) (leaf 128108608430249))) (.fork (leaf 136904835899593) (.fork (leaf 128108474212521) (leaf 136905372803273)))) (.fork (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 147498100659037338362216616))) (.fork (leaf 138004481728715) (.fork (leaf 68726792429645) (leaf 139104127590573))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026764))) (.fork (leaf 148706731317236538923385004) (.fork (leaf 148707174039094307952623788) (leaf 69826438291535)))) (.fork (.fork (leaf 61029808201775) (.fork (leaf 69826438094895) (leaf 140203773452463))) (.fork (leaf 149311710749391465442230478) (.fork (leaf 149311710744885116767158446) (leaf 132507192107217))))) (.fork (.fork (.fork (leaf 149916247450678124873580720) (.fork (leaf 149915694034844014924660912) (leaf 138005152948451))) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 68727329300533)))) (.fork (.fork (leaf 139104933028053) (.fork (leaf 136905641205973) (leaf 139104664330421))) (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785076) (leaf 2023543)))))) (.fork (.fork (.fork (.fork (leaf 69826975162423) (.fork (leaf 69826975031351) (leaf 113039213253971786519461942))) (.fork (leaf 140204444672231) (.fork (leaf 136905775440087) (leaf 140204310323415)))) (.fork (.fork (leaf 140204310323383) (.fork (leaf 136905775554745) (leaf 152334099125940578825339096))) (.fork (leaf 8389615731) (.fork (leaf 17114833147) (leaf 16980599027))))) (.fork (.fork (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 17114816755))) (.fork (leaf 17114816731) (.fork (leaf 17114816699) (leaf 16846315755)))) (.fork (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))) (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 68727732019293)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067180253))) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578693311)))) (.fork (.fork (leaf 141304358969537) (.fork (leaf 141304224751809) (leaf 4309251))) (.fork (leaf 4227333) (.fork (leaf 4210951) (leaf 4260103))))) (.fork (.fork (.fork (leaf 4227337) (.fork (leaf 4276489) (leaf 4309257))) (.fork (leaf 4227341) (.fork (leaf 4276501) (leaf 4325659)))) (.fork (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4292893))) (.fork (leaf 4325661) (.fork (leaf 4342045) (leaf 4210975)))))) (.fork (.fork (.fork (.fork (leaf 4260127) (.fork (leaf 4276517) (leaf 4210987))) (.fork (leaf 4243755) (.fork (leaf 4292907) (leaf 4292909)))) (.fork (.fork (leaf 4309293) (.fork (leaf 4358445) (leaf 4292911))) (.fork (leaf 4309295) (.fork (leaf 4276531) (leaf 4325683))))) (.fork (.fork (.fork (leaf 4276533) (.fork (leaf 4276535) (leaf 4260161))) (.fork (leaf 4276549) (.fork (leaf 4309317) (leaf 4211015)))) (.fork (.fork (leaf 4260167) (.fork (leaf 4292939) (leaf 4309325))) (.fork (leaf 4342093) (.fork (leaf 4292943) (leaf 4211027))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292957) (.fork (leaf 4243813) (leaf 4211047))) (.fork (leaf 4260201) (.fork (leaf 4309353) (leaf 4227437)))) (.fork (.fork (leaf 4276597) (.fork (leaf 4325749) (leaf 4260215))) (.fork (leaf 4260217) (.fork (leaf 4227453) (leaf 4292989))))) (.fork (.fork (.fork (leaf 4325757) (.fork (leaf 4358525) (leaf 4260223))) (.fork (leaf 4440451) (.fork (leaf 4505987) (leaf 4424069)))) (.fork (.fork (leaf 4440453) (.fork (leaf 4538757) (leaf 4407687))) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4456847)))))) (.fork (.fork (.fork (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4456855))) (.fork (leaf 4440475) (.fork (leaf 4538781) (leaf 4424101)))) (.fork (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4555177))) (.fork (leaf 4489643) (.fork (leaf 4506029) (leaf 4407727))))) (.fork (.fork (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4506031))) (.fork (leaf 4407731) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4456905))) (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4506061) (leaf 4407763))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533))) (.fork (leaf 4473301) (.fork (leaf 4456919) (leaf 4473303)))) (.fork (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407775))) (.fork (leaf 4456927) (.fork (leaf 4424165) (leaf 4440549))))) (.fork (.fork (.fork (leaf 4555237) (.fork (leaf 4407783) (leaf 4473319))) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4407791)))) (.fork (.fork (leaf 4456943) (.fork (leaf 4424181) (leaf 4440565))) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))))) (.fork (.fork (.fork (.fork (leaf 4522489) (.fork (leaf 4440571) (leaf 4440573))) (.fork (leaf 4489725) (.fork (leaf 4522493) (leaf 4555261)))) (.fork (.fork (leaf 4407807) (.fork (leaf 4489727) (leaf 4522495))) (.fork (leaf 11543863340) (.fork (leaf 11678081070) (leaf 12080734260))))) (.fork (.fork (.fork (leaf 12214951990) (.fork (leaf 1532043) (leaf 13422362635))) (.fork (leaf 13422911560) (.fork (leaf 14362435670) (leaf 1794187)))) (.fork (.fork (leaf 1925259) (.fork (leaf 1990795) (leaf 11543928876))) (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526))) (.fork (leaf 1532051) (.fork (leaf 13422362643) (leaf 13422977096)))) (.fork (.fork (leaf 13691412556) (.fork (leaf 14362001427) (leaf 14362501206))) (.fork (leaf 1794195) (.fork (leaf 1990803) (leaf 13422362659))))) (.fork (.fork (.fork (leaf 13423108168) (.fork (leaf 14362632278) (leaf 109962437656616))) (.fork (leaf 117659019165736) (.fork (leaf 100067101294636) (leaf 12550766636)))) (.fork (.fork (leaf 109962706092076) (.fork (leaf 117659287601196) (leaf 11543470124))) (.fork (leaf 14698250284) (.fork (leaf 131952938975276) (leaf 16308863020)))))) (.fork (.fork (.fork (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934))) (.fork (leaf 109962840309806) (.fork (leaf 117659421818926) (leaf 14698266670)))) (.fork (.fork (leaf 11677818926) (.fork (leaf 131953073193006) (leaf 11677884462))) (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 100067638165556))))) (.fork (.fork (.fork (leaf 12550832180) (.fork (leaf 13087703092) (leaf 109963242962996))) (.fork (leaf 117659824472116) (.fork (leaf 14698315828) (leaf 131953475846196)))) (.fork (.fork (leaf 16308928564) (.fork (leaf 12550848566) (leaf 13087719478))) (.fork (.fork (leaf 109963377180726) (leaf 117659958689846)) (.fork (leaf 12214558774) (leaf 14698332214)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15772074038) (.fork (leaf 131953610063926) (leaf 16308944950))) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13691740236)))) (.fork (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1925307))) (.fork (leaf 16107659376) (.fork (leaf 1990843) (leaf 13422362691))))) (.fork (.fork (.fork (leaf 13423370312) (.fork (leaf 112163608428616) (leaf 117661166649416))) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 13422649416)))) (.fork (.fork (leaf 15772221512) (.fork (leaf 131954818023496) (leaf 13422714952))) (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 14698512460)))))) (.fork (.fork (.fork (.fork (leaf 131955086458956) (.fork (leaf 16309125196) (leaf 14362042454))) (.fork (leaf 14698594390) (.fork (leaf 14362173526) (leaf 15772336214)))) (.fork (.fork (leaf 131955757547606) (.fork (leaf 14362239062) (leaf 16309207126))) (.fork (leaf 136353804124246) (.fork (leaf 1925339) (leaf 1990875))))) (.fork (.fork (.fork (leaf 16309420144) (.fork (leaf 37850546188) (leaf 37984780302))) (.fork (leaf 38119047188) (.fork (leaf 38253281302) (leaf 38387613732)))) (.fork (.fork (leaf 38521847846) (.fork (leaf 39058980934) (leaf 39864483934))) (.fork (leaf 40267268206) (.fork (leaf 5046837) (leaf 5128759))))))) (.fork (.fork (.fork (.fork (.fork (leaf 42149421623) (.fork (leaf 42820592185) (leaf 5227125))) (.fork (leaf 42954826297) (.fork (leaf 43491762747) (leaf 5309055)))) (.fork (.fork (leaf 43625996859) (.fork (leaf 5325441) (leaf 44162933309))) (.fork (leaf 5390985) (.fork (leaf 44297167421) (leaf 5407371))))) (.fork (.fork (.fork (leaf 44431401533) (.fork (leaf 44834103871) (leaf 5472915))) (.fork (leaf 44968337983) (.fork (leaf 5489301) (leaf 45102572095)))) (.fork (.fork (leaf 5505687) (.fork (leaf 5554845) (leaf 5571231))) (.fork (leaf 5587617) (.fork (leaf 5636775) (leaf 5653161)))))) (.fork (.fork (.fork (.fork (leaf 5669547) (.fork (leaf 5735091) (leaf 47116083781))) (.fork (leaf 5751477) (.fork (leaf 47250317893) (leaf 47787254343)))) (.fork (.fork (leaf 5833407) (.fork (leaf 47921488455) (leaf 5849793))) (.fork (leaf 5915337) (.fork (leaf 5931723) (leaf 5997267))))) (.fork (.fork (.fork (leaf 6013653) (.fork (leaf 6079197) (leaf 6095583))) (.fork (leaf 6161127) (.fork (leaf 6177513) (leaf 51277341265)))) (.fork (.fork (leaf 6259443) (.fork (leaf 51948511827) (leaf 6341373))) (.fork (.fork (leaf 6423303) (leaf 6505233)) (.fork (leaf 6431319) (leaf 6513241))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 22 0 [23, 6, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 23 0 2 (by decide))), (sz.lift (by decide) (m.bitC 23 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨(sz.holeEC 0 (by decide)), (sz.holeEC 8 (by decide))⟩⟩, ⟨(sz.holeEC 9 (by decide)), ⟨(sz.holeEC 11 (by decide)), (sz.holeEC 13 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 14 (by decide)), ⟨(sz.holeEC 15 (by decide)), (sz.holeEC 18 (by decide))⟩⟩, ⟨(sz.holeEC 20 (by decide)), ⟨(sz.holeEC 21 (by decide)), (sz.scInitC)⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 1 0 (by decide)), ⟨(sz.scPropC 2 0 (by decide)), (sz.scPropC 3 0 (by decide))⟩⟩, ⟨(sz.scPropC 4 0 (by decide)), ⟨(sz.scPropC 5 0 (by decide)), (sz.scPropC 6 0 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 7 0 (by decide)), ⟨(sz.scIncC 8 1 (by decide)), (sz.scPropC 9 1 (by decide))⟩⟩, ⟨(sz.scIncC 9 2 (by decide)), ⟨(sz.scPropC 10 1 (by decide)), (sz.scPropC 10 2 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.scPropC 11 1 (by decide)), ⟨(sz.scIncC 11 2 (by decide)), (sz.scPropC 11 2 (by decide))⟩⟩, ⟨(sz.scPropC 12 1 (by decide)), ⟨(sz.scPropC 12 2 (by decide)), (sz.scPropC 13 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 13 2 (by decide)), ⟨(sz.scPropC 13 2 (by decide)), (sz.scIncC 14 2 (by decide))⟩⟩, ⟨(sz.scIncC 14 3 (by decide)), ⟨(sz.scPropC 15 2 (by decide)), (sz.scIncC 15 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 15 3 (by decide)), ⟨(sz.scPropC 16 2 (by decide)), (sz.scPropC 16 3 (by decide))⟩⟩, ⟨(sz.scPropC 17 2 (by decide)), ⟨(sz.scPropC 17 3 (by decide)), (sz.scIncC 18 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 18 3 (by decide)), ⟨(sz.scPropC 19 3 (by decide)), (sz.scIncC 20 4 (by decide))⟩⟩, ⟨(sz.scCapC 21 (by decide)), ⟨extraU0, (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 23, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 23, 3] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [27, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [57, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 4 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 3 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 3 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 4 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 4 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 4 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), (sz.lift (by decide) (m.bitC 61 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), ⟨(sz.holeEC 1 (by decide)), (sz.holeEC 2 (by decide))⟩⟩, ⟨(sz.holeEC 3 (by decide)), ⟨(sz.holeEC 4 (by decide)), (sz.holeEC 5 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 6 (by decide)), ⟨(sz.holeEC 10 (by decide)), (sz.holeEC 16 (by decide))⟩⟩, ⟨(sz.holeEC 19 (by decide)), ⟨(sz.scStep1C 1 (by decide)), (sz.scStep1C 2 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.scIncC 2 1 (by decide)), ⟨(sz.scIncC 3 1 (by decide)), (sz.scPropC 3 1 (by decide))⟩⟩, ⟨(sz.scIncC 3 2 (by decide)), ⟨(sz.scIncC 4 1 (by decide)), (sz.scPropC 4 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 4 2 (by decide)), ⟨(sz.scPropC 4 2 (by decide)), (sz.scIncC 5 1 (by decide))⟩⟩, ⟨(sz.scPropC 5 1 (by decide)), ⟨(sz.scIncC 5 2 (by decide)), (sz.scPropC 5 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 5 3 (by decide)), ⟨(sz.scIncC 6 1 (by decide)), (sz.scPropC 6 1 (by decide))⟩⟩, ⟨(sz.scIncC 6 2 (by decide)), ⟨(sz.scPropC 6 2 (by decide)), (sz.scIncC 6 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 6 3 (by decide)), ⟨(sz.scPropC 7 1 (by decide)), (sz.scPropC 7 2 (by decide))⟩⟩, ⟨(sz.scPropC 7 3 (by decide)), ⟨(sz.scPropC 8 1 (by decide)), (sz.scPropC 8 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 8 3 (by decide)), ⟨(sz.scPropC 9 2 (by decide)), (sz.scIncC 9 3 (by decide))⟩⟩, ⟨(sz.scPropC 9 3 (by decide)), ⟨(sz.scIncC 9 4 (by decide)), (sz.scIncC 10 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 10 3 (by decide)), ⟨(sz.scIncC 10 4 (by decide)), (sz.scPropC 10 4 (by decide))⟩⟩, ⟨(sz.scPropC 11 3 (by decide)), ⟨(sz.scPropC 11 4 (by decide)), (sz.scPropC 12 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 12 4 (by decide)), ⟨(sz.scPropC 13 3 (by decide)), (sz.scPropC 13 4 (by decide))⟩⟩, ⟨(sz.scPropC 14 3 (by decide)), ⟨(sz.scPropC 14 4 (by decide)), (sz.scIncC 15 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 15 4 (by decide)), ⟨(sz.scIncC 16 4 (by decide)), (sz.scPropC 16 4 (by decide))⟩⟩, ⟨⟨(sz.scPropC 17 4 (by decide)), (sz.scPropC 18 4 (by decide))⟩, ⟨(sz.scCapC 18 (by decide)), (sz.scCapC 19 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed32Bank.Shared0


namespace Packed32Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x3d901d9436c816cb01b20eb28359015970cb204b28059079960e6406650d32e0a6402650e320632c08c830ca08640065c3f481f4a07a41ba582e900e943b4bc1b480b4a19a409a5806907a941d480d4b86a902a940548394b06520252862970452005287c903c9607241b250592c06483a4a0d240525864902494024be1e240e2503120d12c1448044a1c240c25c0848304a0824002587f103f140f8b86f102f1407883b8b06e202e286710271700e20f6283b101b161ac40ac50162f0e62066281310631608c400c50fa207a2e07441b4505a201a2c3a881a8a0545c3288128a01441e45839101914348b05220122871103116044418450422fc00883f0a0f84078586e102e1407083b0b8361016143308130b00c20f4283a1703420d4282a100a161c840c8502420c42e088400850f820782c0e08360a0b05e03041d0506820282c3208120a01041e05c1c080c0a1a040a05808107014180b8101060141008000b0ffc07fc85fe607f81bf905fc01fcc3bf01bf205f9f0cfc04fc807e07be60ef806f90d7c057ce02f81cf9067c027cc31f011f200f9c3ef01ef207781b7982de00de43af306bc02bc865e025e601781e79073cf033c0d3c829e009e61c780c79023c0c3ce087800790fdc07dcc0f7037720bb9c07703b720db805b9866e026e403730f5c075c81ae06ae60ab802b90e5cfe0cb804b90c5c045cc01703e720f380739c3670167203381d39834e014e43273824e004e43c701c73031c0d1c828e008e70e1c061c810e060e6083800390fecf07ec0bec81f606f660bd803d90eec06ece05d819d904ec00ecc3db01db206d9c35b015b202d81cd983360136431b3046c006c87d603d6607581b5905acf80d6075641ab00ab30cac04ac805607967072c032c86960296602581c59062ce04581859042c002cc3f301f3207981b99c173007321d980d998166066641333c03303d320e98069986a602a640530393383260126431301133004c0f8c83c67038c0d8c82c600c661d180d19028cc3230123201181e198386018643433f050c010c87060306604181819040c000ce1fe80fe90bf403f4c37d017d203e9c3bd01bd205e819e9827a007a43dd01dd381ba06ba415d005d30e740674813a7863a023a401d03ed307b403b486da02da701b40eb4835a015a61968096900b4e1e680e6903340d34c14d004d21c69831a011a430d010d300340fd483ea7c0f5037520ba803a9876a036a40b503353826a006a43d501d5303540d5482aa701540e54832a012a618a808a90054c3e501e5207281b2982ca00ca43a53c1a500a5219280929804a078a41c500c53868a028a40450385306140214860a70414001487f203f2607c81bc905e4c07903b920dc805c98672027240393fc3d901d9206c81ac982b200b2439901993813206324119001930fa407a481d270da405a480d2075260d4805490ca404a4e01481e4907240324c349014920249e1c480c4902240c24c109000921f880f89c0f1037120b8803898762036240b1386620262403103d130744034486a260a8802890e440644c091031120889f00440f8483c201c261b080b0901840e84e0d0805090c840484c02103c120e09c0c1034120a080209870203024081030138202000243fe01fe30bf803f886fc782fc00fc43be01be302f80cf8827c007c70f78077881bc06bc60af002f10e78e0cf004f10c780478c01e03ee20f7181dc06dc416e006e30eb806b8815c7e1970097100b80f38c1ce00ce21a700a71c04e038e20c700471861c021c400e387ec03ec40f60376305d801d8876c036c702d80cd8826c006c61eb00eb10358f0d58055880ac072c60cb004b10c580458e00b01f3107980398c366016620331c3a601a6205301931824c004c43c6307180318868c028c602301c310618f810c060c4106000630fe807e881f406f4705e801e887740374605d019d104e8e01d01ed107680368c35a015a202d187340334409a031a30468006887d4783d401d4436a016a301a80ea88354015470ca804a88054079460e5006510d28e0a5002510e280628c08a030a20851801407e441f200f230dc805c880e47f0ec806c8816406646099001910f480748e06901a9105480148c392019220491c3120112200901f1183c401c443620162380c4074441a200a230c880488804478784038440c2034230508010887040304702080c088204000461fe00fe10bf0e07e01be105f001f0c3bc01bc205e186780278403c03dc30770037086b87c15c005c21ce00ce181380638411c001c387d803d840ec036c305b001b08758706b002b086580258601601e6107300330e1a600a6101300e30c18c008c21861e086000610fd007d0c0f4037420ba003a1c3b401b4205a019a18268006843d4383a801a843540154301500e508328604a018a104500050c3e401e420721f86c802c8406403a430690029086480248700900f108388018861a200a210110e1c200c2102100c10c104000421fc00fc1c0f8037820bc003c18770037040b83c3380138201c01ec183b001b043580158380b007304198009830c600460803070fa007a081d006d060b4003410ea0c1a800a82194009418050079041c83e06401a4105200120c3880188204401841c108000821f800f8181e006e04170380e0076041b000b030cc004c0806061e800e8103400d40c150005021c81e0c8004810c400440c01003e020f000701c3600160203001d0183400140432038240004043c001c0303000d008280602001c0106000200c300010020001ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x121586b58106a382b09cd07e1839d42dca1f6506918429415860ec3048e82a0c1b2a1ee58f0c82caa2dcb09cd085282b0c1d860d1d048e851941b291f6584b883f0c24ca18a5048683434094e08cd0f32c2d2c2d721a6586c983b2a24cb097102048651228cb0b0b07858394c1aa6043307d9839c41a720ee88ad2c22ac1d560d9306a98264c1c660a330e52c39c43f520a708c52c39d420f110a585558394c16161d248d92c1004138209e48e92c29d42f71152587d98354c1e151125870582c2c1b260e530769810cc13620a708c12c6e4415991025845586ee4195517c5852683bd2378b0d0b0a9c8294c11f208cb076682b341d1a0fc307058242c16160d9307c98394c13560b2b055582e8c150618788ca2c100412e209cd04c08360413c20fe10e4282b34169608cb06c98294c1d960d0b0655850e41b5a0a9d06ca8247412f20ac28e42c27341f861a05054e836742009170584b583dac15d60d6b047583bac1e7609bb069d86202340b09cd07e1841e43df214390802c36b41d960dcb06c98294c16960bab0766847e61d1a1da08f7cc27341f860e0b04858342c16160d9307c98294c1ca60ecb04d583a2c11960aab06d683b3419ca0e8d07ea82e8c19da187985718230a20f317b904bc854e22f730e1506ca46ee61b260a53046583b34159a11b984c683a342e7116b9820082734169608cb06c98294c13260d0b0c9c45ce612e20fc30719826ac24c115398bcc83f0a3273143906d682a742c730d9505ca8345415ca0a408a1cc33941b3a0b94881cc339428b11fd989ec836522fb30a0104b08626227b319a10561477661df2090e8aecc294c1a1519d984b883f0c1d960dcb06c98294c16960d3305d5843661d9a0acd04c683a3424c1135984e682d2c11960d93052983b2c19560dad054e83e0c1585145987e183c4c1b3a0b950bccc382c1a160b0b06c98294c1ca609ab046582aac1d9a0acd056183a343ec1189987b083d0221331b89052047c6617f20ac48b8cc25c41ae20a8d04c6836241c120b890584478661f26090a8b0cc28041cc214a0890cc6ca417451c1986d683e7426d118198bc48580220330e05056247fa63f120fd28bf4c57a41e760d6b04b5876c22bd30d750ed883dac15d608eb0775826ec1a7616010ae0463a617a610e987c982bca3ed30a85048c45da6080a0ac48db4c5f241d6513698754837a23ad30f490584455a612e20fc306ea83f541d121a698746855241c111c6984e683aa41e720b6d06f447ea6080209710698824c414820f310704466a6139a1bc906f447aa608760ebb0e6046aa6080209cd07e4874a2295309cd04f4823a411da0ba88b94c2cc41ce11b2986818261416c51d29820082734179208e90473478a61ad609da8b14c3e8c12da160904dd470a62e9209348a14c2eec1dd6049a8814c360c17451fc9870485f261b260e328de4c4b24173a0dac8ee4c612411ed15c982008273414520be7057382a14167112c984e6837a4143a08e88c64c2eac266110c9850282b123e930d6b021d45d2613fa0ddb05b5822ea3a9311710465455261e8a0ba28ca4c29041326045306c98294c16960bab099885fc230930db707948383a3f1316a1076645e2611d609ba8dc4c264c08a60d930529837cc17561d088f44c364c1be51689852086a261b2609928944c3c0c15711c8985d185684169518898759836cc1b260a5304d582fcc3a1313310592454261ffe0dc7066e8299a3c13160104fe4582611d60e3a8d04c3e4c17a51209820083a8417420a408c04c2b14137a0a4504cc45fc6159a0b4d0ef844fc6173a1af08ef8c3b3434220acc8cf8c373414aa045506f2846c235e30e9d06d644bc612e20fc306c282e14202110f186c282c923ee30f93073945dc612e20fc3068282c141649157185a68382232e30f8d07b1445c614a60fd28f38c27341f860ddd05ee836d238e30fc30211811341a9a0ba3023183e8c1a860e128ed8c280411c20d6107a0446c6162a096c8f58c2bb41e7916b1852a85d8417ca0f408e58c364c1ba514b1875882902316309fd0d1083bf23e630ac504e4836441ba1133187e18344c16260ba28c98c27341ffe0d0b021583654132a0f6d052e450c6080209cd07d28281c1c4e0b2f04d782b242ba317110f28467461c160b0b06c98394c1c6604330dc84734614021281069d83bac11c20d61057583d0226a3096b06b5827aa2aa30fb1073882de413611e5184ca8382c1a160d930529838cc135608cb0fc8c3b3423220acc8dc8c25c41ce20a710244829241c11119184b883f0c169a0d4d0948c38241b1a0ba28a48c2d341a9a13e1090883b322e230fc3068982c4c174609ab06c98382c13291e1185ae8397412d91a1186a68484612e20fc304c683a3420230e0905d182ccc1aa6046a89f0c25c41f860b4b07a58364c1f260e3304d583a2c1c120ba306c68375221c30e630fb0c2b8c1745176186e68115414aa0f150e50455861cc60b8c8cb0c35ac1e75116185268698435820acc8d30c293415691261870483d341745146184b88232419920e088fd0c3f0c1b1609ab055a876861a9a0ba28ad0c364c135519a185858394c15551ea186ec82b122d430a53046546a861ad60eba8950c2f9414a91ca186f2825b229430b6107a0462861fc60fa28850c26341c111f2187e18292c13560ef5072682e8a2a430f9307454648613a20dd107c88384423811a2186e68108c197a0ebd0e80460861ae20feb070d8274416920f5089e0c29d413691dc184fe8570639820efc8ce0c2544161111c187ea826d425820a8a8d60c2d2c25830d9306c5473061b9a0423053e839f412da08bd07d146d0614021d81047583dac1c761041055d83bac123609d106e88354415220f408820c373413fa0efd055e829f412d91d8186b88386c163609d106e882d4413220b088940c37341eba095d04b6462061b9a042304fe83bf4157a09bd0e80c25b408fa0fa28c80c3bac1a75110182298780614a60d328b00c2b1408460493054983e8a28030f41069d83bac15d5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe8b06c983e4c1b160bd30ec5456ae12e2098d070482d3408a20acd055a837141f160f3106a48394c1e65172b84b882d2c1e960d9307c9838cc1b160e8b04da810d408a210a08e15c100412e211f3048a8532c169608cb06c98294c1c660d8b07e9826d408a20421070483c241f6114cb84b88512c3c960ed50744826541c120e0b05a68364c1b160ab48f25c25c4119a15c305a68662c1c11144b8200838cc12660d9307c98374c17161d8b84da810842165198b84b883a2415120f09078883b341b8a0e2508454622e2a42090a8845c10041ce20dd305e9810cc1b260f930729823cc1de60d8b0795832cc15e60b2b05d9826d414860f0305108108429520a7907ec822e223e7040104b88290413260b9302298364c1f260a5306e982d2c13a60b8b0699869cc169a0a4d070483c242aa11a7384b8823343ce20e89070483e2421651fb384b883f0c121a0d0d0466476ce1b820a53068582e5223670401066082b041bd2152505ca472ce32ea1b750f38462ce15ca18f48859c25e414e11f3384b883f0c121a0d0d06778233422da19a28899c36b41bda0ae88b19c25c41f860d05058283c141f8e0e1704c78253c119e0d230791825e435a519d384c98364c12960b4b0ec646b4e36a618d3076783fd4330518d387898658c164a1e89076546d4e222619530ed14754e15d6190108114654e1e260b2506f982fcc1b260a530765836cc195611630cd447e4e14e20e71071083b0414811d9386e98102c1c160e710d9282e522d270f8506de85b3421591c9385d983ecc1ca60d53021983c2c33691b1384e683acc1c16151386f4837b4172911138206837d41d9e0ac504e682fe4080a0d0f04fb85ff42efa0eb304d98364c1f260ef3076583cac15e60b2b0bb182f341d520a43059c82ec41f71176384e6836b41e0609690d51822e232c713f104e64458e139a16ed04f683b0a34c70e7507fa825e43b460f13022e82c942dda0bf30aec850e23b47198307674568e3a4a0dac8cd1c528c139911a386e98382c336916a389018273235470bb106dc44a8e13d2152506ca4528e1f3a099d06d64428e223a1f238f1185c8e0836091b06b583bac08760ebb055d862c23c470a0106b8879543e620dd104e887c741611102384b583dac1ad608eb079d826ec316115c3823a82934119911c38ed886d023d870d9f0dc484cc41356046b06c98354c1ba60b330b9e45d0e1d7a18a08da1c2d3411991343852b8235c31121aa88ca1c27341f860d310a018374c17a60d9307c9826ac15e608b9055c8280c15520ab709984560e31d208b88cc1c2b14139a0bf902028343c13ee17fd0a018374c17a6043306c983e4c1ca60ef3076582bcc17661c690bbe836b42407041d050e82ee2280704010738829c41a621f148bfec273413260b9304a98364c1f260d530759833cc13e60bcb0e34836b412d209e9020e82ee22efb040104f4837a41cd20aa90520465f614e60e7306c983e4c13260e3305e98729228fb0971056282fe4151e0a710ddec24c411620e088edec3cec1ad6096b0ed883cec19760d6b0475872f6087608db08ee462f61402041b07ad85f722e7b040104b882b14394a0a7107388243c13f20e8f0558822c4332a0a408a1ec106c1eb61db1050085f7614aa045505f283d04094209d08ceec32c414e111dd8b58828023dbb08eb058d8795235bb0f3b06b58346c3ca914dd85348116231bb0ca906f44437608020971045583aac1b260d5304c9838cc14660e090738829c424bb0e310a584717615060ec28a2ec298c1d85185d84e682d2c21da08ca8bcec25c416960acb06c98354c1c660ff30878838222d3b097107e1825241e8a1c8906664627614b20b68884ec24541b291f1d8748825441e811b1d8454824441bd20d190fb8826ca223b0d1b0cb082c6c093608eb0775838ec17761fec880ec2eec31611fed8940862c22fdb09cd075982ecc1b260e53076582aac30ea0dac8b76c2734129e08cf0bb8837cc17e610ed86c98294c1d960db30655836b413d2196d868e82b0a22db1a6505a5479b63b6a0dcc8b36c28041ae20ed104e8836441e421d688836c3f0c13560e6b05f182e8a275b0cdb076d835ac19d60f3b06dd878222d5b0cf9077c83eda255b0955049a472b63c020dca8a56c29c4315b1cb10779442b614020b9104ba827f411760cbb055d82dac11d60eeb072d837ac123613550768837441f520b21057045f361d961f5506e544f3614020dcd04b282d94179e0dbd0a0645b361ae2042305c8825d413fa0f3b045d835ac16d60d1b06ed879541e1a048d069a4453608c20a408f26c3b442c9b0abb07758246a249b0a0106b88108c2c32139505e082cd4126a0f0d04aa47636171a0ecc8ac6c56d417a60fd30219828cc1f260a5307298354c165608cb058583aac1d9a0b9507618398c1dda0a828886c25d417220d348b06c26642c021aa1052d470361ad60a5a8a06c25d417221c288806c27341ce20dd30219828cc1b260e5306a983b2c16160eab06d682a741b2a091d0561463d6139a0fc304ee82f741fa91b7584b882934169a19950aa8465d612e20e710538838c41f120e08893ac100431aa17d50538461d6139a0fc305fe83ff419851bb5824482cc2276b0ce505ca476d6316a096c8adac7ad4336b0d950a1a82e523d6b0e0b06858364c14a60e33046584552316b043b071d835ac11d60f3b04dd8580415f9153584e6836b41d960dcb06c98294c1a660a750aaa450d608020e710538827042fab0921052046f561cea18d508ca857561c160d0b05858364c14a60e5307198232c086611548c6ac264c08a61f5586c98294c1a66155489aac2e441b7a0d988aaac374c169611558c1283b323cab0d71056283b2413920b088e2ac346c1e360d6b06758296c08b6041904cc44e5614020f4109a882b82332b0e3107044465608020e750b1c45a561f120a708d4ac3d6411b204768e4ac373415ba096d0fa482cea3e2b0ab1052045c563a2a08d9079484b223a2b0eb305d98364c1ca609930719810cc3949) (ReplayFast.packedGroup 6 0xb0b0a89494861d660e0b0eaf4a486139a0db306858544a7c4309cd07e183bb41cc60b9505c68242c1f260d4a9e10c2d2c1e9608cb06c983e4c14a60ecb05058342c334615ce9be0c273419f20e7106e9810cc1b260e53076582ecc161619a306f4827a4172a0d9506f68597a6d83040104e6883041f4a0465051782cbc135e15d09a60c364c49830a530719826ac119613869060cde041b2e0a57046b833e476831aa90759836cc17660d9305298394c1c6609ab0465810cc266211549f20c275c15f2045d0d5483acc13660db307d98364c1f260a5306a9838cc13560a0b046583c2c234e15ce9bc0cae041bfa0b1f0b634ae06139a0fc30a3f82ff41ffa0a03025182a8c085a0d2d1000833e431aa2a8106cf8c8044a012a81820082b146e020a4105fc81014151e0e0f0a0182aa41a620bd30874832e26e030ac505fc81014151e0e0f0558839a4280618ad023c494060802045d076185fb411560aab06c98394c13260b0b0e3b8290264030401022e83b0c2fda09e90555834841ca60b0b06ca480061e260dc50212838942dfe0d9e8effc2ac4295a11fe8cffc24c42cfd11ff855883ee23dff0a150be245bfe158a1f190547810141c1e167f0498855fc1b260dd30a018440428f9157f84b8838cc1de61a7f0704459fe2b060e708d3fc7c64151e08b107dc451fe2bce1eef0b63441fe19f2151f0a6f868fc1d9a0acd0ce8872fc34be0d9307598757c395a15548e5fc10042c4e0a410aaa86e441b260bd3021983b2c1f260e530cd18282c176614a68d1fc3714084a13310c44826ac17560d9305298382c1b961d5e8eefc26ac119611de8cefc2eac23bf0ecd0566825c41f860e4d04a684a4229bf099304a98364c1aa60eb3070582f2c3abf09cd0cd186c4c13d20d950b2fc2c741b591a5f8200825c41f860e330765826ac33461331076682b34353e0e0906c68262417460de30b8f46a7e0802097107e182dc41292173906b185c7e164a188905f9876cc1bd1151f820082d2c11960d9305298264c1d960db306858668c172a132f06f486fbe1b820a4089f7c679c3e661fb305a58699436cd1eef84e683f0c1dba09dd06ee82f741fba09a307c382e9c169e0eef07e6824b41c460b230c57849bc30b51a6f879487da224df0401070082b942cb619af083d47ebe34120e8a8bd7c10041ba60a8b0738823041fa919af820083d2c11960f93052983a2c1fa6147b07ea462be3c5e0d6e8857c36f4172216cd0f26827f2265f040106d98342c13d20d2106ca478be341e1c2f024f87a84239d1c2f820082be408ba19cf05208264c1b26040b07058573e13ca0b948ce7c666c080111cf82008753c1c66093306998364c1f260a5306e982e2c08a60a41048a869aa3a9f040104b88406419f2188f05208264c172618d506c983e4c084a0dd3053982e2c1ce20a710b4783824169a1e8f87c4879c22d1f0971056283c2412620b190d3b4623e122a110f05e9810cc1f260e53050582c2c13ca09948887c29c415621f1902474683e08020ac50700867dc1e9608cb07c98294c1ce60fd306d98342c31ed19f7856285edc1c660d9306e983acc14e60e0b0c7bc71dc093e0dd9020082b1420320cf9073883b0411820d31068c869de081e169305bb471de08020af9022e82e541b820de88bdbc4adc1b260dd304a5825c419f20e71071883824171a1b42895bc25c4158a099307a983b4c12e60d8b079583764306e0b7105a682334159a0e250e5982f4c1f260d4b05c6460de12e20e090f8b879c42f2e049f0dab83b34084a0e25056287c64091e1b75020282f4c081e0f930ca182cac1e051b5784b882b14091209890f8c8123c1af21b75020282f4c081e0f93055482bcc165612888bcbc3c4c15f2045d076686c74151a0b7706de82e4413fa13ad045d8255416d60ddb069a47c5e1ca218170526832d4282e1c1702478250c3e32049f057c811743fb11c1784a285372282f1fe705624605e158a0acd0ff3c3c4c1b8a049f0a6e82fe4091d15e78efd85b1a33cf1aa70cd186d9c39ce0e3308738589a39cf11a70e33826ac21cf0ae506c98382c17291b6784e682d2c11960d9305298264c1a16166788ca82e5419ca0dac8e33c1004234e09ab05d58364c14a60eb302058382c08a614a705204469e12e20fc3099884362354f0dcb0cec8294c319114a7820082734172a0d95068a8348413d20ae90712837b41b5a19d904f24589e080209cd0719834cc1b260a5307598382c08a60dcb05208668c172a0d95068a83484226516c782008741c3f6612470ba384e1c1c661d47069945d1e080209ab05d58751e1b260a5307058114c1b960a410cd184272248f168709c3826ac17560d9305298382c1b961d8689c3c4cc43f211d878cd18461c1dca0b9488c3c2734334615a28b43c27341c660d3306c98294c1c160dcb0cd182e543a4a0ee506d64741e080209cd05a58232c1b260a5304c983b2c1a1619a305ca836543a4a091506d683b9414811dfb8200827341f8609dd06ee82f7413460fcd04968388c1646097506b78616c1c020ae50b2d841ec1e9608cb07c98294c1d160fd30c7a851ee11820cf90738441ee0802097108ed8330411820d11067c839c41ba60bd302198364c1f260e53071982acc11e60ef306c583cac15e60b2b05d982c2c1c120f03047482654169a0a150566879c414860dc50212829441f120ab905b482f641f7111db8c5982a2c1d160d9307c983b4c1c660d8b05e986d6c36ea08cc8dadc25c4131a0e0905a682b343ce20e250cba4596e15f2045d08d982e54311618b28c2dc10042236049f078982be408ba149b05208666e122a0d9509518382c14420d9306c5826d22937097104c98114c1b260a5305a5834cc1d9a151b8566826342ae1111b8200825c416861c2b08758290413260b9302298364c1f260a5306e982a2c16960b8b0699810d4131a0e0905a682b343ce20e250b4a443ae080209150b95851ac2b560e3304998364c1f260dd305c5869ae19f20a710e35c10841369146b8200810d41516))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x323986e983f4c1b260a5304d58232c621138398200825c4158a09cd07e18ce641f4a04650532826b4165e09af054082cb408de0e7706e7829841e260ef9069b840942fe20b4b07a582b2c1b260f9306a983d4c1c660ab307798362c13560e8b0595829ac1fe63859192c82c9416b20d691d2c8996417461fa106a68338c1d6a0e5107c4829e41bf20b0e932cc3a345f313a59856283fe41bed325987e182e14150a0ba30fd08338c5ad1385987e1855a4167a0ba304f187e825f330b3d068182d8a4f330d3d059e899c45ad13399820083e8414c209a1134c83c4c1b8a04250712834941b3e09d7024f842624d33040105628273467d20a4105e483f2408520a29052b8235c11ce09d7057382a5c1df217f105a583d2c15960d9307c98354c1c660ef3073982bcc1fe6221904e283fe4158a15c906d8836e464330df9020b4886612e23be913f482f9c2b920a850fb4824c4164a0e1904ea85a741c1127e987fc82b1277d30b3d05c28246267d3099302298364c14a60b4b0455834cc17560ecd05668eba423220d9f077c861d275d3149b06b74aba6080204a706cb828bc3f660b4b07d0826842d1128e984c98114c1b260a5305a5834cc175611a69db4c28bc62d12b6987338c9a266d30f790eec48da6158a0e450cb84b5a6139a0ac30661861d416da0a8298b4c129c1b2e0cef05f78287c3f661e6504b74a9a64a5223a89934c100412e20fd102188269c1e4e0fb106e983f4c1b260a5304d58232c7d1127a982008273408ca0a2f0a1848ea6080218d50f5a829c41ce232a90758838cc14820d9304e082d2c132a0cf505664aaa6166632a9853888ca41ce13ca984c98114c69530d93052982d2c1a660bab09c3482a674a209fc9f94c273432c619a9157882b0c13d209ed194848ca6080209710cee849741c11252986e983f4c1b260a5307198777a7c531d530f914b8a63c220dcc9b14c35b41c2a0dac9d14c25d46ba22fb09914c2934142a0acd0d6083ad2685309ab05d58364c14a60dcb1290480a65d123e889fe4c28041f86042309988cd24177a0b7d04be8b3241d9a0acd0546811341a9a0d35071a82e8c082a046307a083e8c14261e550b36823443c452cc984e682d2c11963c2106c98294c179a0ab304b9836cc1a16292113c482e526693294907a58f0841f260e731024825d431692949856283f0c08460ecd0566829341a9a048705d1871c408c60d6307d183314118a0efb06fd835e452212049849e836f415f60ca9068c49e261bda0ec506bc8627415d1238987fa8ba247d1209ab05d58364c14a60e0b06e588a227d13133118844ba26169608cb06c98294c1d960d0b1144c668c791313b508c34b22656121331188482d2c1e9608cb06c983e4c14a60ecb07458342c72112b0984d582eac1b260a53070582a2c1b96390987ea83394230d310987e183b3423f20acc9704c29846c1310c9047d49826541204009d04c29841c6d2a0987fa826841f4219489e04c3fd458130e7510b886a9c1a4a19a30db385fc240131769021b4ffc614c20ff51c884dfc621920db693f8c28041ae20411050882b4247e30b4b14d88232a5be30dc5021284cc4371209ab02358364c1aa60dd30599872924de30d3105204ebc61f6a13869578c372c19563cf09178cd5c41ba13cf18cb183b0a59e30a0d15b8835c46ae218bd06e8827441ad6099104a88aa424ee30f6b0c0c85c1256e309a505624cdc6140204550cf88128428013571820d8386c1ad608eb04b5872f242e30e7509f74f9c6170a0b3d05b14d9c61b42114c9338c27341f860ecb04d58d0c244e30b9d16884f1c6080209cd06e9822cc14e60e71024c83b0411da0da897d8c408c2fb22db106b58106c1e761e230a14862c25b630d1b075d8788c2c9a18b094d8c364c14a60e3307e9872925d630fc3109885694153a0ac307618bcc41d060d0305d1826ac17560d9305298374c08a61ca49798c27341f860e33069982ccc1b260a5306a9822ac1b96046b056183b0c1a062c309098c2734442215a51c18836b416060ec29518c3aac78620d5305194f0c633ba10dc9618c2c0c68630ba30741836b2706309cd06ce82a741b59203186e6835745ba12fd18b008a5441b76041906758116a67a30ac50252871543ca92dd1846e825b26ba3043b071d834ec1ad608eb07758106c16360aeb0bec8788a75a32c9104a88e94265a30dcd0211835641aa23a5114a8827f45ea20e990c0482fb42c512f51852d8396c12b60d6b05b583bac12d60d1b066d8286c17b6124d0f114a546158a0aa50b0648546158a3b9106a88e9444ca30da5057e4e94614020f3b045d82aec1ad60b6b0775825ac1a360cdb06ed8246c1e821e2304aa82f0412693b9191c882bf435ba2b1091c8c369415893d9187e183acc17660d930729826ac15560ec305618360c1f060ba3048185fb255230d1b05844ca461a3a0dac9148c65f434dd3c918f14810ea59230d71056283cec11760d6b05b58346c1f360e5b058481064088a09989588c36f417221e4d057e4f44616520d989688ca78431b9351186698374c2e5139118b8a8e84252230945053482c94311209e906f98699433453a1184e6874543832221187658372c17960d9305298354c1ba60d3304a9872927fc30dcd04b582bac1ad60eeb079d834ec12da0b5d065e827f26bc30971073887294376929e184b883f0c1d6609b306d982ecc1b260f9305298394c13560d4b05f98232c15560ec305618240c17460ae3077183334164a098905c64ad86139a0e0b05858364c1ca60ecb0555865b41b5929618fc98100262c30ac506d28e1827cc3091505204b98608023c6119308231c1a023e409930c679c77420b669e30c27341c5a103905b38679a70c3040104b88db0417020f8107e88269c1cce37c09dd0c27341f86045d0c2e83b34159a0e8d083c836b41d960dcb06c98294c11560bab0fb082b0a754309cd05ca8365413ca040b05058364c1f260ecb04d9836b4163a09e89f90c273452420a53046583b347c420ec305558394c1766) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29ed84e683f0c1ed2316d1866835544ada049d0ada82f4c1fa6043307c98294c1ca60a0b06a58232c16160ecd05ca85b1c13ba0fdd07e68388c16ee09e505c6823643639256d9c308236416ee16c698b6c5b1c475a3e6d84ba836f417223c6d1d36c27f4215e3ad106a88e94278db049d1714856d408760e3b07e9835ac11d60a5304ed82b6c11960955076682a34221923ad86b7825c4158a0bf902028123c081e23f10a0183b34159a0dd304c682d343f912aad86de82e44166922ad82008273417920fc9052b838b44f9a3f7507b4833e4768208d907ac82b9c13ce322d04b882b142fe20b4b04658364c14a60e3307e9839c414e20bf902028105c377a0be69916c2a5c12ea0dbd05c8885441cfa0a7d1968842bc093a0ee90ec98d3041b6527cd86e2810941c4a0d25086484d0a7b9b09cd07e182ab41d5a0aa307518391c1cce0baf1bf882b141ed236c1024e810143b920e0f0e8a837a2699b040107d08268429360a409866c25e45a9920cd87d08268414812f4d8200827341f8608ad06568368c1b0e3c8c9ea6c4324138d2d4d8200825c4749a0fd10218837c417e209a70793811c41cea32389d26c25c41f86238d048683434150e0d970517833bc12de0ccd073a82d2c55d20d93076586d9c334610c9045b48e36080209cd07e18b234115a0cad04ee8377417ba0da306c382ddc1ade0e751c2a83e8413423c8d9d7482902591b040104b882b146c1a098106c08278417c20afb170482814080a08fb04fd823647a1b0a8507948386414e60e7306c983e4c1d9609b30cd1837a26c1b300d02278373c152e0d771a0682984581b10c9079b4d03614ea10c9079b8236420fd300d84b883f0c73ea0d05058283c141c2e098f053b897d46bea08d90d314d7d621920e3692fac4324741139f5917a8fbd414c210c9069b4fbd608020e75053083e84134228e91fba8290245eb040104e68edd417920fc90573839d46eea2f751fbac432411cd2f75846c823a26eeb0eb31a9a836ca76eb040104e6895d41f4a0465073a857541329257598ba8b02421920bd698bac11d4354e2c0919324b9d61fea0a75133ac9814784a39b50477825bc1e4e0dcf054b835bc1ede0b07077c83c4c31aa33b506c98468c2aaa1cad1c184ced61c660ecb04d58e0c4270e1d490ada4e6d608020971165a82e041f020fd105f88269c1cce0b67078983be4796b103908064b2d61f86213505518391c1b3e0f13105ac3be430ea08ab065583aac1b260a5306a9838cc11960a3308aa4d4d61b260a530719826ac119611a6909ac25c4546a040906c382d1c1e261944951ac100412e209cd07e18eda45aaa044105e4810a414ae0d0102408275c15ce0f13077c8409446aa17f105a583d2c11960d9307c98294c1da60e3304d582b4c1ce60b2b07e9839c414e23755059882dc41b0a0f11078c82cf417462d6906c18260c1361375584b882b1476ab09310704822c4643123558473823645cc12d558200827346caa0fa50232811bc132a0f13077c857526cab09cd07e18a25413ba0ddd05ee8127c16ee0f13077c8e15631aa04011aca881561b260dd30aaa829c412660f9305c58b654148212750e354b65615ca17ae9acac10041da60e3306c58ea5414820ae50588872cc3f5e18f49d4ac25c4122a09b5055a839241c120f1104c685cac1d992895820082734354e2625067b8cf94144a0e25076282f1419f20f7919f485fc416960f4b046586d9c1b260f930529826ac1ce60b2b05358e054179a0d3d0476864c474ca04989c0ac27341b5a0483020e83fb44fca0e8d1f3849f961f860ba306a6841b267cb040104e68f02464ca0dc502128349426622df10dc4826ac1b560bab07d58364c1f260a5307298374c11660a7307058468c1ae6047305388c5941b5a0e15050e83fb4132a0ae51a88829041b520f110210838641cb20fe898b2c1004139a0bcd069e864c478e23a65848a82c441481326584b8827341f8618d5153485fc416960f4b046586d9c1b260f93052983b4c1c660d8b0795826ac1cd60ad3074582cac14d60fd30685839c414e21ca5159282f3419ca0d3d0c98849d4122a0b11071886dd463720a350704822d41d1a0449045882e8c1c860be29592c1004139a0fc306d68120c1c2a0fed04ca82b94148235e102108f9c43b420bb49312c3c4c1df23831081c86f542a693c2584b8827341f860d05024282fec1f8e0e1704c78253c119e08f107788348c1e460ecf053b8113c1e260ef919c28364c13260d8b07658e0c42d720ecd1a6282aac1ca60b0b0a1c8b316232a0dac9a62c3b0c15863e4504e68e5141a7a143904f68242c16160f93072982b4c1ce60433078c839c416220b309ca2c27341b5a0a830f72846527c8b040104e682c0c201a0dad0698834e4232a0e1d070a8290412160b0b07c98394c1ce60433053881084136a0cd5046a83c62670b040107ff8374c14e60df3070582d2c1a5608ab0738829c42ee21439076682b3416b208d9071b82934520a3831054e8272c17960f9306a98274c1716092b04a983ef44a0a09b1049081084136a0b5504ca49416158a1403107c4a4161d860b95054182b541daa0d39078c498160802097105628273456f20bfb07e38385c131e094f046783bc41d9e0a7702278e8241e260ef907d0826841482099305c98254c1b260f9306a9837cc1c160b4b04558234c17160bcb0bb883b3470620b59076182b0c1ca23f7906d682c0c41f30ff904fb4fde6139a0e1d070a83a5416aa09b495bcc100412e209cd169c83a0413020d8104f0837841fc2040906c38391c12020f0107b882bc4168e0b07057d83c4c1df232291f5c8fa2413560dab05d58364c1f260a530545822ac17160dcb1c1882b0c63720dad070e83854278131b98672834f41fa93eb985a583d2c11960d9307c98294c1da60ecb056983a2c16560fd306558e0c41d860ac3119c82cc44f32047107ea826c419ca1358919cc2c0c1a062670969cc100412e22ae91c1c83f44086209a7073382d9c1e4e2639878983be408e2) (ReplayFast.packedGroup 6 0x138698c5cba2c651616c7075b4ba2e2d8e0bb69b45c3e5c1c9e0aef07f78f02a6517270b04828245c171e0e4f05a78c22c7e1609ce9845c3c4c7ce62f729f85c2b14140a16c7049b49c2e78160dc9068b8125c1f2e095705628b82c1c4a0d2516f8868fc1fce0ff906734b82e158a220b1ab98f9cc54170ce705028375a441709791e1e4f02e158a32f307068261c1d4e0d970517824bc19de1fb305a58232c1b260a5304c983b2c1fa60d0b1b7986d9c336a096f067c83be4116e27d3050f4dbce3e663831045b84324143d32f3973982e5c149e0e2f07778adcc61e60e251a1e4c3ce5ee627730b63832da5ee709cd1e4183f0a4ee70ac505028387a56e73e73070f8d5cc62e53d7386998232c33bd3573867c8668c20fe0d250be64c5ce158a0a05065b4f9ce1df23db29739c1004139a3c7307d281194131e0b2f0ae84f1ce6b660ac7051382e9c12f2223d05628f6cc1ece2bb3069285f34334623b295d9c2b1420fe23b385028371a7b670f130be68e0c26b67097107e18df8c160a048502038385c1b1e094f047883bc41a460f23145983c4c1a4a0ecf0864858cc1c6d28b39799833e41df235f507674bcce77a6044f0ce982b1450662233071b825d47866049d022e858cc1d9e08d907ac83a4c14ee0af70857836f417220d511054488ce48663c338cda8242c40660d0a9219c1274706723911d144a0ce17a60fd31019c3e4c14a60d4b0465876324fa70e931cf64ef4e1aaa2d5307678d7d47da619a3076582f2c1b260d5306e98254c61a53ed39afa89d4c23460d9307658f34c19ca24d305ca4f34e139a0dad08ca8934e16160e5302198c34e158a0bf902028343c280609f693a9c264c12a60d9306a98382c17963c8896a9c2d0c67260e37022e88a4c139a11a30e498364c1d960f2b0db382b3477260bcd0a1c82c2c1ca604330555829c415860ec3057a827b4128609b907744ee4e139a1c1506d64ce4e158a0f691d498e0c41d960bcb06c98354c1ba6095313f4827dc28060df906874ea4e45262e75050c8c24a452709cd04c98254c1b260d53070582f2c7a25309384e68468c1b260973076583cac36ce0acd05268b44c7a2714390ad14b44e080209cd07ff8342c16160a53072982dcc17e60433055585dc414e20ac30761833644fd209f70a0182c0c1286112515b083874084209589bf1c8e44080209cd19ee8d60c45460bc907e4810a416f60f17052b834041c5a09d7078983be46ac6045d04738e8a4152e17f105a58232c1b260a53071983f4c14e20e7104b882b144fd23b5505f34ad8e1f860fff079e8258c1a060f389ab1c2b1455460d551bba840941dd20ac307618239c736a0a190bf882d2c11960ccb05658364c14a60e5306a9838cc12e609ab07e983dcc1fe60a7107388f68c1ff20be69ed1c25c41f860fff0681824c412720ba3070483b8c19c60f8905928256419b12aa3854b8e8a45c7922a384b8827341f86394304ee8377417ba0f87045783f34125a0e2305918127c1e260ef90c6a8e70c2b6a11a30e4982f4c1fa6043305198364c1f260a5307298354c1e560af305058352c165608cb058583aac1d9a0acd06ca82e5415860ec3047a8250c15062dbd06b782e347452098917de82ada73870401022e82adc74520d6f102a83b4c1c660d8b17a18a30c14a60fd3068582654122a1cb3093a4a30e12e2098b04658546c1ba92f438200825c4152a0ae504da8290408a204210704829c4131a1fe89ca1cfe0c12f22643078983714084a0d250f614990e31aa17cd0cd18e0c414de0f4707db82b14745208ef0bf888fc41ff2090e9fc1cda0c447a0e25077c85ab41e8e3a29047785fc4354e1b669ac1c27341f86049d1b418920c16f60f87114183d1a6d0709cd07e183c5c115e0a6f1141c3c4c79070ef90c6a8bac42b1924838200827344b7a3369157e82f241f920a570680812041c5a09d705f383c4c627a0a971bba83ba411ce2031021d838ec1ad608eb07dd82c6c13760d7107e18108c527a2675054b85fc4204a1bc505a58232c15860ec306ca8364c14a60e030681828541da609ab07e982e8c14e208e306c183e8c136209bd05c488da416112afd911e81004139a0fc307e6824b41646049f020783c4c2b4a1d1511ee8635415860ec30ada8468c47e20bd306c982b341f260ef307958674415e60a0b06ca82e5411ea094311de82adc513a09c507e28bef415ca0a410558834841b720e3907744bef6080209e50d92837041dd20eb9059c48ef65b7a293d06b74b6f608020ae51f30496f6139a0fc3051c8a2f4195a0fcd07118127c1e260ef90c6a856d417a60a3307c98354c16560eab0e2e4a2f608020ac504e68e4f417920fc90680838b413ae0ef9189e82a5c6eea0ee907fc8239a727b27e9191e4a4f612ea2c3c989ec355412ea2c3d171ec90f411ce3e4119168a8f611b20ae6991ec5ab4447b343d1e1ec635448392c3d9ae8880c2687b0dc51bee490f6080209cd0680838b411ce09e707ac8f9026fbb0d130589810941a4a3d1c99eec2d0c5bb923dd87668635447e12ddd98ee82dec1f0e10c90b63833ea63bb34dd078b822bc75ba0cdd0b6382cda75bb10c9059b841fc581208d909e6825da69bb22ad04bc8a37271bb041b07684a376139a0fc3148e8344c16260dc502128349478ba049d066e8c1747a3a09dd05ee83f741f9a0ab711488a27413260d9305398764c5b2a0b1907888d44278bb385d0d1f8b7c4219220089c2ec43246d820ab6982ec25c4139a0fc3024e833747a3a09dd05ee83f34156e289d04c982e4c08a60d9307c98294c1ba608b307598764c5b2a0b8b0699839c414e20de905d4824c41c120a490f474a27608021c9306f4827a452c20433072982c2c1b2a0b95069086fba7a3b0fc305d186e2413560d9308d14a47631aa29ed1e0e8f9b4581a10c9055b82b142fe223f10202810da783b30cd1cf682adc4039241d88d1856d41b2624c107e948076158a1f19051b81014086e23f10a0183b34159a0dd306c9838cc135611909cf6c33747451)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f978211832ec13760efd0ba1827f2572f0ac5050288e5e19ce049505308b46a6b2f0fff144b8111c08ce31979a4b829d4592d3e97821d838ec1a760d6b047583bac08360b1b05758abaa592f049515f54d25e1ffe0a611af54e25e6a362bea944bc2b141d262d1707038249c175e0a7505628f79c4bd533179a8d8f1ca462f28e91df58a66a5a2f0ac506e68108c5bce0edd021e828f41c7a0b8706d38395c1a9e0f2f057783c7c175a0979075283c94140a0405075b8283c7bce0fb5057e822ec16d636ab07bb823647fe13de7824a8a26a5bcf04951a734d79e2412099306c9835d465ce25cb023a825ba5dcf0f59046c83bdc1aee277108e14cb9e16961fb29173c25c41f86098d0d344d39e1fea38a7165382a843d420ac51cf58f53453d631731c33833745c52150906db823ec1a6e0e37055b833ec116e08e7021d838ec1a760d6b047583bac08360b1b0575829d46a3628e91e8d4e19e6fe210c9045b829d47d4e36090562828141c6e0ab7067d8371c11ce351b1b4d8a3a41e6e3cab184d4c69e1756251a90d3cf2a46a353ea78200827341f4a046505038263c165e0a2d05968e46a594f3d4d1bf88d8245a3538a78562827341f860f691a9383cb413460d8704d382e9c1dde0b1f06ec829d47035352784b88889c1412090505fd83f1c149e08cf06678e824158a0dd9053a8b9ca444f2fc7070683a1c154e0b9707178107c43d63beb053a8f2a25f8f04011f638110412f60b7b046382b1c122e0d97046b8335c14c20ac506ec829d463b93ec7853a8b31c1ff6042705c78393c159e21eb1e548efaa598f349b0f508c6ec14c2040104b88c11c1f020fd105f8839ec1cce0967067c8df041ce20d25046c8374c1fa6043305e38364c14a60e5307658232c161619a3076682e54151a08e515b48c86c555a3c9117144c11e6f0e0ee104838351c43d5378784e683f0c737623fb055682ff41ffa0a0305518391c085a0cf915438355476363781024e8764c3512289c9543c100412e20d71056283dbc5ff6049d1714810ec1c760d6b047582a6c16361e551ffd8dbac513a3dcd02128264c08a60a1906c98294c1ba608b3075982d2c1a660e7106f4828c41d820ba90cff8382417120b4d058482334088a09910b8c4ffee4ff60ac497fdc2b1462c227fb85fc81014151e3bdb070748fee0802097105628afac1b0209e106f082f841fc20409048083c0412f209a50202827ec66f62c891744880a413560bab1a148364c14a60d2507058372c1d9a19a3056a82e5266f70b07193d823641eb20afb077d89cac17220dbd072e8b8a4316a043b073e835ac65a238dc993dcd0a468f6272b1e8682bea68f7049d072e8b8a47fc2043b051d838ec1ad60b6b04758106c13b60e9b023d82c6c15b609bb04aa8ff2273770dfd04a38afaa63773abb165d837f4128e096706d78f2ea75770ee1073d8241c1a8e3cbb974d887aa5977097105308c2ec17e2097515b44c2ee139a0fc304ba8f66c155a0bfd07fe8100c14060aa3072383dbc158a0cf9079282fe4080a23db05478383c147e1d15021f83f7c17be0ddf04ef83b7c15be0f9f06688ef6c6f02049d1714823f408761c0d15ed4ef6e43b6040095edcf7347a220de891edc1004158a0bf9020282a3c1c1e2adb18b08876e1a4a09c507e28526c3bfe26f10b3f4ab6e5c5208fd04e182f0c1b860e3b049d8337c1abe08df0475833ac17fe0adb06ad837fc12aa043904ff8117c1dfe0e3f067f824fc1efe0b3f06bf822fc14fe0ebf07df836fc177e09bf023f8257c157e0cbf073f825fc1e7e0e5f05bf834fc11fe0aff07af83d5411aa0a5f07ba82d7a7b3704011b0d8afac1b02238905834a66e42e21aa706928668c48552e9b9df58da6e1326045306c98294c16960d3305d587ecc75e1349b85e8829ec1ace289b85308afaa61373e29072e8b8a47fc2043b090a8f62a76370d25046c863547cda08f69e8dcf62c1e6d2d1b853a8afaa6a3720cd02004946e26623d729c8dc3ffc57960e95052e83f2c4796042a9b0dc2a1c094e0bef15748ca2a643709c705308df0411b20bc704ba89caa703709cd07e1822b41b460b4f055b8298467b927eb8b638efae6ce2040095f5c3fd46e9533eb856283ffc1bb20ed904db4d7ae219209b692f5c2814166d39eb850282eda53d70ac50502824da43d70a750b634fbae127a0bbd0c904dbae1fea0a750c6a8a27255d70ac5056c876c472d53ceb821d834ec1ad60eeb0575850f251d70ebb04dd835ac11d60f5b07b5838ec74d53b6b8e688788a56d71dbd04fe83bf42fd21ea906b58d5c46395396b8f2a8374413a20a0106b882a44132219c107a04e9ae1aea1db10cf84c9ae1f0616a305614f1ae139a0fff021a87ac417a9386b919583b2c1b960bcb06c98294c1aa60dd306998254c6e5533ab823a823ba47570fc3076684384159935ab87ae833f41afa0f7d04ae879b243570fc306b18258c1ba936ab85008266c1cb60999054c83f0408d13cab868d82c6c09360d6b047583bac1e760e3b080e4fcae14d23d9104f44dcae1bea32a89395c36f417223a6c9595c2e4442a22fd09195c27341f862a31076182b0c1706098306d68240c174609ab05d5811ac1b260a5306a98374c08a62aa89615c3b2c69520dca9215c2734354e28e90db383b34159a11b906c98382c2ccd3bcb8581836b257970e0b068588f2e1b260a530465829d4731525cb85628376443960ac498e5c3d6c759521cb86d28fb2e3aa620cb08514db2e081a09ce9365c10341c3d3acb895088b2a55970a0113b88932a459719f119b8838ec3dba09d09265cb3c456e20f4105488374241970ac506ec8754c3b61374b87ff8c52c16ae0f4f0557827bc123e308b04cf83ffc219216c704db4c52e3d42368b12258f12c6496304b0797836bc6515324b876e82c7c65153c4b84828353c199e270a9225c2c5c1aae0ed713854c12e6f160917072b8335c7815378b85628c22c63162d8b194582814173d3d8b84ba8788a5b170ac5050282a7a4b170d931cc5c38cc1356) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x28eb1ab885804134a2acb04fe88bc415ce3037049e838441a3169018200827341f4a04650532839941c4e0a2f059688efc1b9e0d750bf882d2c1e960acb06c983e4c1aa60d8b0715826ac1d160ff33a00900041f9d740187e183ffc41be0a4d08b08288c43560eb507de83e646a3e0b24a000ceffc15893fff973f8e3fc73fe27ff92ff834da77ff0a0d0ede8d5c4134a0da5077e8fbac13f925ff91df8f8da73ff23bf02008273479fe0bc907e48231c11ce0a971bba8117414c20ee89e7fc91fc585e0f37127fcd1bc4fd538ff84b8827341f860d0d05868365c145e08b70fd98895c169608cb06c98294c1b160ecb157882c0c1b5a091d070e82ad25cff0f691c3f889fc1b2e2a7f91df8b0bc12dd227f820089d7c170225bf123fcb0bc1e4d387f8713828bc55bd307f8200836041dc20a7b06bd83fec1c0e0e87159f88efe158a097506d28e0da6b7f0aa11e5f496fe1ffe0bd1021382a9c1b4e046704b389aba6d7f0fc304a582d2c11560ecd0ab083b0a797f0ac507e183ffc467e0dfd055183a8c1c8e0d4706b383c7c1d3e09d912ef4acfe080209811f1f48cfe687e040d129f833845c7d253f820089ea46bbe098106c38f8fe585e0b06971fc2fec1c2e098f04a78c43c089d323f85bd8241c1f0e26df07834d0fe5fbe090507fd8245c171e0e4f05a78eb7a5fbf0ac507ff8d77c1dc20a7b074382e1c088e09471b574d77e19c22bea92efcab7c122e0b8f05a782b3c4e5e0b4307898eb7a4dbf040d16174eb7e6d9628de956fc9d7c172e0e2f07778107c60ee0f131baf8a37e1df230df824a8a9ba41bf0fc305d18260c3e41375f85a189b2a4ebf040104e68b87c1f4a04650532826b4165e09af0580828b4165a3e5e90afc2a8428613e5f84b882b141ffe0ff513578373c72360b43078983be42fe20b4b07a58332c15960d9307c98394c1aa60e3306c5826ac16a60cb3057983a2c14560f7307f983fe41bf22e7506fb82c3c143209a91c8f8c27c164a0cd91a8f85244169a0f3d07048340c5a3d309f84b883f0c1ffe22e70ab48351417aa0f3d0531838241e120ab8968fc24c41571351f855a82e641d69391f87ff826141d0a0f3d024883f525c3f0ff504e683f0c092a26af1c0f83ab409463a7707b783c4c641d381f993781004158a09cd15d782d0c1e263a6f05e483f2414520e2d054b840942fe2304b077c82d2c1e960acb06c983e4c1aa60e330779826ac15e60a2b053583fcc1ff20df9173a82f9c082e0a1915b18f9bc5ade0db905dc8e5bc1b620f4307e2822e25adf0fc3117382d142431396f87e182c941772098508144f9be1f860ec305618340c20513a6f9e548e25a54df346f1c4b4c9be54ee0f131657896bc1add346f84c98114c12a60d9305298354c169608ab05d582f2c706235ae95d7c8cbc512e0d9f07fa8869c629535af902b83b0a4b5f0ac504e683cb454ee0bf51d5782adc6d5f09d91357ca4f470653aaf9b1782b12555f0dbd05c884ab2455f25cb1ad588cda595f0ac506aa83a94092a0bf50564839d478e609a107d08bd324e5f289704e74ecbe512e0b669597c11d4585d332f87ff8d23a465f0fff06e482d5c512e09d69297cc69c14a6044b072582dd4158a2a2f1b17c37644c5f049505308ca2a545f0ac5047387bfc088632189617c100412e204951727827841bc20fe107f8810241af60e47106b83f0c1df239571c18854e4659e0acd05a58232c1b260a5306c5826ac19560db519a78338c158532cf84e683534669e09ab06d58364c1f260a8b05a5822ac17160ecd076182b0c7ef2277706d64cd3e1f86310905d183d2c11960e8d07c98294c1d160cab0a2e810d25c9f228f07b48963c6b1e0af9022e8913c1f8e08cf1d048afaa489f0fc311c782a8c1cce1875045583aac1b260d5304c9828cc77d615b491c7cb35c094e31770fd94d63e4d1e318e92c7c345c1f2e0ad71aab4c63e1ffe0e9f023383d3c13de24d69347c99dc74ee2897076789ada451f0fff18878bc3c691f0d1707a78a25c1d9d288f850083ffc1a8223d705234bc3e158a2a0b1d8749c3e512e0a6e9d87c3ffc6a1e0e9f0233827bc51d238969a87c99dc512e3a7705b38c9da621f040104b88c83c1fa2043106f882fc41cce26389907cd03c1a2e0f97056b8dada681f0fff100783a7c1e9e09ef1d5b4803e1f863bf7055183a8c699a20b49dfbc8fdc1a9e0aef1d5b48fde67d625f7066783fbc756d25f794fb8d86c6d6d29f784b883f0c14120905058283c14149e0e371e3983be46a36099305c98254c1b260f9306a9822ac13e60bcb1c188f5dc1d85277784e68339419da0e95079a83f527aef0ac504e6837e41ff20d0f121b827da62ef0b4b06c98264c1d963beb0b5c499de512e0a1e9d3bca25c1b3d2a77944b8127a64ef0ac5163b88ecc1ecd2c7787ff82b2440ee3877822b837bc60ef2897070f481de67d627b69fdbc2b14512e09d907db49ede158a0fff175b8b6dc476f099f0502826da5b6f3dd7144b82a7c139e049507fa839d44c1235b2975bca82c158936b782068eada4d6f0f691aeb4eade1cea3cb705648a3a46a353cb7873a8a2dc28c2242b0cec8e0c2516f09cd0719834cc1b260a5307058114c1b9614391c188b312466f3ecb088e84a0408760d3b06b583bac08360aeb1db54f8de080209cd07d281194145e0b2f02378373c08ba0bf50a9c83a52486f326b1de54e0de3aa63cab0f914c0de1aea28eb0ede8f3ac3b821a9505eb82d641fad33d7944b82a7a47af289707a34f75e512e0b9e96ebcae5c1bad35d79e6b8244c1e2621d7073a8d55a43af0fff106b839d4462e092705538369c08ce3ec705b34f35e08ea2cd7946b8cd5c49af3557106b88c5a51af0fff17ab8119a41af0fff182b8111a5eaf355719ab8a25c60ae0b67118b4cd5e15f22d571b2b88c5a5aaf0a610ca24d55e1af60cc7118b4e55e1d960dcb06c98294c16960bab1f444d95e0802097107e8839d414c23cb4912bc2d2c11960d93052983b2c1956196305614c15e512e0b46902bc8eac1585) (ReplayFast.packedGroup 5 0xfa502328241c1a4e68e1053a8857ad1c30979053a8af2c1d2a049d2320503861ffe536105fd8289c1c2e0d1706c78353c1e9e0ccf39b089abcf9420e36b9b0cacbc089d536186e68108c1ffe466107d6811b4087a0a3d05c383e9c1cae0d1f19eb985841f6a0975161782dbac2c37e611d5b82dbafcc30ac5132883cec15760d6b07758246cfa414661850083ffcf8c20b41053d82b1c14ce73212130ca25c1ecd7c61820083ffcc342098106bd8381c088e094704808835c1686606107da825d4567d6061bfd08acbc160d7fa186aa89abc477e22af047d8127415f20dcd05309168415f60b9106de94c843caa33d1068d885441ad60f1d073e8106c65a20ad0a2d0c236414ea342911389268678423aa10cd08d6bac3430fff2b5082d5ce6424ea0b750c29d461bd4ea187ff8c65c133d56a186e693284d54272a1073689c3ad5430dcd05368f75ae5432dd7144b972841f6e7ca1853a898bab943624113578ceaa9943040104e682d0ce6420dc905e483f241e2e0cd704bc9fc8414ea48413c205fc861aea22af054b811d46eea48413b108239c093a128106748fa5c54797321853a8a37aa6430dbd3690835f456557d2184b58346c3c456d2185c8954842c9a0dd0aa90c37341b7a4921057e83f941e3a1c94a490c2e441ba2041b050d835ac16d60cdb06ed8aaba9c430a751adf5d88614020dcd183f947041b920e290494834a41ef60cc7076382c5c092e0f97022b83904e382239704ba8108c17d20d9b05cd835ac11d60beb068d82d6c1d760e1b065d8580413fa0efd1fcb836f41d7a0ee707d18238c1cfa0a1306f382d643caa09d10c1083d441cf20b89050b84bc4128a0b250bce8962c1be571c1961783a5aa3830a0106e693504174a096506b283d941a0e0927059383c5c1f1e092f069782504c5822c2f05e758b0608460d5504ba9b5041f2a0f5b046d835ac11d60d1b07ed83aec1c360cbb0b00827f41dfa3f97075e82ef41f460e7d02098795413a2182107c8827d4085e0a4d056682d2c1b26048b06c5839541b696d419a378cc5a9a830d7124a0824241a12323f04ba89fc447221722a4a0df90417a20ac7069383a9c51bd7e41a3208109c122e0b8f0727893fc4bbe0936a320d09041c1a0aa705cb838bcc48224ff065b589061ed22adea120cfffcc08270412a2089ffc1ed2387eaa20d2104d08208c73c20c239cb0830a6118a55a106477e3cfea420c3da444fd704186cb828bc54fd604185629de041ed2387f113f83fe41fed77818200825c41f866901334082434161a04a706cb833c4124608b70fd982d2c1e9608cb06c983e4c14a60ecb05a983a2c14560fd306d9832ac6bce3f29073882364477e096f1e35823040921668182009aa04170223bf123f5aa06fe02528111df83cdaa5030ac511df835d417ee0a9716158f2a432c612091c35839bc141a09a506d2827e45dce2b6b07878fcac1ded7f01820082b14139a2c2f05e4810a44a5e0997050685fc41e960f930739835d43b7a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x65913948936441dc20de107f0829ec1af60ffb074382e1c088e0947048083dc4092a59110583837644d5e7c6104ba823ec1542045d22d082bec1b7a0b913ec883d641df62151053a82ef414fa0e7d1b5f8cb441b26239106c583b2c215e43e104da5f646f4220f13053a9cc429b237a1107899ba82ab234e212070596461b9a0fff05d2839b41c0e0927078b8363c125e08af065783abc175e0faf056482b141bb27a1105a183c4c081a2b2f26f05ca460802097107ff82f441fa2043104f8839ec198e0427049382a9c1b4e046704b398c44138e7a1107899244408ba0a7502388374c1fa60a3306c98294c1aa609ab046583aac6b5d73119f908d0a49341631185629e84413b2040d3d0883c4c908226af023a83c9a8a237a11078984552b2237a1107898acba9223040d3d085c4461c1a0e87055382e5c149e0e2f07778107c15927a11078981034e6417a1187ff82b24665e288f36f08e1dc1ffe60113a0883a7c1eae359704cf5d046d5427811066382b5c5bad7811a9f08ecbc74ee0ac506ec83fd4f941601187ff8badcdfc2426105335bf86158a0fff29f088edc512e6aa11d97899dc4e5e3fb7053797782a7c30fff19eb8347a87c336290e4a5f786fdc20a96aef0d72841f6d6de186bd8835a9bc30f8f05e781004139a7ce1022082f241f920b7b056383c5c172e09793f70d3284154226af0473811741dd20eb306d982ecc1b260a530729826ac11960aab053a8d6baf9c3040104e69cc84174a) (ReplayFast.packedGroup 3 0x7a11057c8117414ea7a11078983a541c160d0b05858364c14a60e530719826ac11960aab0a308d6ba9fa3097107ff947441412090505fd8101c1f8e0d1705278253c1e9e08cf024a957441ed23a0905648b46aaba30ac53d0882d0c1e266591071b8276415925590a8e8c3ffcdda20e9f04f78247cb2a16ed184e683f0ce2224cd1079683b7413460d8707c38269c174e095705a782c7ccb220ac9053a8c9ba99a30fc33d0883c4cb6a20aa307238399c15920ef90c3a822ac19560eab06c98294c1aa6099307198232c1466351b053a91442b6a3097107e196544121a0d0d05438129c092a7a11078982b24199a0b4b06c98264c14ea3896aca8c25e41592040104b882b14139a0fff3d0882d0c1e26)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x91706cb82e5c14ae0e5705ab8235c19ae049504bc9e844d66208e7022e829d4b08209250a3086da419d16b3185629e8441e26659104ec82b2490820e753ef05b4c608020ac504e683ffccb224fd107d28119414ca0a0704838389c1a4e049704c782e3c145e0e2f059783cbc155e09af06d782c04145a0b2d2e18834dc13b20a7505648f97ab863) (ReplayFast.packedGroup 0 0x3d0881034080209cd07ff9b4c408820dc905e483f2412f60b7b046382b1c1c2e)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 12 ||| neg 32 ||| neg 36 ||| neg 39 ||| pos 42 ||| neg 48 ||| neg 72 ||| neg 92 ||| pos 103 ||| neg 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 12 ||| neg 32 ||| neg 36 ||| neg 39 ||| pos 42 ||| neg 48 ||| neg 72 ||| neg 92 ||| pos 103 ||| neg 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 12 ||| neg 32 ||| neg 36 ||| neg 39 ||| pos 42 ||| neg 48 ||| neg 72 ||| neg 92 ||| pos 103 ||| neg 106)) (b8 : f 8 = false) (b12 : f 12 = true) (b32 : f 32 = true) (b36 : f 36 = true) (b39 : f 39 = true) (b42 : f 42 = false) (b48 : f 48 = true) (b72 : f 72 = true) (b92 : f 92 = true) (b103 : f 103 = false) (b106 : f 106 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 25, 65, 73, 79, 84, 97, 145, 185, 206, 213] := by
    by_contra hno
    have : (pos 8 ||| neg 12 ||| neg 32 ||| neg 36 ||| neg 39 ||| pos 42 ||| neg 48 ||| neg 72 ||| neg 92 ||| pos 103 ||| neg 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 25 ||| 2 ^ 65 ||| 2 ^ 73 ||| 2 ^ 79 ||| 2 ^ 84 ||| 2 ^ 97 ||| 2 ^ 145 ||| 2 ^ 185 ||| 2 ^ 206 ||| 2 ^ 213).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h73 : (2 ^ 73 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h185 : (2 ^ 185 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h25, h65, h73, h79, h84, h97, h145, h185, h206, h213]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 185/2=92 by decide, show 185%2=1 by decide] at ek; simp [b92] at ek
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
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b92 : CertH5.Sinz.extAssign p w 92 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (92 : Nat) = CertH5.slot 27 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (27, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 27 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  exact Packed32Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b12 b32 b36 b39 b42 b48 b72 b92 b103 b106


namespace Packed32Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x7b20ffe83ff42ff80ffa1bfd82ff00ff43bfa01640dfd02fee19fc09fd00fe87bf03bf40dfb0d7e057e80bf439f819fbc09f831fa08fd03d2007e87df60f7c077d0dbe82df00df70ebe06be815f432f812fa017d879f039f40cfa1a7c0da5f053e013e871f418f80b4a047d861f021f4334a007c09a50fdee0fbc07bd0d5286ef02a94177b025201de876f41b780b7bc3378137a00a50f920792806f607241b25059280c907497069202928649412483d7a01258789038940c4a1a240ebdf8289008940d7a1abc0abd015ec3978197a04bd0c5e0612822f70212005e8609410483e7a002587f103cf40e7a1b3c0b3de033c1d3d069e814f064f4127b07e203e286f141788078b8771037140b8a19c409c500e2c3d881d8a06c50d620562f80b107314198a04c4013d0f1ec3188118a0e3d00620fa2e0f44063d03a2868f06d14168b01a20ea2835141478047bc38780a8a0c3d021e0ca28251601441e450722860f01917041e001e869143fb81fba17dd829101f7437ba02440bddfc3888188a03dd02220eee8611608440ddd0022817707e1433bb827703e1403ba07841edd076ec0db835ba0add016e0e6ef066e0dc28137431b811ba00dd82e100e143eba1d840f5dc1b080b0a075d0dae05ae86616035c098500c2875707a17c1ab81d0a06850d42054280a161c840c85024286210157704420cae802143e081e0a070586c102c14060a1d040d05e0504190504828041078141c0b03020d02828140408380b830101014300a0804095d0002c3ff01ff2015d0f2e0bfcfc0ff037f20bf901fc0efc837e605f819f904fc807e07be41df381be06be415f202f81cf9072ec19f009f218f9047c007cf0fbc07bc81de436f00cba0b7980de075e434ba0a5c025dc1af038ba0c5d02bc0cbc825e60178045d0f3c839e019e7c30b810ba005d0fce07ce81e761b9c1a79053c809e071e7063c023c861e410f000f20b9d87ee03ee40f721bb80bb9e039c03b90edc836e076740b730cdc04dc8367403703d7383ae01674333a06b81ab9055cc0570133a1cb9065c025cff00ce0c5c87a741d380172069d87ce03ce40e721b380b39019ce1d380d39029c86a702a743273014e0e4e832740938313bc127002721e39071c044e818e6009c1f1d078e81c706c77058e0d1c828e404703872031d8747034740a3a0c38191df048e008e878741c3808720839800e07f640c3a1a1c0a1dc0438383a0c1d07ec020e86076081c001d0ff685f603fb781f606f6417b203d81dd90bf6c0fd81bb21bed02ec05f6e03ec19d90ef6837b027640bdb0cf604f6807b43dd803b3f07760f6c83b640db00dda1ad986bb02b6405b20aec02ed0e6ce1cec0cd9067681360636401b302760fac863b411d801dbc1eb00eb21b5905ac01ac87db61d580f6d03b68356015670db605b680db43ad832b209598056035b43cb20e580659f02b60d2c8296432d804b2096d805b079b438b20e6c0c59c08b030b20859002c0fcc83e660798066d0dcc869b02e67829b009b407321d980d9902ccc333038da0c6d04cc0236e0198186d043687a603a640d330d4c054c8726419300933f801b06264113200981f19078cc3f581f5a1b19058c03d686eb7018c0e8c8346417580a3203ad876b036b40b5a06181a19e0a1802190cd68706026b41833020c00d68606410303d5b83ab000640d5a1aac17e903f4c1558055a1cad0df405f4f80fa032b4095a18ac0de902f4c33d013d201e904560f74e0ee806e9005687cb03cb40e5b0d96059680cb435d03a5bc15d005d21ce906740274863a608e800e90fb483da034b703b40db482da406d03ad2052d864b024b4025a1e2c0e2df818b035a40ad219681a2d04b4c02d03cd20e6903340d34829a701340516871a4045818d20469861a021a400d21c2c1fa9e0fa80c2d021681ea06ea43b5306d402d4866a41350305b820b000b403521ea80ea90fe6c0d5035520aa9015407e6f81f306f34179a03cc1dcd06e6c0b98339a09cd00e60f66e0ecc1ca90254802a07ca40e530d94059481b3406503a53c1a50359a192904940566804a61e280e290314828a00b370e660666808a4099838520c298633010a4119a00cc1829ff0414001487f241f900f921f4d83d301d34369a0b4c034d0de4e0bc803c90ea68772037240b930ce406a68153432981393c3d901d9206c90d64056480b26094c014d0e648332013270c6404648793401901c9a064d869307d241e9207481b49f05260126871341690189a044d861302134009a1f8c0349c3a901a9205490ca404a4805261e480e4907c681920692781e30292404921c480c490224c3090109200490dc605c6e038c1f890ec68363016341f1303c40dc48663413181713f01c40ec4806343d181d1a098983a206a240d1a1a8c0a8d0146e1c8c0c8d024682a20623405130e4406448223401180913c31103e1a08890044078681c361b0c0b0d01868743034370f8402868643412181e12070986c200434161203081d09f06840284878343210121201098782038341c120608060dc3418141a020d0d040e068282602081c09060481020602782020303400121ff00ff10bf8c0fe037e20bf101f80ef8e0df005f10cf88103027c403e30c060406800343fe81febf85fd01fd437ea0bf403f50f78c1de00de21af105780178873c70efa0678837d40be809e218f1823c003c43ee20f7019f5e09f407710db8807d02dc406e30eb80f7a83bd40de835eb835c015c402e20af41e71017ac39e819ea04f50c7a047af803d07dd41eea07741b7505bac06e81ce21d75033806bae0574197504ba805d079d41ceb033a0d3a829d404e838ebc38e018e20471063a023a801c61fb0187507d881ec06ec705d801d8821d400e83f6a05b1866c026c403620fb41eb1f81ed03ac40d621ab00ab10158c31601e6207310d98059880cc70dda0e9882ed407683b6a0db5816d066d4136a01b41eb5e0e300eb5031881ad06ad4156b015a0e5a830c408603063820c032d4096a18b408b50de8c17a007a21dd106e802e8f86740274403a21ed000b50f9ac1da00da21ad105680e68e0f3407350d9a83340134411a30fa807a886d4416a006a3c16683aa2033506a80e9a865460d34053504a88054079470728032886944326814a2093580940714418a204501851fe01341e35071a818d0214400a30fc807c881e44372017220391c34683b220d9102c80cc88264601901e910348828d06a4782a4008d405221c900c910248c3120112200910f880e1ae0c3404350c1a820d000d43fab03880d8882c4406203a23e0d100fd503ea86f502f54122300880f08838440c203423828400f5404221dd40dd50608c0820302205d50cea04eaf00ea0f6a83b5410203fc20fe181b505f8435aa07e00ad5c37c017c203e10ef006f080b561cd405e104f0807807b87e0cd406e10d70813502b8431ab01700e708338409c011c200e1c11a801aa1f5507aa0fb081d561b540b5501aa83d80755783550155436c20b60195504aac06c002aa1e550eb0072ae06541a5506b081580658414ab00b00f30839840cc034c3e0a600261012a87180318408c30c300430801843f401f4381e806e84174203a01da10e2ac18a81b4205a10cd000d0f0f50075081a84354008aa1855821500154154202a00ca1c09403f2a18a107ca04508028607941b9505ca80e507657f06ca02ca866543e401e42072186c802c8406421d200d210290e1920092100908788038840c430d100510808843840132bc03283d2a0e95034a0610810861a940a95014a860807257064a0410800843f801f8207c1812506254112a00941f15f078a0de081c54178007821dc1837006c54162a03141d15c0b80338209c100e00f6083b0606c00d150d60814502b0780b007304198204c018c10460c322801821f41048a008ae1e140f4103a086d002d040683070a0ea0835040a803283f00a0030a868543c801c82064186900290404821c400c410220e18400841002087e003e040f03050a0ec0866041300042bc3828182a0181020a0c0a8205600141e81074087f901a070d40054083f9405002fca07e586f902f9407ca1de40de5f02f2064086794090013ca01e587b903b94310208800081c3e000e0206e50d72057280b961ce41b010672813902c07863900c043a020d0008e50072c3ec80a02190104800080e1e000e0103008680008043803060002008600410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d0d0f2e8e7242fca0be5048a8545472520a0104e882d041962168904388594c2dc61e929c94c20043e1a1fff0b4089f2468520b230f16825342a4a156d063982fb4585316e304454d0a63e1a16cb0f658278c3bc60a730b19854942a5a161893e4c7c3411321fa9050c825342c661e2d0ef187b2c164539c9840087c343ee608f30a798278c3bc617e306698254c3d961e330b4482c8c2c32092d0fec88d22519309710fc18d6243be21e750b02874342dea17430f2e8f522469308c10a944f526509216890b298794c12a615530b718278c3bc617e305d985e2c2c6608f304e5875142c3217e50591829e43a5a1f7c9424c7c342f6209d10ae887514176616e30469830cc159616190591824b42a5135898f8687e0c3dea2f090e86859d42e861fdd0ad185664152a2a89865c825b4120522898f7a85a1447e12c898f3a8aec42c0a17b10b444a22612e2168504228aec43be12f098f7a829226e1308010530859842d012b099e8485e1266131ea9044282ae27a131f5d0b8282c626a130b0d0f7a8f822721309ed14b84a426129a1eed05744842614560b3a9f04c5c3450c20b0c9b04c7e0c501235a10f868a0245ca21d0d04058738c39e61e0b1df84a0263e1a0b4b0ba585b8c13c60af30a858efc649620a9495f8c7acc2b7133f1906085af247e321f105244f7c6111a0b191f8082cf416ba22f10ae64c7c611620a4890f8c2d4c2ea616e30ef182f4c166609e9054c4cbc6131216309178c210c2d7a1f5d06118740c14c538f1859a85cd417dd30f1859a82a9a41e3088d0a72823943e4a39d093b8c29d43a193b718ab88210c3f6a0875061a4f5c62ae209090a848221c2b2a355094b8c7bb41299317184b887e0c2c0a1e0515d04d9c62f961e7a9338c2bf419453a718b4287a145f4132718b028751244e3082b043d8328a58e309710fc185be43df21d449438c28a41299307184468539411ca0b251ce84dec63dea1df093d8c5dd419453bb184f18264a57630a110f8687e0c2c0a1e750ea285a243d0a15d10ba18797416461619049687df24d631f0d0fc1826742b3a0c949158c78d417460bf49658c56547ca134b18f7185a02496317dd04a64e2c63e1a1f830e86859d42e861fdd0f4285664588215a30f368240a46631f830421823d42dea174305118308c62630b030531484c618021f610eb0859026c6317b30ea2498c612e21f830e7a8818448621ce305c98752c6a21243184b887e0c2d260bf30525859c43ce20cd50444882842d052bd18fff8322c3c961ded05414b74612b608db115049746105617ea9ce8c2e942b9929d185168257263a30a5d04be82c8a7da31f03061e8298a6da30905059149b4629ea1e6e9d68c7cd429ca0c010f9a8ad4279a31df1062985bd42fc608cb0ba14a3462e4a16409868c326c2d3617cb0515826ec167635509da8c539456a324a104528590246a31ce30b494f5462e62168096a8c28ac2d3535518ede8ed042b7939518bc28232416221d5090a8c7cd47ca31d250a724b9463f061e6304b185d0a74a30b670f8e8305a64a308010f8687ffc3b8a0bc50fe28781c2a0e1e270a938205c131e0c2f0f17824bc165e1f2f0457874043d1a0b8d0ba488f844322389098c8cba441801219186008273c5d2328810aed854ac3ec21d6104958590245230bcb0be5822aa59230c710f38821e4196138918bc283364722209ce9048c5c3466220b0c9788c25c43ce216710444821243be1331184b887e0c3dea16f51a88c77c412ea17429c88c30043ec21d610bca8590417960c2b049585f2c1456152b0a9d876ec2bb62c010ede856f418ba1ddd1da08773c4fc22a41058649f863dea16f512d08be842e1923e18600825c42f0a1f830fff8598c3cc609630ab1825142a8a17430b578752c16961ce30b7185a4c2da61f0b054982bcc2ce209cf0af682c7419b21f610eb085e5411c216410eab82f2c1856092b057485f2c1456152b0a9d876ec2bb61dbd0ade87774488208951d90856dc2f121ea90658491862c3a17ed0ae64a1862dea2fa09830c200c2ba92061857a873d45f4309710fc1879d42cea2ba18ef885d0c18a617e304654b6863c220b089ad0c59d42e8525a184b887e0c10160c0b0e7185b8c17261d4b0bb9877c42e86097504f248a86108617f51c104b2863c461ea30ba149286111a08e50a7287e94444120a18f11855d27e4317cb0a9d4bc8629ea3b21192082c32764314f50b8a4ac863be209f50ba148c8612e21d4905a4877c26a4316f50ba14948639c61d4a9c90c210c3b461fa30b1a4848619b217849f10c278c14152e218be5826ea6c4316411310c229429c93a218bc282e142bea15489110c7c942b993c218421853f4114617549210c2d842c81382184aa875543e461f749010c75147f8316850ef84bf061612164104b58ef0614560c2a95e0c2c0c184533c18b8182bb2478317030ae64f7063aba15cc96e0c7e0c39e60af30b798738c2dc609e3040582d2c3be60bd5050185d0c12c616750e864f3063b460c229660c7e0c2be61d4b0b6a8a30639ea17429860c738c101520c185ae857327e8315510ea882a443fc236409da0c223410861d5d0bae8cc027a8315710ad585eac2aa216490fc84a50612ea170c98a0c53d43da921418ede8f906488215bc9720c7644161136418ef28225444820b729520c5c546483080b1120c738c39e53c418bae8308a588308850f54856624883088d0421828f42c7a15cd0aae8308a5f0308050414858624f030c011540828ac185609db1f4085cec2a561fab1cc0c55443aa20b9110c0c24442c813e818446876f42b7a0b5d1d40c28f42b992a818ab885eac12d615510ea885e4449031d1105844e2063cb23d009440c22343c3a1fed0ae64fc06111a08430ede856f416ba1f5d1980c5734187a0c229e80c22143d520a989a80c200412e21fff05a782cbc183e2a009f00c54ac2bb52e018400825c4131e164f1500c5a043be222018f718f00613c61f929600c5e1410860b630fb18308a500316410aed854ac1255) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8ff0b9f873fc2c7e1eff0eef8757c3faa0c5e96aac2f7c2fbe163f062f85cfc3faa0abf0eaf826fc3dfe17bf0e7f829fc11fe097f0bbf875fa58ab15710bc287e0c10860b890b48824c414920b530b7182d2c2e860aa30611826ec2f7617cb0a95875ac2ad60b090b62823143b113e958b3c829e42cad36958fff8b25439c62a958b6987c2c5a0a15ed0b744b25612e21f0d040982e4c3c161df104a685a44126215a50bd483282762b172105744ac562bea163d189848c56129a15ed168ac782c39c61f0a928ac30142ba21d45043888456107217390b6c4b8563d2636158b7182aca4c2b09130419832cc2c220805040c8d7942bd216d90be98278c3e653015840282062402b17cd0f9c858e25fcb2e650a924df963b0a0c2293f2c23e42f093be58b3a8ffe43be133e58f148d79411d20b390b6c4d7963e1a1e29061c85f342dd131e584b887c342fa21e750f8485f942a4a1e2d0fe68260a45cb080104b8877442ba216810498877c251cb1f0d164285ba241cb17350a774fd9639c616e30ee9830cc2bd2081895b2c5cd42a8d33658ae8877c246cb09710fc18cc443cea16750ef885d0c130a093105244f996788a0c229732c54b43f9a16e89332c59d416453a6586008210c3d42294510824f1962db609bb12204d1962e6a0bd69232c5cd42d6d38658b9a85fda50cb08010f8685b2473493fa584468795412aa08ad0fe887bf2574b0843045185c8c3ca93da58abe82814164535a58b0585f8c3f6539a5840087c34159208e905b34fa96111a09bb0edd85f2c14560c9b04ed8e092454b3b251600876f42a761d3b059d85f2c10560a2b05e58566c3f36169b18924ec9613761dbb05dd85f2c14561e2b064d85e6c18560b9b1892c2b944c09212584dd828542f96179a9b12c308c2b9a3f590edd4a896111a153b059d85f2c145616db0b4d8e0962b9a0ba50eb24c096480a0a149012c5f2c17953fc58b8c877a25f8b0c7b0baa828ac2ab53bc58b208af163d420aa105cc48f1610861ce70b4b85e5c142e2cb10aca8326c2d3617cb0515826ec16762c010ade876f42c7a3c409e62c2dd43b112cc58be585b6c61a124c584468210c173a179d05b78b2c42b2a169b108487af2768b33850f348cd163bd2179891a2c326c2f9616db04dd8b00461a139458b2a87622528b0a1b0b0d820ac145615bb041d891124c8b22710e9d4e9161056087a9522c5d0c194616f513b84f11616122c458bdd854ac2ad52445857687c0c184528458fff8287c15ae1f1d05d74be163eba0c229bc2c58f42d7927858afa8fb42770b39d10fb24ae16107a0a9499c2c223417960c2b049585f2c1456152b0a9d876ec2bb62c0119f84ba1610021d410aa0858e2750b1df10e7182e4a650b1fff0a92825743bc92c859682827b4129924858f2e87814143128858aeb8dc14560920858b9a87e5a7e0b17350e8f4bc162e6a16ae9b82c9fe4196d27058bbb820a4146d2b058b3b8abe43d52088e9e82ce41410852d058f8685ba43f5a08e89c82c768c3f460c349882c53e42f092105860082a843d420c589b02c74944c0b0c010eb2828542f4a1ec10b204f016680a16409602c5f2c2db534058f8882852480b1dbd1c02c7e6c500b082b0e9d4c0163dea1d0c9002c7d7419453ff984c285d0a5ff316d7041487bda4ff315d70414877da57f3170d19fccf88413a523f9986085c327bf3088d0421873f429fa33009cfcc738c106529f98bbe830e263f30a2b0edd487e610861fa30ed1824d26df315710eaa8cbc43ca92af98f8687e0c2f7a1fbd043e859dc111e1df7065b822142f7208050b5c830e43d661ce306594ade617261df099bcc25c43f061ee304f187e4c2e961df10ba183014150a3fb89f3cc55c4108617b5043a8795274f315330acc4a9e610021681170082b8c15ea31f10b7182d4a70f3097105c98754c5e121df09fdcc538c3dc61ce304f1876cc2e96223899dcc2ab4155123b9860087b6c2bb6082b0a958286c12562eb90b20486e611ba15189f5ccb54416752eb98600821643b4217989d5cc216410560a1a995cc76a411d122b98b6c830e279731ce30ed94b2e639c614e29a5cc302c2dc60aca9c5cc32cc3b16177d0f1c482e62e863f3992908202a5e731e39065982acc39c616e30ea582ecc44713d398f54822146271353984468246416320aad06544c4e6100a082904748b8e62da609d30e718278c3a9617b3111ccb9443a893c398fff8e0e413ae0b1d0bab4e0e63ffe171d044e821ba407308010f86874343dea16f518b88e7643cba0b230b0c85f943c5a0ac10a924e76612e21f0d0fc185d0c1696174b046585b8c13c617e3060987b8c2a160c530ef885a245ab2165d17ac8253241b32c010ede4fd66145609da97acc27444eb137598be58756a4eb308010b40856943f5215b105d8832825ab308010f86858642fca0ac10a968549242b3080104b887c343f0614e304098324c17261d530569824cc39e61e0b0b858212c3a9615cb16f48302c2c1616e30bf18594c1866177305c582b2c3f663419118c877c42c0a16891f8c85d0c2dea1e850fee8568c3a8a0a950acc859b411421d3904a6821a42d02165d1dd44fc663e1a1e5d0b0c85f9416461fd90a9687df2463308010f8687e0c3dea16851784888642e861e050f2e858642fca0ac10a9685a043e423608910cc7c343fba33e90ad14d06612e21f0d0fc1859d43cea3a71198885d0c3be21fdd0ad18bc2467d30a950acc82b5455112de984b887e0c6a1222e90a7a874342cea1e751d3885d0c3be21fdd0ad1823545e1122e98400825c43f0621a91c5887bd42dea33110ef885d0c62e21e5d1dd485a0413523d6899b4c7ee4110a1d449eb4cdc2444d217730fb9823cc29e616e304f18778c2fc60bb30bc58254c3d961e331644489a63e1a17e505f28d0a4122a0b230650878b42b6215250b44829cc13c61e529dd4c2004185216190b19878cc3bc617e304a9853cc2d120cc10bf2486a6100209710fc18a3242d0a1f850422822143d0a3a710ef88780c2e86) (ReplayFast.packedGroup 6 0xb930ac98c28a7b470c050f3a820442d1125a399918200273470c01045582fac29c215c10b8c4ba8e2f961daa9b51c5c6412a23aa38bf5820ac175532a38b6c820e245470a4b0aa58738c2fc614e305c98764c61471e711172859c27e471ce30b694bc8e100216930fa985b4c3ce233238574873a4118224229691c20043a96174b04658738c13c617e30b4987d4c2da61ee30629879c42ce20ae90e748230445ca242384ac874a270472f1105864a08e14963ec30f254808e2ffa14f50f5285b526f87088d042182e742f3a1ebc99e1c2f2c1856092b0be5828ac2a56153b0edd8576c7e0121c38b3a8d4827d871ce304f18282c2e1a0b0d1561c79d42cea22c384b887e0c17261d4b15904930e3f061e0b0a858738c13c6080b0ba58cd0a6e871ce304f18752c141633438b8682c342cea28c096a1c5c3440c20b0c92a1c7a0c29c61ce305254c50e18021561147e4f90e180208430b1e89104184616db0aed8228c2e4617cb0a958796c125639750b204c10e12e21f830f058542c39c609e3040587e4c2e9623838b8682c343cea167515904960e3ffa1e829cc1c5cd42cdd29838600855c42f0a088d042185fd4190608e318fe82f2c3f960c2b0b15824ac2f96082b0515878ac2a5608ab0eb58796c3eb6153b065d829ac39d60a1b05ad82b6c12f6096b0af5876ec2cb615db12208c4142b7a39350b6282d14118a0b791da28538413821dc10f608314418b208590e76853b43bd217830fae88bc418463d3505f8876243bea16b1062a878d263fb178504d7831bc139e0c170bd78763c160e0b270ed785d24166a15af187e853e42ead28fd8bb08590261fb15690b3c884344efa27e5047b49df6180217850421899b4753a0995160e8acf43c52154506228591412b23f1d0f1b87d7418460aa30ec2885d42c821e4104e087b0450fa1ce3175e4a1f610021f830a7185ccc3d66084b0ea585a042c06174305be8ecf42d9609e30b59830e43c7216d90ad8876a42b712ebd8400825c43f060ccb1d9e85d0c2e9608cb04f185f8c3dc60c530b408e7542ba21df1101a829d43fea2c549d9ec59d44ba92b3d84008300412e217850f8687e0c10862c1d0f148b57439c609130b69820cc19660b73168685ba43f9a20dd0f1b87d74513a0c2305518761442ea16410f2088b743f0a0a05060285d0c1696174b046585b8c13c617e305a987b8c18a616810ef8874842e420a490b0887fd42fc922dd84008d79461ba160f0ed482ce47f721680986ec2de42f0920dd84008c0545f0215e90508830442fa6261504f1876a469612d5d8f8687e0c10861dd30b998752c2bd22e511ece85b8c3da60bb30b7485f345f3a174305518308c3eba1e3704028c0543a8a339d05194be762cea0a050591875142d96339d99f28278c2d653d9d8fc18210c18660acb180a878dc3eba0c23055185d0c2cea0a0512ea4ea762b5a3f1d144e878dc100a0829168285b4c7eca1ed2944ec5e14111a2b1d04214fc762f0a088d0421825643c6e2b1d85ae87d742b9a0c230b6d87b6c13b61d850be5820ac14560b790a9d873ac143615eb0ade8e4d418a21e69062c4b0763e1a1fff04a68782c1216150b0e858738c2dc609e30bf18244c2d2616d3043982dcc10161f0b066582d4c3f26174b05f1857b45ca208011fb68b4342dd208290b14854942d021d210b9088d9410e217e50ae8858427edb17850fc18210c2c8a09590f1b87d7418460aa30ec282c0c2e8616750e8682c8c46621e7d0f3d8ab542f05266d860085e143e1a088d0fc1826ec2b760bbb0bdd85f2c10561e2b0a95875ac3cb6153b065d873ac14361deb0ab5856f43d2a16c505a28231416f221050b07859043c8215c104e0877043d820c51062c821642d521e690e76877a42b5a17030bf485e0c3cfa3e8d0aa2831142c8a3a4d0e718244c2da60cb304058332c645a094d0a858278c3f26174b193a87434164635209916c20042ae21f0d0fc1878a414be1ce90f1c87f342b6215d10f2f85844406a179f053a87fd464ea1f5f04aa876242f261f930a6f82c242dc609e3056f82e2413661ee30aef8be842b721681061f85a8c3a7e175f065f85ffc3d7e1dff0edf857fc13fe16ff0a7f87dfc16fe157f0f3f821fc2b7e16bf045f824fc5aaa1edf0e6f87e7c16423cd49d26c20043e1a14e305c987acc3c16084b0b408c9d4129a0b310f14856e42c0616f50e868302c141616e304f18544c1566177304e9878e439d215d10fe6881d27d1b09710f868b43439c60b930b998782c3a96327504a68b9443c5208e90f698274c2ba616e304f18778c156617b305058564c4a2a37b10e864b4363ffe16d30f85823a415d21e290af64843610020c0104b885e14111a17f50b1e82cf441ea09bb0add82eec636a17cb0415878ac3b9a08ad05ae855743cb61f5b050d877ac3c6e1de905a2823e416f20959187a823dc2c1e16410402820a43c8239750fba85c246d2a16810f718fee413c60c850fc9877c261eb2bc50600483d61802084312208308c2db608a30b9185f2c3cb639750b2087a8415423fb49cbac300413821dc10baa485d6180209a11d324b9d6111a084304568557454eb2bc10bc14c9d612e21571053a879d43b121df11c3ac2e2416112875860082584484120758b0885f927f6b17850421858f448820c230f6d8276c3eba082b05158286c2bd61de905a282e62636b088d04dd876ec2f960a2b0a9d8276c750215bc995acc7e4580122b58bca884c417960c2b049585f2c1456152b0a9d876ec2bb63e409b9ac22b42b9927358e7c85e12766b32350a9d85f2c179621309e9ac55c4161222a113c282152726b0c010bc28210c3d420aa1108287e643b0a2f850ef44a8d65fca1f0c991ac5e5442620c2b0495828ac2a561dbb0aed8b0047c81203584b887e0c10160ccb0e8685bd43dea1df1062985f8c1196174312eac2df4164539d5840087c342d2616d30659821c43c7217210be6873a255ab17cb065d4cb562d2209311c3c4f35612be0c7f0b3f825fc2f7e1d7f04df85dfc157e))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2e3b8bc287c343f0616c505bc853e411f22ddb0b2685ef43f7a087d0aeb877dc111e37090a7182b8c39c616e30659826cc18721d690b5c4b76e10021f0d17288fee43a960b4b04658738c2dc617e30b498294c10660cb30ec582d4c18a6375b056482724131a29f905734836e2a76202511354bd6e174216409badc200412e21f0d1b848795c2cae225b053882cc42a6216810ef8825043a823da3179c8e2e43eae0c2d12798586418ad225b8400825c413621dd10ae885a043be21e2117844816e3e8e370905634be6e2f0a2e9b05bd87d1c3cce1d6717288fee43a9608cb0e7185f8c2d260c53047c8c28c178d2e9b8f8687e0c7bd6164d0bde87ef410fa0a470b46876343b3e391b0b4987a4c39c616e30a7182e4c3d660ab30bc282de411f2088f0efb87ae445ca0a389c8dc5e142ce21e710a7c823e42bae1df7120d825c42f0a0b7904478f06e2ce215d10a98877c2483708010fff82e4c3f261ce304f185b4c3e1624330f71857b411823b150b404f7ae5ca22e391fdc8752c169608cb0e7185b8c2fc616930419854cc18a638eb0e70853ec3a8e1785047c8c28c17f538eb8400825c450d616e10f708301c3d0e1547055a8d5ac66d7153b0be582f2c4262226a9ab5c210c2b7a1dbd0eee831741332234b0afd87bec2c7a1f5d05ae8c9ae636a0c229135c54ec167617cb0515891ae2db6169b17654a1ae2f0a16c51dd582c5c163e08f9185185bda77572aab0fcb8b6aa67570c010ed58326c5b952dab8400825c42f0a30a30b38879c42fee1579054782cc42a622e630b404aaae2f0a088d0421853e411f20ab514328c72c52560bcb0fe5830ac125622730be5820ac1456152b0a9d832ec12761dbb0aed8c0ac2b79292b84468210c4f96213117658326c2d361e9b0be5828ac3c561e3b04dd82cec3d7615bd0ede8c0ae7bf224410bc18768c2eda153c93e5c5b6c2f962bcb8ed58326c42620c0116e5c539411ca08a50b2082e842aa131cb985182dda4397213117654fb2e3a6216709765ced44180136cb857a827524d970a2b04b58d58a5597153b0be5859ac6ac53ccb951a85f9259971ea90b4c4d32e5f420a1104ca85f9477522a349065c223413761dbb0be5828ac2a7609db1ee0876f24697080104b882b843dc20a1892a5c7c343a96174b0e718278c2da6150b1d8582ba42dd215fb0ad48a1c24497080716388ec2c13c617b29225c28a42dd1384b8a9d82cec2f960a2b05e585a6c6f172131165849e2e1002097105258552c39c617e30a7182e4c3b261df10f38859c4431709d11ea84fa2e3f0617430ea58738c3b160a4b047e8260a451716e905148a22a5917150d0f41823d413fa0a629445c20043e1a16e90574830a42b5209a910054ec2e3dc609d30a8585ba414522ff29685c58f454e617cb0a9d856f451021edb04ed820ac14560a1b0af5877a47fe5320b850889212441708010f8685ba415d20c29051482ea43b52200b9359825327fe7163d0bcc4bfce3e1a33b304a649fce3cb637590f1a4afce2dea15a299f9c25342e86150b04f185d2a6be71f0d04058fccc141529f384b88202c2c161ce30bf182e4c3f6632710ef84abce12e21f830624826144172150c9a79c5d74194524f38b88875443b561fab0be5854ac2db609bb0b9d8edce58023a7295b9c7c3415d233b30f368950a5ae715110ec8859024ae7166b1f90825ac2ad60a2b0a958276c2f763a729339c5eec6aa13a7394408d54254e709eb060d8cd1244e70bcb049585f2c2a56153b0aed8a2043b7930738f8685b4c2ba61ce30ef18782c129639e304a64cece6566080091d9c20043e1a16930b698bc8c466616710f3885ba4129a1721046089ace3a1616810bf182f8a656716e90574830a42f5216809a59c7c343c9e1f4f1638876cc2f663f338e718278c3c1609d30f25825346a660ae89199c7c3414962f231a99c79b43d0525338f8687ffc46292933857185b8c2a6521339771822327c67097105c98ff044c671f830ea58572c2b4617429119c25c43f0615f9040c820da48671fff154a4e0ce2b360b9b0be5878ac2a760bbb106c4df4e2cf2097905eb4ef4e6a42150c95e9c3004178217c1049c4f74e3de615f30fca827524ba70ae518124e74e3da21e7094e9c5a4c2b261ce30ef18782c2ba628e49369c3004596209a10eb24cb4e15ca0a149169c7c442c813cd38e718afc259a73c010a854d34e2ce223510f594e34e2f0a16c50f6282314135e08dd13a94dd4e3ef208f693a9c5e1411ee09af0fbc85de47aa70c010b8882e543b7a1d3b059d85cec10560a2b0a9585fac19561fab1bb1825443aa20b2905508538268a70b1912f1876f270a71e0b10718542a60a70c3118894814e1802088d061285894179e08dd19094ae4e2ae208430b8882e543b7a153b0e9d85f2c1056166b0fcd8d58c2f6a0c750b0a49a4e12a23a938b9d854ac3f55329386008223410860c250b12858bc155e0c2305ca85c4442493f13860082234184a1625050a4ec4e1802157104218a1d462c61dc10f0a828542f6a0ae49489c2eac3aa1311384488f31242270b950b88858525c271711058c4d84e16322c01171082faa542736710a9d4c84e172a22138b888c09278271d3b12e88546268271d75057e8bf144ce128138eba899c260270c2305ae8de127fc708dd0aca876f26fc709710a7a87bd45cc62c9099f1c25c43ce2167104e885e243be125e392e8874ea73c71f0d0fc185ef43f7a16829f71c22242fa12ee38ae68db8e2db609db0be5828ac2a761dbb1600826f259c71d310ef84d38e3e1a152f06578253251c714e30f718838e39c609e30fc98cd8a6ec71711046e85c6276c71711046e8da8a66c7169304058f58e7046170c96b1c77a410b135638ab885e143e9208c905844c58e180216411148853825cc709d10ef84d98e3cb209590beb4e98e180208ab18318e68a44c7088d054e8573468c72c05061d4918e13a23863859885a0250c72fa310314c18e3d8214e09031c256410522d0497d1c5b4c2ba61ce30ef18538c6747) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbe3185148ebe174215110b204b6be111a0bcb049585f2c2a56153b0aed857342c3a1d5d0ede49abe12e21e7118518fb8a655f09710fc185d0c2aea09a3054487512715f09710fc185b4c3da609d30ae98738c2dc609e30ef18752c2fe617b305058252c13061e8304be85d0c3d4609a30a8687514151215749d17c983c10012a2f99fc82c32645f1ce304f182e4c3a960a0b16a7490be605e09709c17c2cc469a627ce9817c2e4c2be633cf0ef84bf3e2ba23bce9be7c2de4111d27cf859887ae2779f3a970f384af3e1112157499e7c74c46d9523cf8ea58f73e141621ce96e7c782c2a161ce304f18202c639f174b10e7c5c34161a09710fc1873d415ea35109567c20ac12b532cf846e876f4700a21129667c25c419120a890b0c4e33e3aa20a2105d5820ac16553f4f84148c0525e9f08dd0b888ae4c4d261dbc95a7c22145995334f84b887e0c5ca2238296a7cb9444121354f84b88538c3dc61ce304f18202c3f26170d1b27c2c344c9f1e751bd84e93e12e21f8304da856d412193c4f99f18df8c4d61344f84b887e0c15f216f90f7c827e42bf20a0704138289c2bce168f05278793c129e1f4f046785dc429e209430aa18f3dc1772178515878fc3c2d9e08e3066c8f23a451f1f950b6a4f23e3b1e159511878ec3c534e0b350427884c442a13f0f8ab18b3dc3a8a3cb90f054ec3e598a0c9a9587cb03c5a1e28f69187c24ac7c0228d69687c558c3a8a1db30bd98738c13c61e0b04e98792c69ee28e49307c59c43ce21721046085a02441f08dd15c98f54a581f1735059a85b3c2f0a1f0d05bc823e43fee1d771e938d21c2da61ed30e7185b8c3d661e0b042582acc171626f70646878a42c0608390ad887ae24def1f0d04a685df417522537051c4f3de61ee178e967bce4243e1934f78f868d2cc125a0982947bca69c2d9d30f78bc287ffc177239370b9a85b3c16f208f90ffb875dc166a3d27125b875142c1a1e0d05068fedc39c609130b69832cc10e60b730f8585a2c690e35e50af6890cc40c616290b088257479953fb78f868744c12661eb30f39873cc1316084b175b82ea4157216b90598821b42cda16990ac882a525d6f08010fff8580c2d721eb90b9087aa43b4a159115c24d2de6e4e1f0c925bc76cc176617b30e7185b8c13c61eb3055982e2c13a635e50bbe8d21c14720c3905b4894de2b620ab89c9bca69c2d9e15630ea2876cc176617b30e7185b8c13c614e30f0587c4c1566099304e9880dc51c928378ea28d6942e192037840087c342ce21e71046085a042fa217211af28a4227baf1f0d051485ba4179a08189cebc95cc53af32d718ebc76ac3f5617cb0a9585b6c1376173b1aa84ab5e5b421640996bc30042ae235631ca8875442aa22d7305844a35e17960c2b0be5828ac2a761dbb1aa849d5e132a14f504864ad5e54ae35630b35825ac2ad617cb0515854ac2a7609db0bdd8fc027caf1dcd04d687f244865265793438b2e42d252a57909889e0264af0c010446854ec167617cb051582f2c672d28578ecf8fee45ca21d4b04658738c2fc6169306298b6aa672f16db0b4d8539411ca0b250b92857343f4a164098cbc7c343d522ccb0ed68b4326d2f175d1e6049a5e2d5a0ca89d4bcb85414712a978446856f43b7a176d1b9a4b25e3e1a08291e9c890cc2bd20bcd180a4825e2f0a1fff160b87a7c108e08670f4b82d3c165e171f0acf8b9447f721d4b04658738c2fc6169306298a85c11f230a30afb4a85e2f0a1fff0a7c8dc2413ad2c178bc287c343ffe2c670f268781c2a0e1e270a9385a3c131e0c2f0f1787cbc3d1a0b8d0b578b9445c720ab50ea582d2c3e9608cb0e7185b8c3bc617e30b49820cc3e1615330fe98314c2bda31050eab8999c18c220db0b6282de411f215bd0ede8303c3bba0c5d10b3828dc4e0a08190a7487aa42bd121678bf489e0413d22ccb0adb4999e12e2178505bc823e4181e36870bbb4b19e12e217850fc18db1c15f209f90afc8201c140e082705138579c149e1e4f0fa785b3c156a3c270a7c8255c534f17850f8682de411f21ff70ebb8f49c764e16930f498564c39c616e30ef187acc3c160ab30ae98d794690e094d1b93c2eb43f5a16b89d93c20043ce216710ee88e18a7a4f1f0d0a7182b8c17c61ce30b7185f8c2da60cb304d98742c6bca094d05d482ba4175a16b89e13c5e1418c220db0b6282de429f208f90ade876f43fee09570ebb8777418ba37090a7182b8c39c616e30419854cc59961eb713c0820dc105222329b63c5e143e1a1f831c83831343d3a099d0ece8761c2f0e1da70bd38553c3fde0a8d0ac682a7c5f0e16c505bc853e411f20b0f0b6b87bdc788e37090a7182b8c39c616e30419854cc59960c7713c085cdc5ff208189e23cbe8c660e26870b9b8538c39c62d0d13c087aa418ed2f8784b885e1418c231050b6b82de411f20b0f0f7b8be8c4d0e14e30f718738c13c616930fc98da1e78361e709343c7ffc690e15ed0f8582a2c39c61de319d14d21e10020ae90b74876a4610f16290b404821e10660c330e7185b8c29c60b930f498c28a660f1fff17fc85ba4103215ed1614830ca720f080104b88c81c2ea21f5105338b9443a961ce30b49829c2640f2f9b06308faec3a8e15470f6782c7c3ace1f970ecf8b9447f721d4b05a58232c39c616e30bf185a4c10660b530a998314c5ef61f3505f78dc2417ae080104b885e142ef21d790bfb82a3c3e620a710ee8857442d021df10f1082bd414912f7b8bc28836c2b7a1dbd0eee831742d8a357b1b8482f5a6af72c7b05e5830ac125633c30be5828ac2a5616b70ed582bac3b7615db1edd8910412ed2c7b923d85f2c6755247b8b6d826ec5d963f01122085a6c133616b704bb828ac2a5617ab0f758f6ee3aa215510ff082a442c3215990fe485aa43dd13ebb855a8b2ec3d0e0b17048f8fee42f0a14f91b8482b5a5977080104b88d4ec39c216e10f7082dec180e0a47106d8b9443a960b4b0e7185b8c106615331ab54d4ee2f0a2e3b0ef38333c7f72213b8a7c8dc242aad) (ReplayFast.packedGroup 6 0x64610ef885c2416120c010bc88554412a243210f60877a477896461844687e0c10860b930fc98314c39c609e30bf185a4c2da60cb30f7187ccc11963b2727a08cf942e861d3512998288c2b5a0c230ae682c0c39fa1782aed0d368481420bb6a6d0c25c43f061ea91e9c99504e1420c0d0f069ba8411d216d3171c8738c180a0a052f205ba8610021f0d0f14858a44a660bad0ed699284180a0a050bec857647c6634b70e71826cc2d2616e3043882b8c70c564a184008fee43a8a16810ed982cc479a570a1b9809a804180a2e3ea050c2234dc424f412890854ec3a7617cb04158566c2db61e7b043d90c843c6e313910319d1028643157104219c48418460b030b1e82b9414c609950afa826bc16120b7519675c486af025c40a890c76f42b7a163d051e889bcb8816e2184b8855c42da62fa3171c8738c181a0c05040282e4c3be21e3705c4854c4a50269c0ae10c25c42ae216ed282082e0c2db61edb04ed85f2c10560a2b0ed587eec2ed6096b32a082edc9e8216d304e98574c5f461ce304f18778c17261d4b05058564c5ca252c10f4a83034c3824f812420878dc180a1df105c4854c4d3830b0913778744415220950b0e0c25c42ae21f83042182a14190a17430ef88288c2e1215d1061182c2410e215f5386054b0612e215710fc198304150a0c850ba1877c412ea17090ae88743416120871047a9c3062f221e310aa4583069f0248410f1b83014140a7b40a7a0c7c342dd20ae91a43878a4c0817b418fc18210c2da609d30e718278c3a9622c3050585d0c3a1a0aa3053a880141845654184b887e0c110a1ea91e9c9210415d20c05050285b4c39c65e4185c98774c12661eb30ea5877c413d217430a9885a642d4615b8b920c328c748a0abab120c7d74db0142418f4a8d544b883099504d75b106461e29d6a620c773475017441929985aa43b9a3a8115395e106180215c10f6085c6290832e391fdc8d21aa083246104465810617c60ba90bf18742c12996f819ff98308a9f030805171c8882aaf031d750a7e8d3ca8f0315190488832a2b7030b09158a8308a970316e305795ce06172a265f1d9f58e065ca243818fc185c3443860b0cb6c0c5e143f060a230b828a912cb03088d0456832b47cf15981846e85c4468a549818f9985acc457151818600825c43fc20a1104a8877c415420b890fc855a06148a1e451728858641696254b0b7182da474f152818ed587eac2f96152b0b6d85cec7d014c81b44082f2c125617cb0a95854ec2bb63e80b440ce604180148818ea8855443fc20a9117c0820cc39c61d4b172888562ee030c010ab8857843bc21e50bd80cd4246a9e6b0184058a8fc141573018522879145ca23fb90ea58232c39c617e30b499540618a630a2b280c77442d0145018415823aaf2031f0d04028c4e4fc022e390ad488a2c2f9a094cbf00cf4e4105208050b6c875141872361505d95180610021e711231859c2d403080132008738c2e2616930b69876cc3ce208e90ea285f64118217d0b200c25c4172617330f59877c42a623309056c8be8c407e15d904744bffe195a17549bffc542c3c9623fe9dffcb3fc3aa12bff94118c10c47ff2cf704c14f7fe3e6a3aff1affc55c459fe33ab0ea8855442f961d110ec88ffba6dff0c2b195a8cf0a75ff16c50bc24abfe180208e5107882e8450012cff8ed585eac2f960a2b05e5891aa61ff0c0117e0855c27eff0c01044683094144a17649dbfcc5fc1496094b0aa58738c3bc617e30a718574c3b26296e98bfc5e143e1a09830496875f42dd216e7170f8c9fe2af209e6913fc2374437d3c7f9ab18754258ff1f0d0fc18782c3a9635de943fc5d743a0a3412903fc7e0c29c61ee30e718278c3b660bf304058292c2e9609830f41825f42e8632af0f5185432437f17110e8c8ea8c3aa136bf8a858b3dc76153abf8f058738c476532bf84f68c9ba457f1e2319574f2fe2b821640965fc25c4579e1e70925fc278c3be538bf8ed587eac2f96152b0b6d826ec2e763b5f1aa84ecfe51ae31431c9f85f2c3b56153b196b8b1146aa1393f8b35826ec65ae3a931aa84f8fe73be0970971fc75147f721db30bd98a8fe39c609e305c98264c61452c3f8f86832342bfa3e8a9c1fc55f45bbd283f8bc285d747add203f84428a37a7fbf169317efc738c3de615f30fca87b5257bf154b1eef85f8c3b253ddf9f6589e2a5bbf1d7d1aefc5d0c2bfa094c9cefc292c7dbe1ce30b028ade27dbf1e4b1d6f8278c169236309d6fc25c414961e4b0e718278c172617b311908808271bf0c2105544a37e3a8a3fb90bd98eec4764d2f5f86008768415421ee89dafc2234103a365e99afcb004653e0bbb05f4878ac3bd5255f8b6d826ec5802315f8446826f43b7a1d6d1b2fc24742b99265f8b6d8276c2bb617cb0515854ac3b56096b04958c50c65ad285f967787644513d205f84468210c3b320b91144f8ca7c3b7a359f0e8c8ac243e5a36249acfc2fac2fd6081b0be5820ac2a560bcb0b358566c17560c5b1d898cb5a653f178506628d84a793f1785148f82e44513e389f8f62826f2513f0c010a9d874ec2e7617cb0415854ac1796166b0acd87e6c3f561641196b82b943b820a14948fcf87c137a2acb15b74f87e3d8a1784970fc7e0c2da615d30e718778c3a96094b04c187a0c17fa1ffd0ba1825f460e5301f8bc2885bc10853fef8b3582c225fdf1f0d0fc18260c3d061d7d0abe82ff43ffa33f296f7c79b4129935ef855185d0a4bdf08430f35855ac1056152b04bd85eec14c60c229377cabbc12e13aef8ad68253255df0b930ea9829243be13cef90438fd3a59df15710bc2854ec3a7617cb0415859ac13d617eb058482fa4160a0b1895b7c23742e22269304de4f5be3a0a281296b7c20143a89356f8b6e8a04a4adf16930b698a5be15d23a2f0b74485be2ec61d6306114b9be15ba15cc9b37c5e142e2215050b9485c6264df38af1225489be111a08430eae85d746c49246f9710854ea70df0a2b0af5877a260df1e0b0a858742c39c609e30bf185a4c3f26)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x383305728749444254549b0a48a2146f1617a7056387b1c989215c6b0a4c30042ae25249066885b443a4a1d6505d28832ce4921d3b1512820ac39fa4488b924df12474e5524990988c95c60e27c498ade858f4fd116c499512856f298930bc71e9c87f1aa89308e50a7285e9451a1784984039a122b0930b350b775a126689e0956a424c2a6c10561f9b04ad822ec7f4a0814afc4c79e4eb616f89854d8ab3c3ca97789846e874644bc63fe2a3c4cfc842b797b89aed88308ab713154539805ae26172a32d6a5c4c738ce7130b930ea58b53ac7135981061b50e262ece14f9042b576263f260a0b18e75362629f20ac6bac4cf87ce70155898ebc87fdacb1309710fb98282c6c9e09e4b4c4c25343b9a15ccb8c4c55e42f09518985ca90622c31309590fb3506264cbe3b5ebf44c210c2db609db0be5828ac2a761dbb1e20876f2f5130b9306298738c2fc6080b04658b944161942898476825a2f91317910584572262e1a28e335805322610861d5b04dd8f4141845448984ad87552f1131dab04a8562263b7a2f4f142f82e44513d508984b885e1416f208f9058787bdcd6023b270b8682c342d261e750f7a8ea12d61317ad04a652c26620a0b66b984c256411d153098b699b42413a54309988285d5afa130a2b04ed94102da131ce304f182e4c3a960a0b19a75142610021f831a848202c18160a0b0e7185b8c13c60c9305c9879cc39e61d4b0f89831cc2ee60b8b04c98c28c3ce27a7132788c79414020c1106608cf8c6fc617e50b3a85d0cc6e215fd0b5187694152948098fc185d0c2dea2632b004c75f42afa2c7ebff8c738c13c61d4b050590e02efe3080104b89e7c4100a1d453af885a043c42092111b2829c42ba21df11579879742afa0b22baf8c20042a820929108a829c2f3e3080104b887e0cc9e26cf105008550412820b410ea0829c42fca0c190b0c8b33c2cea15e90fc2877c4c6e2174304c887f742b3215310afe821a2d9e308010b408c79412420a70b278c59743cba2c7f31b8563c62ef21784b478c2e243be148f18a7187b8c39c609e3040587e4c2e96334eb7b8c5e143e0a27b0bbb8c56ec1776082b0f158286c3bd62d62b5b8c276c70de23b8b9b8c5bf415fa15dcb1b8c7c343d0616831cf185f3411f94d719cfc85862eae3169304c98738c13c61d4b050598e02d2e31f311fef98ec2e2e30a450f22825142a8a2e511fdc8752c11961ce30bf185a4c8ce30c533d38c59c4ba621e70b538c200410f21f310f6a829c42a4257b0be38c20043cc60a450f22825142a8a2e511fdc8752c16961ce30b7185a4c10160b5313ab8be843a622f09053885a44af6315410b4059ec6110a3fb8a3d8c538c3dc65bb18e718278c10161f9329d8c5d2c5a9d63b1843c87cc42ce17db1861887622bb633bc10edd5b6c6166a15aea6d8c22642bd175b18f868b3dc51ca37ff0f4182ba4d363092d16f7526c6142216050b44546c671a61e36b0d8c7e0cca62166f1cc18558c51c64d310e718324c17261e0b0ea58b3dcd1621e9304c98764c2dc609e30bf185fcc2f660a0b0aa585c34669e1e83115f8260ad16308010b38879c4ba624f310b4082304d6622e1f147253cc610020971049885c843be20ae904448afe2d663080104b88280411820cb1147282124545d5d3184009a4c412e14d3192b78cd8c59a62cf6b298c5e14190642312c98c2de42c1d69319f658862c3be171318b498264c39c609e305c988f3abc63080139808a38cd4621ce30b49859c43ce2173132805a8c617261d4b18518264c13c63dcea118dc0c42b5e0b350f98859c42d2609930e718278c17261d4b05058b944439d70318400825c42f0a1f83042182d14118a08f9047b94e44c2a21e45060282814100a1e373e688738c29c60b930ea58572c45861df10ba1854c415460c230fae9bb44141609e304c98274c10e21dd10bec8cae42d016ed18e8682c3414ea1d350a7e8328c10f6082b0e9d82aec2d7a17830eee827f42b457cd1840087c342d2616d306598202c9e827f51043882cc42a6233790b40858a411d2201512195fd4610021f830421877442fb21dd90474822d43b521681057187b8c51c633790b718278c2b6209b30ba587ae42e8609fd0551827d418461d0d0a7e87d7414ea72410bc15854610024841171c8fee498a21ce30b49832cc3b6667910ea2877445ca2168105a5876a42dc608e91686826cc17b234b6a628c20043d661d4b17288b8fc3a8a0bb30bd985b8c13c60ab304c999e443ba215b10b40876a411d20bd9055c59e4610020871059885a042c5208e90f9c820e2a72309710fc187e14148a0a85064282214176e51e12748877c42ba26e910f388cd8c13261ce304f18752c141629410ba15ba463a6a7090a748c20043e1a0b930bc987e4c39c616e304f185a4c2da60cb304d987b8c3e664f4119f2894cc48661fad05d6858a42d020b31043882f64137170918400855c4108617090ae882c24ea226a110b6d87b6c2f96082b065d87eec12f62b1534708308c3a960a232bc08738c66f2661104d75d44610021f830421854ec3a7617cb0415879ec10f62b1506118288caf02174319bc826bc3a961ce33308c5a4c14a67a1184388f68c70c56a118f86822343f06084335f08738c3c161d4b0ba18288c12ea0c230581858f42bea16bd0531831743cf617cb065d85e0c5cea1e7d0ae682c8c2b5a16cb04a68278c3c5216b30f1c5af86111a08430b4985b4c19661d8b0438822e42e7208e916868d794147208290ad685df43c6e15cd05118c04aa3c3080104b8859ac3cd6096b0be5820ac1456153b065d825ec13b664610ef885744116a68e10ea585d2c39c609e30b49832cc3b661ee30f99821c44a2a0b3118435a3863f0608430ba18288c12ea0c230581858f42f0616bd1198879f418ba1d0d1a5c8db42b6c31e952eb0859ac12d617cb0515854ec13b64240aeb0c25c42ae25da10fc282a14190a088505db944842a761d3b059d85cec2f96082b0515854ac179609eb060d8566c2db61e7b043d85aec3f56) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5778a07cd2ae459ee150b0e858278c2fc657798fc982f8cd97147798b499b42413255b798f868e0fc3f054b799837932e2e6f30b35290c8e3c2c6f30993365c50de6468a1d64bebccd53cda3228231a8494c246e12080b06058282c39c616e304f182b4c3a961f130469831cc2ee60993273cd19e43ce1767984ca853baacf31fff04bc8567a8cf31f0d167b8affcbf127b990f415c9e6111a0a1d0e8e8573284f31f830b868b28416196c798fff87a543b2a48f10bb7591e63ffe1e9519d58b3fc2f96166b196b956e2a0f31e1d055e85cf4117a1fed10995bee62d2615930ec98a74c39c61de30bf18782c2ba6154b167b9e662a7730afd0eba85d5287730843063185e8c12696db98fc18748c2a4609e4aadcc26542edd65b98600823ac2fd60b190a8c85f04195171b98b35825ac2ad617cb0515854ac2a7609db13395dae63d522e1f057459ae62f0a0b79047c8583cc2a208f6a55cd666457be5f590f058260c39c616d33e6c5b2e6166a7a70a65ccb3dcbeb174b98bc285b14118a7039379c5e2e6110a4da0ac5cc25c41496154b0e7185f8c29c60b930ec99cf642ce16f39860085e14d872166f047c82de411ee160f17d19f0e4135e71390b76941049e8216db04ac85f2c3c6e1dab05ca823742e221d5104a882a8474c5713984b887c34b8725c9927a0988e43c6e4e3984028a18c10522e3f04a6823a4190a0b39274885f345f9e1df0b11cc23742e225888be1cc2654f6015c3985ca9d962d8730c83167b9f964cbb25f5931ec826bc11ee09591107878dae07309710bc28782c2a161d0b18378738c13c617e3047b85a4c3f260be30abc859c42c1e73d98a98918043be163d98bc297d64a5b208f728d8855e42c1e2e1f1105597662f0a16ed2fac823dc2af2160f170f94b64135e42d92e4c85ba415d2220b0fe487aa43c6e0bb7046e8dd8c76c6171105c88d67aa5b309951c299f96285b30b952a6c5f3663e1a16e90574824b4757e7518aa6cc796412b20bb70f1b823742e223c9f051e858f444c6205f0b948ed8abeb31f0d0fc188a8c60de1e8304c1875f42afa094d0f36857f45a461742a9acc5e14177214f90ebc85de42cde160f047b8558c45462fef0b769ce04135e099524788d424d60258f1047b5f966b8b2099514715b9662e223c9f19af5d96618021e5904ac82edc3c6e5281046e85c4457262f4f0ede875441542289eae2cc7c34132a282329848d42457fe1e8304058302c14166b010e7185b8c13c60ad30ea587c4c11a60c730bb98264cbf121e713dccc7964e732094d0f368968ae73308010f8687e0c191a097d0616824b42e8631e50e7482ff414020c68bcccdd46415d159998f8687e0c57be09830f4185ff43bfa094d04be85d0c3a96174b04658738c13c617e30b4987b8c8ce14a99846e8844ae5331f0d04168f75c9b6208e8be4cdea24f4e15c998f4a9b464fa3248f1141194c242f2a7718bc4cc2004180209710ab882f2c2cd61641058485884171216811ed1877c2ee331785060b8d42414166b0104f1823dca63208f90b3754c66bf1258f10bab50c662b2a5d18be8cc5e54ba330b9504d75b4663c165bb10a855d4663e1a098334d887a0a8a330b7906075e466ec321dcf04ca859d46a120c0b0b718544c2ee609e50af2879742c2176198bc2833648c3166198efe85d0a8c335a190bc25e86619364a28ad0cc7b1494316a198eb08c3fa9433230f38648e75aa43317850e9a882147e0a2f0515b291f249bd26fe9240c82964138a08d92e748d19290335fe91232940666dfe4018b00cd88a41085401990989ffa659fe7228aff4c5fa49fd16fe98b9a87b3a9fd317852df48d19412b21ec52e745efa642624a28adf4c238441b62cff25148326c2f9609bb12af8b004ebd215bca6f4c5cd4163d75e9860085e14111a4a29064d82a6c133617cb0415854ac1796166b0a758f19411d61eeb1ab1875e42ef21d510aa894ba43d024ae98be090a243dd152e98600822342c8233b917af573a6100215690b3c97f2441ca17350f6782c7c2ace0a9f0ecf85b3c2e9221212b948318442621f6105e587f2c1856162b1b7f889cc2f96082b0515878ac48ca0c5d1d9a82aac3b561d6b0fb58746c3cb60a3b0a9d826ac12d6151b04ca825dc2b7a35630eee931a43fc25181060882544172617930fc982a4439c616e304f185b4c2a661ee30b40826a43d321fe90474531a6df5250a90e718294c10661db3043982dcc10160ccb17c08e194e6e26ba911009eaa2df532e510ea58232c39c617e304198314ce1525680b5d4c20042f0a50a90e718294c2da608330ed9821cc16e6080b06659eaa42f260c530b7185f8c2a660c4b0ee58232ccd521e910b40830a42af208e90f5482a3acd5320390ffa8e2c2f55309710ab885e14e1522039053a879d474e21df10ea282e243ff20b093ed887a24e85215790f9287b6411520938b854dfca412e150a984b882e4c42b27f2985488264412a21df10b8483242ae5315710bc28836c59fe1dbd0ade8265418ba72291232928a419360a9b0be5820ac2cd6091b1e3285aac11d60b1b04ad858ec6ac60977046287544910238653a149cdc42af21f25045287b6411520c910f44824e2945326213e145c8a6180236ff2814588a62c7a326aa114c57442d117c2990788abfc13b626cb0aa85d0a62ae2178539b8855e43db22bd30648830c42b121754a814cf7fc75fe1641048887542bf9321210b9a87b3c163e3b0f11878de2a8f9317350eb35ef26180215713664857842fc20a0704c385e1c3c8e1749059a87494d1920a87165887594174a0c61188285bec2cf2212118129bb2411ba5ec984ac827eadd9317851812823e411ba0bfb04fd85e1419b23025186e8832c3aba1ffb15128f4e4e4921dfab664d032461e268c938648b2c2c99317850bac82374706625d2b464c5e14158a3b0eb864c5e1419b2230f1098503262f0a21211d8788c3c177214f905bc823e49a925d4905138269c158e1ec70ba48256459620c6122a4575264262544906005352611ba) (ReplayFast.packedGroup 6 0xb130a99825cc15e61dcb0a8587f4c1196592527a05d0d62f0a7bd5381a9a0d4a06a0b790fe35a0d618021f8137b25c0d6b2aa1784a81ac5e14bf2a40358bc2964c4bfab17850bca8cdace9ca1dbd05bc87d743fad7bd5b0a882a14190a2fa0a5eac7abc3ace39830ea382fbc2d6e1795290c8c644510216db04ed8576c2f960a2b0a95876ac12d6092b30eacd58c3aa24f550aa857b56b9121d350b9a82cd4c6aa08570f578759c73061d4705f7884842f2a52190b768c644510216db04ed8576c2f960a2b0a95876ac12d6092b1ab1875442aa21fe127aa89194100a5d653daa53d56180215710488874445c821640bdaad7d1476161ce304f1989143ca64228b1aac5e14d52a419534aa9bc54872a212122aa9955616f209e6a2aac5e1490aa595585bc8243ad2ab080104b887e0c3f0a0c0522828743410160a0b0e718278c29c60b930569824cc39e6084b0ea58572c132609d30ef885d0c65aa16810ee8858a410e22d050474854c42f1222190634521562f0a6f152aca85e54872a6f952fcac2de4141d6f958bc282de43f8e1ffb19b59d3943b7a0c5d0fae87f5cbe8a6cc50e7198912872b097124e2985443a1a4e9119b29e292ab2b09710bc282de4cd72160f2748927143be21d0d0ae89e292832b1785044682c742fda161d0ae785c1c2e4e15af050b83364b1296a958bc28223414460a052eb288484ee2a0b1d0bf6858742b9e17070b93856bc142e58958ae68276c2d8a0b45046282de41456160f0edd97082de2b09710eb89bc92ee2b0c010bc28223410867a150ae487724179208e7228a85f2c183609bb061182d1416f23ff304f39905439cd451585f5825c42f0a08c505bc8246413ce1fe130a893a44190a1df10ae885a2414a616532e528794af42b1785220a8c3c42b5e1fcf0543854dc2f2a36ff0b6282de454ae090f0fdb99056110a6150a20ac300412e215710bc299794edca0cd10b6885fc42e4e179505bc87f1cc2a24e910442832143be215c70ae89e294ebca17cb0f2d87d6c2a7622a10ade87c94c03175e584dd879ecbf0965e5860082234184a0a250f128573c2f2a1d65064d85a6c2f960a2b264482cec2b7976e584b885e14deca74e5335c85b14168a0b790b0793a44190a1df10ae89e2943a1a08f536b25d3962f2a336b0ade9699481ca09bb0edd85f2c14560c9b06159ca9281cb0843061182c0cf8c96f658600855c42f0a15e10ef085c1c13f617950b6282de412a21ffb294098544110a1dfaaeb2c7974f5896d6584b89b99413761dbb0be5828ac19360c2b04ed9ca942c1e66b92748877c42e1215d134325b99610860c2330d882c0c2f2a78653e32969962db615db0be5854ac3b560c9b04959efa2f8cb3df90bc1832ec3d7617cb0f1582f2c3d3672a4bc32c298c542615bcb432c30042ae21f0d044685fd4137615bb0edd85eec2f96082b0515854ac3b560c9b0f2d87d6c2ed60c2b04ed855ac3eea0b0939528583ccd720885315282edc2f2215490f1882ac410e216410b4987a4c39c616e30f058752c2ca66c850b44825343fc215ad0b288573439fa3974b952c5e54426220f0b152c332c159616cb2e52c738c2dc609e30a7187a4c3da616b333c85e29610160c0b05058738c2dc609e30a7182acc132609d333c85bc96100209710f7a8743410160c0b05058582c39c616e304f185f8c29c6173305598264c13a61fb30ea287e2467ca0871164a99402b24b7d8504f4825345a1a31970f1487f343b5216810ac8876943ba21f150f7285b028c4b080104b882d2c2e9608cb0b718278c2fc60b530f718314c3be2153104388bc243ba216910b405e096100209710fc18202c14161ce304f18538c17261d530569824cc39e6084b0ea58572c132609d30ef885d0c130a32d50b40877442c5208711682823a42a6217891a0c831a28b8b1df10a988cb54ca020870a4e2c7e0c3dea16f522828cde42e8615d106028752c39c616930b69832cccf217ac584b8820a4d98a5cc50e7182e4c3c161df13c628c012b98b203512195b316142215d117c0926c42c661de304a95e3163e1a0c0b050585b8c13c60acb04e98ecf440c6094cafa2c20043f060a530b69821cc16e6080b0e8687bd42dea450518b885d0c142234cb24d882d2c2e96165d0ad8827442dc609e30a92890cc18261ee31d85857942d020b690e8a8245419416e458402820a4c48a1ce30b69820cc3b6624330474875142cba3a71106e5891612e21f830a7182e4c15a617330f058752c3be2174304c28c4e45c72790126288cb5440c60c68a022d1de491e23b26afc2c5e1410860a230b3a8308c3a1a0b030b1e8761411ea0a62a5c2c55c41086166b04dd879ecb7017d858fc1874342cea174305ee8300c150a15a2a2c2c2234108617f50bc1853f4184609bb0add876ec2f96082b05158326c16b60adb04ed82fd42b9a0ba50fb282954186972858f1c8fee43cfa17690bc1827f42b716c858fc187fd42dea1743050282df4f10b0a5d0591562163ffe6704b442c7c343ffe0be514e885792c10b1f15064a9ec1418da16a304a69dc162d0617cd0f4159c16107a1da5044a5ec163f06174331c0859d4181616e3063985dcc17ca15e5052e854929a0b0b0d04059541639c63dd2b282c59b43b49450584b887e0c3dea3cd0b482c7c343f065b7904c182eb4129a0bcd3b0285d0c2cea3da4bb02c7e0c13460bfd196a85b645d0a1e60b502c20043f06168331b88588c2cea6cf104a082d042fc94c058f868b50cbb12080b06058278c39c616e30b098224c14e609f30ef98752c2ca61773056587e54b3f24bf90f4185a0c2f9a202304a652fe610021f0d0fc1877f42ffa5cf90ba18253413061675052e87f342fca09413678567e63e1a1f83337c890bc3bfa17fd0ba1825342cea0a0518e853be63e1a1e0b358492be2cdf308010ae8829c47b4609210f3052be63de61f95166054be62cea162304f250be616ba1f5d300c573e63e1a1f830efe85ff4a9f3174304be8253289f359990f058542c3a161ce304f185f8c2d26))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa2b05e587aac3ab60cdb0b558256c11b617ab109882fd43eea15510ea893a742b9a0a3d2f8e856843f214e9d86008223416ba1cfd06568324417821754b54ec22342fea20f1395287d843ac20bcb0fe585f2c1056086b0f2d87d6c14d60b5b056d858c43eea16b105fa97c742b9a1cfd17ff57c76111a1f6d0b81824d2ee3b178504468210ce03a0ccd056682e742f3a1f9d0be187e1c3f4e169f047187ebc163a16bd0a9d874ec1676173b0be5820ac1456152b05e5859ac3f36169b0fd585e54c43a7c390600874d4426235630aa88754411ca14e50fe08bd6ac43b0b6f3a0e874d4166a24c51b0287bbae83b2fa3104398cb43e6e0ab50600874944da63c04b80ec5e14111a08432d7685b343d9a0c7d053e8770c128e096705a68230c173e08e3053782c742f2a65ed0e9a8be8c410e632d055b988e4f87208eeb2f6c5e0c19760abb0b5d85f2c10560a2b05e5859ac2c7617ab059d9bbb63b7a356310989ae242aa21d5127aa85772b5db15710bc28210c84da17b50fda821d418ea15870ad387c5c2c5e0b1f047182ebc163a17952fb68be8c410e632d059b8cb3cf872156eafb6c5e14dedb1d35059a82bbc2d8a676d84468cdac3b7a15bd24b6995b419360a9b0be5820ac3ab6095b32c0857343eda17031db8595b6fcda72a532c082f2c2f961e5aa4b6c5b6c2bb617cb0a95824ac57957e6d844685734e54a1f6d0b8187f2c186a082b05ad5e9b613761dbb0be5828ac19360c2b04ed9ca9284db17853c368238c10ae1eaf0eb38751c2cde50792dfa5e1b6100209710f8682234815a16ed295682c743c3a1fed042b87abc3ace1d470ae685b6c13b615db0be5828ac2a561dab04b5824accd5a306f17d185ba415d21e290b14825342f5216810a7187b8c39c609e30b4987e4c3ce216710ae885f643be21f89171f59ab6b55a14ef0aca92ab2b55b16e53b3c9f432955b14ef3956cc64465ad52ad8bc28573c2e0e0a170b3785c9ca08209db0515876ece9720b350ad785b14168a08c505bc970842c1d40ad860082234a01a502d0ae482f24142e672db2968be8c410e632d04739f0e43c2e532d8b889de22c65b1f0d0402820a440c62e3f2b1685ba4cb1a2532b296d64b4931a1e16bc96cf04c3b79592d8bc2978b411ce3fe30e9d820ac118a17eb10dc578b62f0a0805041499554ac5b097130a893a44190a1df10ae8960b411d216d30f698274c2ba61ce30b718278c3bc61733055985ecc2b262514ac16c2ce411720839170a821c2a05b0c010ab8957343f020be13de6874d42e0e179524c69ef24110d7bcd98378be8c2e0e17953e1c94f36110e1785046282de4b3021ffb04fd9e3349e8155cd8600855c4e19a0c41066885b44130217272766874d461e26ecd24c68229add9b1595206453b3660de2fa3246685e14156a1d25046282de43f8e4f413c6687b1c7fc61d3b0415823ac2fd6095b0eaa873f419523762bc66c25c49c721f0cb466c5c44c99148cdbe1c8229ae19b0c01044698934184a0a250f1285604ae9a5a8d05e755d362dca15cf0aca8814c2c6e08050414945343a6a0b350eb287f3c19360a9b0b4d85f2c10560a2b06358256c167636f90ade853f49911514d8f868c1bc5f46208714318b8fc69c616e90be69ca643ba617d30e718278c2d261ee31d9392602c49b4c8d33c695e34e9720b350f1b856bc172a178504468c3742d8a0b4504628583c7a720bb727c6994c44196154d18da53e36b6c2246f289055e362b2a7618b3c6c7c34f51a458d18378be8c410e7c39049b98a34100a08291431854e45c7e16e904a6996362f9a4a8ca2c6c74d4166a179538c692636132a7d0cb8c6c5e14126e1e6f05bc8783c7a7217b72746ccdac3b7a15bd1d9a9cad478c97a8d84d796a36132a7d0d3e1c52a369302729904f185f4ac51b09710f868783c126e4e3927a0532362fd2460d1b7f9e4342f0a0ab50b6282de49e1a09952a8698236180223450e9289b4c45a664c8a786dcc3451c65e3135809ce2439c616931d9397f54121d730d859a9f434d99240190f375f4362dca5ed50b3a879d414ea440caa86ca95c3c1e78b90bdb5e436921a0995311c826ba921b653104dd85f2c2a761dbd046e826bcf8721d35059a90834806a15aea306c5e143d2a5c990bca82de42c1e420d0b7290c62841b09710fc1826bcbdaa7bd5053a82a243a46440d8ffa9f7d2f01b0ca30584829d41712695521ca5403610ae1eaf0eb38751cb7e95ff58ea585d2c11961ce304f185f8c2d261ee32a8056fd62cde179539bc9d864ecf27b010a7750fd62e6a4b78befac30042f0a088d3c129b914161a1d35059a97dd42b921dc905e4873ec118e0a17042b8239c2f2a419532aa85e1410867bd50ffc87e14d26a0b890a9893cd439ce60f5267a85f2c137637e5247a533d62ae2084305f5854ec123215bd0e88858f47cc948f584218306c13766f80b07ac53f43eba26450ede57dd6180215710bc292f54832a74350ffc87e14f2ea4e750af0877842e0e09fb0bca85b1416f209510ffd94a04d26a1dfb22bac54c49e697975860082234184a0a250f128573c3f9e65e50bca853f4df121d64a73ad09d461e215af0a9b85e54e06a36ff349a8ebfc2a624f35152b87eda84eb62b50600855c42f0a088d0fff940d4d26a0b890a9893cd49d6a65310f1b82edc137615bb0edd85eec2d8a0b450be5820ac1456152b0ed5875ac14360c2b04ed855ac16121d110ec487b44106208710b2085a4c2b260b910e718778c2ca21d4b0ae58574c151621053ec293d04988215eca75ac5e54e9ca336b0ede856f43eba17d71e3288ad4e56b17cb167f9e862c56b0c010ab885e1419a20ad10b6885fc42e4e1ec70bca82de43f8e69350a98954d4ae6a1dbd0ade82d74c03215c7279ac7aa413222288ab9ac210c2a761d3b059d85f2c10560a2b0ead85b6c13762dd10b4d883c418460a650581878d2aa6b14fd0fae855543b7a280504ad5a4d6100209710f86877c466f20b930bc987e4c10a60c530e7185b8c13c61de30bf187f8c2da6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x97715d88a2243be2084927915dd8e3a6a1f350bc28210c17de7ca338b8972649cc616ed14408ec2c4416228b057485b6c13b609e30547825dc2d5217cb0515976243ab21585168587eec3b760c23141f9d9e29cc71785066c9598e943214ef3b3c853d48ef228e33e4c5298e2f0a0bb9056285b1411f20b79235198e8c156a7ba30fff9668c17f60bc70afb827dc2dce1f7705fb82c7480c7088d0bca925b466d674e53d36876f42b7a155d3d115ee8e3ffe53a331d182c74b34615f6a9d1d768cc7471fff04379ca8c11ed5da3a6d19668c2dcd4da38fff9668c2bee09f70fbb82fdc934559a3840290a8cd44549a3b95182fec178e1cf70abb82cd4e2e263b12e4c9c4c4ad47761904ca853da8d471fff050f9ca8c2ded6aa384ec9a88a95470ab10f1a5ca8e13b20805206e90a8e10525322be51c5b4c2ba61ce30ef18538c17261593365c5128e6bde0c22bc51c5e143ffe099704718215ae14717850fff83364188d40a38bc287ffc19b2099eb791c5654461d4f238fc18751453e61e0504c88bc2444321742b591c2234183a151d0ae654c8e148a2e51171c8752c2e961f4b103185ba439c609e30ef1894cc10660cb30f9987f4c6bca2c970b6c5048e180a1df0bf11c2f447b455e2385e585f2c2a76389ebb11c5e4417222ad6b311c31743bba3f40bd11c57342e067c64b511c5e143e1a1f830fff9db0c177a1fbd0f238799c172e0ccf06578247c193e168d0ec687a7cc38671c30ecf8238c18de0ab50bc29ef0c2bde0b3517d18df3c8f87265731d85ef0e2f2a178536e19270c179617cb0b6282de492da0cbb219e5b70e2f0a49c30b6282de4f4da336b24b69006442822884a4e1c2b142f0971c38b9a88a8c73c561c38b76831bc163a1d9f0b9a88a8c3d0576c3844687ffc87ea40dd04cf8311c18ce09970ba785cbc143e1f1f0acf821bc8fba1d35059a827bc857a1e952a2185bb4183a151d04b2857342db61edb04ed85f2c10560a2b0f2d87eec2ed6096b0edd8c07cafba16d304e98574cffba1ce304f18778c116e0b930ea58282c2b264c4332a0829dc3f0608430fff9490c18460a230a7e9b604938a17431e1085b743a1a0a850f6885dbc10e21e750a989a4d2a487178505518761483fa61511ab198702988717850fff9f772a88717850fff876542ede7383053b93e0cfbb970438446832ec3d7617cb0f1585b6c3d363b84a7c1cf4e4110a6151060282814d2aa49c53c12915d4d26973838bc28210c3ffe1559186e87c3cd4fa5d030ee6873f43e4a567d374182f2c185617cb05158776c3b76301f0bc182c0c85056e83909899a0c2f060b032d4159a0e2f0a15c536418c07ab5071785042187ffc2d8a4703364190a0e184668833fee822dad90709bb0bdd85f2c2a561d2b0ed58326c2ad665bcb441c288c19ba49c504d68f95c3f921ce32b168752c2b960c0534aa9e094fb0947038eed82f6c2fb617cb0415854ac2cd60bab054d85caccb795d038600855c42f0a088d042194bf42b9a16db0f6d8276c2bb617cb0415828ac2a561dab05f58326c3cb60a3b0fdd873ac14360b5b049d825ac2bd61dbb04958d58c603e213105a282314a7fa0b030ac1824f418460a2337fe822942c8223b935b882e442ca21d110f0c9e032dffb0c010fb285e94106a16410f3487554574a179905e0820847f8953fd86008210c3ffe17830a7e8308c3dba0aa33b7e87d942f4a164120fe958b43f920829045b824442e3141fd8fc187e14180a0a05273e85d0aedfb0c0106328229414aa3d050b20878d4172217a1062c54bf62ae217850fc187ffc2fea15ad05d285c0cacfa1e292b1687fe43f0a0c05050282014d2aa49c5045b829d4f04a693505c4939f42e860aa330be85714603e09bb0add876ec2f7617cb0415828ac2a561d6b064d82d6c15b60c2b0ab582fd442620b09061a87d943a223944b0bec210c2f0645850a7e9ee2442614e7d8ea588d448c49567d8f86825344a661e0b1f9193d02d4fb0c010ab88223410860cbb055d85aec3d7617cb0415828ac3c560bcb0f95859ac2db61fdb04dd82cac2c76087b0bd587a6c42623563180f996f42b9a0ba50fb2822942c82166905c88cf042ca208610f1e82ac418460b090a7e9bdc43a2209dcb2dec30042ae21fff0ee687c943eca17a50b2087904f57a1fc90414822dc12221651051085e448d7b083105845eaf6100224332b168738c180a14e3164a85a02857b523d2c5e8c07c13761dbb0be5828ac19360c2b04ed8872ab17b17850fff942f4dfba08b6a85ed5cf4197616bb0be5828ac1796166b0bd5940f2ae7b1785056285b1416f25b3d8600925b4867a21311aff8860477fd433d844682f2c3f9617cb0415876ac10d60c9b0f2d829ac16b64a290eb087d84ec7a15cd0e7e87c942f061d65041a8dbe2ec7b157105d285c0c3aca1783052a878d4186a1e490b58548f6111a1fff060e854742b9a16db04ed8576c2f960a2b0a95876ac12d6092b3fee822dca07b178505ac884c4c3a97fdd8bc287ffcdfbb08050414958b4fbb957dd8bc287ffc87b947dd8bc287ffc5f467f5d045b9b774ebba16ed21eed3d04fbbb0b790f8757776426232d6b6eec7ffc3b2a60dcbaeec5e1416b216c50462943742e220ab524eec749477fe21310fb08758417960c2b0be5828ac3b561f6b05f585e6c2bd61d9b04a88d4e417d2179105728c3fc16ea0c14ae6ec223417960c2b0be5828ac1936179b0ecd8759415ca0ba5173782852a1bb1fff306edf0e42edd40dd90909bd72febb2fa3104398cb2debb15710bc28210cee3a1d090efc85fe42c0e16270bf38563c3a9e0acf0ff882824158609c30f678238c171e0b1d0bca921743f1e1785055a8749416f2080f252e91974189e2a251ff1830dc100a08292b1651976166a2fa3104398cb4c7114a5d8600822342a9a1d5d0e7e8b6bc3b7a1d3b059d8836c10560a2b05ed85a6c135a26d31e5f521762dca7c390bc2874d4166a0c4f0b6282de41802088d0bfa8cdac92da1dbd0ade9aa7419360a9b0b4d85f2c1056) (ReplayFast.packedGroup 6 0x150b23a98fdb42b9a09bb0edd85eec2b5a17030be5828ac2a56094d0ed5875ac19760c2b0ab5878a4d90a17830e86879f414ea1e390f68877442d0216210b20824442ca21d893e44580aedf96080b0e718538caa156fcb844691d4c2b9a170331e585c24970a17cb0ed5832ecbd961e7d0bc158f2e100209712025877c42d261e930a988738c2dc614e30ea987acc3c1615cb196a8594c156616810ee89c8cabd9715710fc185c243cea15d10e86823d42dea25ef0ba182c241646179104e5859442fc61fe10aa985a2299971f8330c58738c2d260a53040591d4c9696404b0f3a857442d121d0d0ff085bd42e8675e50be5876ac17d6153b0b2882c643b3216bca5a5c5e4c3f2616e304f1826cc3b961ee30a85928cc3f060843211982004180215710f868223410861dab0a9d832ec2d7a163d051e8308c2b9a15bb0edd85eec3b9a1cfd0415828ac2a56094d0bc185dac1856156b3ec282ea413fa08f50adc878c4166216810f2085904172216510aa489202809709710ab887e0c10861df105c487bd42a621d0d0438859d43da2174305519962ccaa60c2304dd85eec2f96152b0eb5855aca315658b8ab887eec2cf617cb0a95859ac16d6518ba62982c22c317080104b887e0c29c60b930ea987acc3c1615cb2a8591d4cb1161df1308587bd465aa15310f49874342d0216e30b3a877442ca60ab30ba19bb44e465588b8600855c43f0617090f3a8743411ea16f50ba18288cebca7e0b0be5856ec3b7617bb0ed5820ac1456152b0bb5830ac2ad60b090bc8855242ca20ab110c05542e10020c0b050585b8c13c6165304c99842c2ba27a10b085c20048b8a0970bf05c25c410860c230b1e85af42a76173b0be5854ac970a1fab2af95282e12e21571042185fb42c3a50410ec182e0c2db61edb04ed8576c8ea617cb0415828ac2a56080b0605876ac3f760a1b05ad82b6c12f6096b0af5876ec12561ce30b718538c17261653056591bccd1020cbd24f98308c562a0b092af9c5c243a221df10b28854c415223878a4f9c25c42ae26f71065182c2414ea0b890bc8877c42ca215d10ff085a228de754f329b987cf4420a3a62a579c20043a96174b273e8738c13c615d10b498294c3dc67a10aa79c2004180209710bfa91d4c10160c0b0e7185b8c29c60b930b2982b2ca6e621331d31858f42c4216a104d085a04126a7e23347882fd2a6e708010600855c43f060843062e87d743a7a393506118590415462b150f2085d0c161216811d9e85c2459297e7393c08dbfcace61dbd3549856f2ace70c010421854ec3a760b3b0be5820ac14560c1b04dd85fac10f616bb35d99a1cc1846163d108285904f0820c5d13be5a1ce18021f830511853f43eba65530ba185e0cf082080b0b7a827f42c821ce31082877744c656bb38ea585d2c11964e7d0e718278c2fc617090ae88294c3dc60c5325c29e2643eba7840acd9ddc74148a1e45335c5c6ce18c20b8f04e782ebc182e17af0ed782c1c2eae08f70b0782ec43b6237090a7182b8c3dc60be30e7185b8c13c617e30529820cc19661db3040582d4c13661dcb0fc985f4c2e961d0b1728974cc3c6e77330f4a9164ccb257733b299941042db609db0aed85f2c1456152b0ed5825ac12566b893699826baba67095921695b4ce2fd2475305db87964e5a56533a719859143cb209590fb4970e4176e1e370f1c826bc8ea61e7d2c699c8ca9c6742d30f1b9d24c135e72d305db91d4ce4664a338a7e9634ae4671f8304219b0cc846717cb3e19c26ecebca44a2b619c25c43e1a088d0fc18210c3b56153b065d9774c2f061e7d0e7e857342b5a0a3d04a685af43c521e390fc283014140a1df10ba18bc2415460a910611859442b761e191d5c5774e12e215710f8682234108609fd0b8182c0c2b9a0c230ee685eec129a152b3ec282ea42ad61ff50f7a856e43be21f852369c5c242d120b090ff085e442ca172d384b88cda49e6a4122a169c7e0c100a4e9304148cda43c720a850af485d0c2c463f4eac69c7c34111a1f8305119954c2e86087b0b7a820acfb0a0abb04a685e0c3b9a23c0a3a9c7e0c108616db0f6d8276c2f96082b051587eec12f61dbb2fc285d0c15460c2332a9c53f4c4814553a3c082c62f2a77e5321845654e39c616e3040582d2cc70151538ba59f24ac2a70aa50a8883052fca715690bd78763c175e0c172bc982e3c2e4e09cf053785c1c3b5e0b070593831bc42426c5323d88dc22d8a727352ac95314e3a223274ba29d88e42e2208dd0bf6941046dc616db0b1e85f2c40be7888b029c20042a8a0c450b228d53c705e65011de755e4e3d2a0b8f0b8385c9c160e0b270bc28273c14de1daf0637884848b2665930630873e4ab27167920c95964eb3265c40a2c9c25acfa124c92acc9db1042fda504116d785b6c5d466b88a0c9c5e1411f274b92dc4823da9d270c7916b75da4e2f560b3b0ea8876f43fc20c5d0bf25aa4e12b21e590f1b90be4176d6293bb808e2fc110d7c93972897622b9271ef32dd8827ca992771b92e205d24e172a6238aa49c7ffc78720bd70f8e8567ab12717850fff833643eb209d6a849c326c2d3617cb051582f2c2cd617ab2eee5dc4e29f20b56ab89dd8643eae08f93e1c8595ab62714f90aab5ac4e29f216faa589c5e1419b216c50a7c9018c11ad7d138bc287ffc2ad21eb1348985d3c3d9e16793951823e416ed69138bc287b143ffe4a63042b87abc163e1d470acf85a7c3ace0b9f0b3c9ca8c2cde17f73bb19ff8c12c60a450f228b9447f721d4b0ba58232c39c609e30bf185a4c76160c53365c85bb417de21210bca94864412d7fe390909fb8c2dda28810b6d8276c2bb617cb0515854ac3b56096b049585e54e55a0c010ab8853bc426235630aa88754415221fe13b3c9c624151e220b0b698738c42b241e3bb11825dafdc76ee32f71c5e54e6f16ee3ae4c95b8cacc60beeab71c25c4943214ef3b3c91de46a12167104058302c2c161ce30b7185f8c17261d530499873cc10961d4b0ae58594c18660b8b056587ecc9d1a))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17953b0c8b3fc3b9e16c505bc85544181e0a910f988b7043e297b878bc287e0cc30e1d430f238799c199e0a430af782cd419b217953b0c87dbc620a0bb90aeb8dc246a9e0a450f2285514720d6187a10385e143e1a1f8335039921c133a159d0bc385e9c2dde0cd90bca82ad4620a2cff0b6285b5c2aa214f51b8482a44192a4b8105715921e2f0a71070e9a82cd461e20bb10fd882a1c96260cd90bca8dc2459fe16c505bc823e429c60ae30f7185544121e1cf70e7185b8c13c60a910419832cc3b6615330be985d2c5ca25d330a9b827a44f0238810fdb5c41e91e247791b8485e1429f20b79046b8795c29ea5c933e3887e54bb1224bf35385a81e2f0a154f062782cd491e2213aa103c55c42f0a17953afd8581c2c4e1ff10fc7833644e6a0ab50e928cdac59fe2cb10ede8326c153616c5047c85f2c10561d51052d831ac12b615110ff2821542c620954a9fdc5e1ce9761d6ea1fdc816c6e1216fb3b0c87d5a9bf717450aa85d7ee2f0a21210a7c95bec156a76db0f37875bc166a37090a7187b8c4da21ce304f19ea24101653b0ab7dc7d5c156a7edaa37dc5e14b62617850562853e4edb61f56a97dc32d4f7760af906038581c184e16270ef38263c2c9e154f0667971ec18c2667b0bc282ee4158a16c50a7c82de411f21557040782ddc14c216611b848538c15c61ee30bca8738c2dc609e30419832cc3b6615330be985d2c5ca2517b061b93a4cba660c850ae88b802a2f72cff19b5925b42aa215bd1f4082a443bba2c4104db599ee2f0a0a5918828555c12b21e59061b826dc2f2a52810b6293202b8f717850e7c85e14b62617850ab4859e4df760a590f2c82564136e0c370bca8cdac2d8a496d1f405beee2f0a0b79047c8203c16ee753b3b615eeee2f0a4f1b0ab483364db7614fb0fa39ec6a87771f0b19178322abb7709950b0b5b6eeab7615070a939ec6aab77178505dc85b14168a08c505bc873e411f25ebb05a885dec80c57ebb8bca9976abd7759db31ed958ecc976098704d3952ec12dd7abb8fb7875bc114e08870a7b9f2ecb5da1e0d39805f2ee3cb209590bdb9976c126d74bb8bd392862a9771595250c592eeca7649db0600855c48e760be10bc38221c17f615953de497fd460de2fa32cc08b944bd9253cca39ddab6cd67608a720315acee2b2a7bc90e929ee6cbfea2e513c368256480c668cd0f635d4ee148a1e4530a8594ee3c8e1e670fb785654761e6f230e9292974c11a76db136988a947d4a28851f219ac6aac775cdb296d8265493b64a3b05fd9ee6a94770c010ab896b6cd07615e10ef087fec8bb617953c36825443cb209590efd94a0413f5683b8bca9018c3f8e45db3c36831143cb209592579967ac2b8e1ec73ded91d4c7d017bdb8a9d874ec2f96082b32b5821eccaa563db85038289cf09217950f2c825643d6e083732edcdbfc54ad45db852292bcc5ca159db86309476c93b71ce105bd9018aa3b756db2f6d8221cfdb715953b6d57b6e2f2a406304539db6e761e2cb0ab6dc2654a5b64adb3e6d96b6e2f0e6adb8bd39018a95b70a0705139018aa5b7098704d39018a85b7080b1d275f36e99b65cdb8f238799c80c54cdb8b308dc2429c60ae30f718578c91e21ce30b718278c3bc60bb10ed88294c10660cb30ed9821cc16e6080b066582d4c13661f930be985d2c11662e5122ad9556cf73608290402974cc6545555b8ffd974cc17f5455b8600855c4d0b6415b0ef087fec17f672d33ccd5056ef73609710bca9f16c3cea1ff5222d877c414920a910aa8876ac2f5617cb051585b6c2d3620f0be2dc7434d90a15253b49828ac2d3609db10785116e12e21f830f3a8ef92d0b709710622859143cb21f6924cd879d42cea1ff50ef8829241522799b2dcd9ee6e178e4062adcdc2234107238b90b6c87734e50a0cbb0f5d85f2c3c5616db0f4d85734174a179504725e66e180215710af09aa6a93370c0104b8855c43f061d0d047a87bd42dea1df10ba185a2414461fe1314d87784d5371dfb04fd85e54a5021650b14ddf26c178e74e4be4dc78e410721e7d0b6c9e86ce50a0cbb055d85f2c105609eb0b6d826ec3cf675e50bf582fa47be23662b78ddd5c414e14f1b8bc2884849b12178535899ec6e2f0a16c520315ac6e2b2a1d250eae9b122a63779530e9a88484164e17270bc282ee42d8a0b450462853e416f21cf9047c831bc139e0b0736d887d542eae0baf053782e3c8435761b84468210c2e060b031b125e86e1086153b059d85f2c145609bb0b5d8a9d284371707060b85ebc3b1e1daf047b8583ce36659b30aa2831142c8a1e5904ac82edc3c6e5feb05ca9d14abfd71f8304d78265495e64a0b3f399acac14a20c512d95967aca3d60a230ba185bd4dda21d0d0ae58772c3cea1ce30b7185a4c2f26404aacf5c202c39c614e305c99542aa3d70c0104b8855c4111a084332b585f2c10d61f6b05f58796c2a760cbb1d3185c64f08216bd0b50832a43bba163d0e7e87ab4184617831b7c856ec2f7609fd0bea820ac2a56176b0ab5855241612170935b59012c3be216930f7a8738c3a1a167524045adae172617930fc98738c2dc609e30b4985b4c19660b130f718542cf2d5656b8fc19f0cc1085796b8400830042ae21f0d044687e0c1086086b0fb582fac3cb6153b065d8e98c2e3278410b5e858843d4216a104d087f241952163d0b408773439fa1ead061187744129a38b90bc18dbe42b7617bb0438878e4175216750bea820ac2a5615310b11873a42cbe176b0ab58564416be17ad0aa487e7c17fe095f05848237c2bfe0adf04ff8577c2dfe083f0a7f854fc3efe0cbf05bf87afc2afe167f0fdf856fc2d7e1f3f0f1f87f7ce156085f04c48557c15fe08ff0bbf875fc12fe0c7f05df876fc137e1e5f055f87d04167e179f051f87d7c17be1edf0e6f5c2ae100216df04ef82f7c39be0a3f0faf82cfc2f3e0abf0fa0826fc2f7e1e5ead95c317453056b2b8400830042ae21f0d04469332c18ba1f5d05ae82cf4c0560b930fc98738c13c60cb304058332c3dc6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x92b109882de411f21f0f0afb901142ede1d95196b54fde14b26176b1fbc7ffc10dd43f78bc287ffc177216c50462853e416f208f904eb87c3c2bee5ff520228b9442ede6a230eca82564116e6ef78b88927729def0a792ffa8b944f87166f78fff83184938647770437913dcc5ee6c79150b58bde3ffe2a170f71923c413c6176f28a99424c42a209eea27bc7ffc78726b231b8485b6c13b615db247885f2c1456152b0bb7876543b56096b0495977728eef1e950fff821bcaaee6b230b6d8276c2bb617cb0515854ac3b56096b04959f9daaaef17850fff85b14c8f20bcb04ca85f2c2ede0c9b1f28585de2f0a1fff2d3b5f9de3ffe086f0fff87a54bbba55b8ab3bc5e143ec208c90fa49a862b4ef589322b382d64116d7277934b82232a4ef42d30402820a465457c77860085e14111a08e3229b87714184a0a2504838741c124e1fe70f478563c145e162f0a97874bc195e0aaf05c087d34b96e0cd935db96ede2f2a15ceb5dbc5e14ee261785215b82ee42d8a0b79047c8283c3eee15cf055a875942d360a2b0bd582cec3b7a0c5d3d5b858dc12b2080504149159c18c237090ea88538c3fc24d70bd5bc7d7440a665e50fe782cd491e23709202250ade163a15cebe5bc25648acd5cb78f4a85e142b9e0b1d3b89855a42f0a1679066c85e14168a0b79047c8283c3eee6f37055a87592de6f0c9b0b4d85f2c145614eb04f582cec3cd21dbd04ca8814c179e1de90b1b85d7412b20805247a9159c3b6e6537b3d88dc228a6f178504468210cadae169d05ce85e7410ba17c30fe182e1c3f0e0ba70fd38325c129e092f0bf78327c3a9a0bb905628231429f20b790e7c823e43dae170f04fb9ff5c3d2a09bd0a9d85cec2f96152b05e5859ac3f566ed70fd75ff5e3f5e0b1d0b5e854ec3a76173b0be5820ac2a560bcb0b35996e43f561f3704ac9ca8c100a37090bca9777429c61ee31fdc82dbc39c609e30522923c410660cb30ed985f4c2e960bb12e995bb5ebbba099505b75db5e42621faeab6bc55c41086531b058e9095c3d6a1fb5043a8208c3d0e15870f538569c162e0a4f061787fbc123e151f0f5885e1419b2179537b69f55c2f0a0ab519b582ee42d8a14f9047c99db492da0ad70b7b82bbce2e25aed04ac87964166e3e81043b5f55e12e21785063082ad4620a0ad70b3c8dc2429c60ae30f718738c2dc609e30b4982d4c3f262cff0b6282de411f2155133b68743c2dee0a91057787cc414e215d12d235895e2e621e60a12bc223410867b97063e829f41786094704b382d3411861795382b82ad42f057057865d82aec2d7617cb0415828ac1796166b0b1d85eac167640a337765ee5e10020971297d9925c11020b510ba887d4411a21cf1057885bc42ef60c270ed38299c194e0b350bc282ee4158a16c50a7c82de411f20cc70be38771c14e216930f498264c39c616e304f18774c3d661d4b061982acc2f66330917288271cba667ebb0b635925e10020971228b873842dc209e10f78827c416f60c070ec38291c190e0b350bc285e54158a0b790bfd9d8643e0e14f504ca9d5c4c7620c61055a8836c2b7a1ddd064a873ccb2a60af2a28bd305c130e09a70e8b8593c105e1cef0bc282cd4f42e4e170a7c8335a9c2f37090a718738c2f2a6a17216d5e85ee42e1e95350bdd864132a096eb90bc5e14749e0a0b04f18264cc7620b790a875305e12e217850fc19979c15f216f90f7c8281c144e15e70b478250c109e0b35066c85e54ec32178f0a7a82654e7ce17850b62853e4c7b60956b9f3c5e14177214f904ab8dc2429c61ce3040582c342a8a2096b2f3c20043e1a58e7056485b2429f61f470ef38225c2b2e098d0bc68245c961217850fff82cd42cf20cd90bca9d8642c2e0995298490eec2bda14e904ac879643ece14e71b7f8ad5ac9cf09710ef8874c44ddd58e7b9e385e143d6279670e9a82cd4b09230f10be782a1c2bde0c4f2589855a42cf217953de4879bc19b216c505bc823e4121e1cf722ed9aa8c12b21e590a9b9976c3f6d45678bf49f44af2cf17852d3382a9c2dde17cf0543857bc189e179505dc82de411f276190487873dc3cde45db3e1c5699e2f0a1f0d3fd39669c109a154f05468563419b21795188294fec2dae0bb905bc823e4132a7ca3058787bdc8f8615451aa794222ff4f17850f8687e0c149a17bd0fde821f43c8e1e67066785a343b1a17953b0c8c41417720b79047c87dbc2bae7ca30447877dc132a605323e15669e2ae217852453858242a4e7171066c85e54156a310505dc85b1416f208f9056387f1c178e1f3131d897fd42d2671310e7187bcc2be61f950a7a87e0cd2e27b2704ea85a94140635a12c135229e904e3105205389f947d2940a78bc295c9c2df61d5738b885e54ae255727909085e5429ea7d26bd93dc5c42a1a080b05058738c13c614e305c998de2fa4f17853f1387cc4824e7171229382de43ff545278bc285b1416f208f90abb909b4ec327c393e5d5049e8a321784bf13c20043e1a16710b498264c39c609e305c987bcc2be61d4b05058b944439e5c270be2820943da95c278fca87b542d4a0ab50bc285b1411f209952c13deaec3a4a4378a413c5e142c0e098f066c85e54156a336b05dc85b1429f2496d0aab9beec3cb2095904db8fa04186d73c784b885e1418c252470f4a9b31c2c0e162704c78313c166a31050aab859e414c216611b848538c3dc60cd90e718278c2d261f93055a8b3fc2d8a0b79047c85544101e0b77054887cc414e215d10ef88321454f16cc7ac6393d1c2f0a0cd9055a9db6c132a08a6ac63dc28cee021dab0fd585f2c2a5616db04dd85cec132a3d70a7a3c2ad4ec32474704ca8773a8e8f1785066c9d864620a16c505bc823e4ad46099521fd91bec3c1e2cff106d8effc92da14e305719f2ec2aa215bd0ede87f8439c616e305488777418ba08330a998b1045f0217b71f40824dab48f1df1057a83214149172478f98829c2a48f08010f869ee1c2f8a1fc504128541c2a4e098f0f1787cbc2f9e1785055a853d419b2) (ReplayFast.packedGroup 6 0x33f2b1dfd36fc2ac60a172edfc7ffc817e086ea6dfc2654837d75bf8f8687e0cb6f21ffd05fe825342e86167505029e212a37f1f0d2b9f87e0a837f0b8f0fff821bc14de0baf0fd785c1c2e4e6cbea35fc7ffcfc7e0846ad5fc7e0c149637430f255cafe3c16150b0e718278c1016174b31c05b2fe142e0b0705938573c60862823247891cfc817e1e791a848202c39c67f3ea05fdf1dc2cdd7f3f8bc28affc59ee1e8330048dd4aae7f1ffd05fe953e28e7f17850b3c8dc24158a4b3f8f629d2e2e67f3709273c54cfe50462bff16a187a0c101625212e7c534fe10160a0b0e718278c3c16793f8f25964fe59ee1e82b49fc543410161ce30af98b1fc3ba9413f84ca87c1afc7f7c770aa3578fe84f21e82b71fc53d449860b0d167b8202c14161ce304f18752c3c9637ff2e7c87a0ac47f0a133ff88584af87f14f504ca9ea2491e247792a1fcdc24d971643f842182cec3b7615bd1b4b876f2907f09710bc282ee4158a16c505a28231429f20b79047c85d9c13ce16e7050b82c74fdbe08e704029f2dc12b20c611b848538c3dc63fb90e718278c110a0c85041987e4c2fa623c519bc877c42bd2320b0f0b5fb7ea73e17953c9687d7485be1e590e73923d4b9be17cb0add933d410561791050d82e6285bf672d06309337ab9bf084328af8308a99bf084333968dc2429c61ee30e718278c3b66174b33af859ac2ad617cb0a9582fac2f7615190fae9157c1845675f8ab88210c82be455f0611826ec2b7617cb0415876ac2a76093b0aa8875442b7a1d113e44854f28abf1f83055185d0c140a33690e739457e91ea163d23c45057e2ae20a23307a8cde42eea3874bb2fc5e143ffe7c7704238219c3d2e0b2f0b979b43c166a09ef05dc82b142d8a0b450462853e416f21cf9047c8275c3e1e15f7043794e7cbf3e08b738c79b67c97dd5f9fbe5b82ec46e1214e30f718738c13c608330659876cc2fa6174b2e9954e7e148a1e450aa28fee46e126150b6cfc5e143f0608430fff9270c177216c505a28231429f20b790e7c823e43b060b8304eb87c3c2bee086f3591830742a3a16db0f6d8276c2bb64a0f0be5820ac1456152b0f4a8765412ca16650ed587dac17d61e5b051d87eec14360b5b049d825ec12d61dbb049585dbcbc9e154506228796414ee661f150b876c414c217690a7182b8c3dc61ce30b718278c101609b304b982bcc2e9615b9220f87d0c14466d81049e85d0c4662541f060185a8c2ca21da5054882a52cc3f0c010ab88210cb3d64af3220f87d0cdb02093d1e109507c2ca20b910bc891af42c81541fa7aa8786410b1441f8600855c43f060843061187b74154645530ba1859d43a1a08f51198824d43b3216510488874442c820ab1058452fbe1802088d0fff92d3cc8f25d6f04dd856ec3b7617bb0be5820ac1456152b0ed58326c3cb61f5b065d87eec67560a1b05ad8276c2ad61d950bb79793c2a8a0c450f2c829dcc99e7b6f2cf592bcc9e1e70ef0ac1873f48b0a15cd0bc882e942ca21f6504888295495461640b877c30042fea17833b0d87c943eca17a5041a859043aaa1e55041887dd2f6df2a170ed882ec429c60ae30e7185b8c196609b32c97575be10861fff3f57832ec157616bb0f5d85f2c10560a2b0f15859ac183616db0f3d85fac10f617ab0f4d940f43b2a176f2f2785514188a16450f2c829dce0de2a1705d887da429c61ee30e718278c1966080b0ba5878e4df5e1e7d3ad78308ae0df08432cf592bccdf5e0c230a7e9d6badf5f0c01044687e0c154617430b3a8743446621e3d0ae687c943eca17a50b20824443e5216510ecc82462eb5f0c0104469b60419ba15cd3821822942c820b910b34859443c320b98bf57c7c34111a1f83042187ffcb67a1d950bb79c4bc542e1db105d88538c15c61ee305f18738c2dc609e30bf1832cc10160ccb04d98772c2e961d0b1728964bc9a5e472f06118288c29fa17430bc185bd42e067d8534c451cbe3e1a088d0fc182a8c160617430bc1859d439fa1d0d0ae69b21475dd4d2f8b6d8276c2f960a2b0ed5825ac9c9d592f8622859143ed27284b897c30043f0608430fff9176cd4460c450f2c967ac95e60a7724e785b6c3db609db0be5820ac14561dab0fb582fac19361e5b051d87eec39d60a1b05ad824ec12f615eb29e78560c39fa14fd061187b74154676fd22a985d0c3eca16750bd2874342c8223310488876642ca153cf86008210c2f0617030581824f418466ffd36c0822942c8223b905c8878642ca149cf84468210cb19e1fbb043d831ec14f617cb0415828ac3c5614eb04f58306c3ab61e3b054d8556c3fd664cf0611853f42f0617030ae6824f43e4a6ffcb267c223416065b4f0bc15633e111a084327879213c18461e7b0abd875ec160617cb0515878ac2f060c9b0bad8786cb69f1cfd3b7e8ee12969f1fff05e587f2c1856092b0be5820ac1456152b0ed58326c19761fbb04bd825ac3b7615db251487a543b2a176f24279793e9c9e45db3b615393e2ae21fff150b876c417620a610b308538c15c61ee30e7185b8c13c60a5305a987e4c2e967b0f0fc282214190a445b053b91b4c6a01484f8fff85514188a16450f2c829dce71e2a170fb4876c4176214e305718738c2dc60cb304d99ca12e71f088d0fc18210cb3d64af327878308c15460b030ba185e0c2cea1cfd0e86857343c7a2330b8c7c210c3ffe0c61109887d8417960c2b049585f2c1456152b0fb582fac14760cbb0fdd857ac3b7615db359196cf43d2a0a510eca8d4e42ede0be922ed9ce0c188a59eb257993c3c18460b030bc1873f4e4ee1edd0b8c53c3e111a14fd36c085e0c19ba23c0bd87c25c42ae23fb90602877c417122f09058482a443a221650b687c5e143d6266f73a0787a54158a17850fff82ee42d8a08c50a7c823e413ae15f72ffa8b944d4460959045b821bc3ffe4a0f35919bbdcab714a0f8b6d8276c2bb617cb0515854ac3b56096b0495940f2e81f17850fff98fdca7ee43f71e1c9ac8c2cf216db04ed8576c2f960a2b0a95876ac12d6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x623f23bc8c10c504648f104058302c39c616e305c985ccc3a9615cb0f898594c15660c730bb982e2c159608430bfa87cd5f98208e5064d85f2c3ab60cdb11587ea862ae2088d042185fd5a1420a7d0b3e85b0c3bde1f350ba4825e4132a3509311f823948ef230431411923c410160c0b064d8738c2dc617cb05c985ccc3a9615cb0f898594c15660c730bb982e2c15961d5b066dbf3043c6a1e4905fa742862f0ab7c1759085d2412f280a184ca8d424c47e477918218a08c91e2080b06058738c2dc60b930b998752c2b961653055982b2c2ef20b7769a08c72bd643cb2105dca548396430c010bc285b6c2bb64a0f0be5854ac2d8a1ec50bbc876ac3ed60aeb064d854ec12561dbd0aa8875442eca1fc12974654862e92d2210be58326c2a7608e50f9a826546a1247791411923c410160c0b0b058738c2dc617e305c98754c15a61dd3049985ccc3a961f13061982acc18e6177305c582b2c3f668a2106158dbfc145615370edd91424efe22c0110a0859643f6d8a218bc285de43af2d820e910c2f2c2cd614eb04dd8d58c580217850bbc875e55f82d821054d85a6c1336082b0515854ac11d617ab059d87baca07a15512974876f3b0431f0d044685d9475a21f250487873dc2b9a09951a84856b46086282304058302c129a1ce30b71bb6056881afc1860087a04114a89c10bb26df066fa61557046b85d243e6a09951a8482394f4da20db167f91de4504648f104058302c2c160c9b1600856f43b7a72290e7185b8c2fc617cb1e328315c17261d5305698774c126617330ea587c4c18660ab3063985dcc17160acb0fd98295c8a1216593bf8627061802088d0b4d8266c1456152b0bd582cec3dd61d5110a092ba42b799ec18ab88210c3f6a0875057785d2412f209951a84988fc8ef230431411923c410160c0b0e7185b8c172617330ea58572c3e2616530559831cc2ee60b8b0565bf3063e6a08e5064d85f2c3ab60a35061a878c413fa167169a09a81329831e797260c5d254983d0c16260d2de46e1214e30f7182f8c39c609e30bf18292c2e961d0b167bbd503a18309953ebc64306142e0a6f05d785e142e9209796aa085c9c171e175704ca91de4608628231a84988fc10160c0b0e7185b8c172617330ea58572c2ca60ab3056587b142ef25359047bb4d0612e21f0d0fc199be43be269050f4185a0d6882157d04a685d0c3b5a098515f97d5063d065b7904c1755062ad263becaa0c30042ae21fff0bc087e042bc21de10fc38311c128e0a87385185c1c2f2a174904bc87cd594820c61047085bec87ea09951a848e14c8ef2530924788a08c10160c0b05058738c2dc609e305698752c3e2608d3063985dcce67dea41b2f28ae943b79ca418f28876ac2f5617cb051585b6c2d362881107870906941e28813f5d7f1063cf28440de20e31043e19dc418fc185d0c3bfa4808d620c7a0cb9f20982c620c5ff5a882094cda20ddc143e19d4418fc1877f4b9f21743052e899930883d0411190bc10370831d4b04658738c2fc6080b062988c845a85f04196e78b3dca67dd0418fc98314c13c617e30a858dffca0fe08cb2e7c77e062f0a1fff066c821bb5f034a1912b98a2042db615db0be5854ac3b56092b395671e0650462feec3c0c8c3ce37229d6ddc0c2654126ddb8184ca8783b370309950bc77ae062f2a7a6d19b5925b442823663062b8596414ade3818f5b85e54f4da336b24b6885037b032c716ec0cf2e429c59d81be3b85a7bdb031d4b05659d6fb9b03304314118b3dcef7e1e82eac0df1dc3a8d9581be3b82e7bcb0316d90ae8828e38b0308573c51920fbf303998148c085e54142d99818bc28558c128a085705bc823e413ce539f0b73646062f0a1ec50b3c85e1595020857050b82c74156a0b79047c8279c2dce9a810f0b94cb411ce7cb704ac8201418c237091fdc8221447899a8184ca901146a9e3708e540c5e143f0616c505a282315fc020c430511bf405310209590f2c8239c39ce48f50be582fac3a3637630f0b82654eae277bf15ff8d53c2dce1e7d1b848e74c127198818bc2bec05ae02df011b848538c3dc61ce304f18292c2e9609832dbc946fc64fe16e6ef80c5e143e1a43f51dbf85b9c129a15790ffe8279bae031e0b0e858738c2fc60be31b84895bbf6032cf70f768782c12161d0b0e7185b8c2fc61693062582f8c6e1240f90b388540c2a6261fefe80c25c42f0a4d3f303f941fc13c61f930eb985bcc2d962d4f04ca87394f6fe150d0a7a87bd43be252ff0e7185a4c149616830f41855f459ee16e70e85855e42fc609e705f19cbfbfc031f834b00934fcc0fe507f0ba18278c2dea1ff3058682654b4fd9601a6ff8b3dd180209590473a680418c290011b84668062f0a1f0d0fc190fd4587e16e704a6855e413ce0bfd2c5c8b87c2e8609830ea5824b439c61ce90b49832e42ce18c01a7ffbe0043e1a4dff1b848b3dc87ea2c3f1dbf82533f00314e30f718738c13c61db305f98202c3f26174b16a782654655d9001913f8785c132a354ee000c25c4111245050aba8265416194fffbdff8738c29c62c7f1b848edfaf7ff1f830b698202c1496150d0f5185d0c2e9609e30f718dc24bf114dff8fc18782c2a166d190e718278c132a0bf3040585d2cc8fe3bd2b0ffc25c459ee1eed04858542c3a1616e304f185f8c18961f9305f18540c3be272ff9b8491802a5ff08010f868538c19261e0b1b848b3dc87ea1e830b258252c2a9658b90b718778c2fc608d30ae98764c3ce21671065885c8439d225a304be858b46da17b7f840087c343f06080d0f118248c2d060a4b0b258252c2a961ce30b718778c2fc614e30f0587c4c161615d30ec98dc2459ee26af0f388230467c60cc10596873a4129a0a6d04b685a52b4ff1f830ba185bd42a1a647f167b87a0c1496154b0e7185f8c29c61d93383f591fe3c161d0b0e7185f8c2d260be3383fcdc24597d507f8a859e4fac0ff1d4b0ba58738c13c60a4b0a85964faef7f099515ff8d42461826008bddfc75f42afa1f0d0fc185ff43bfa) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8831be3b87b3be0637c770ab36c0c6132aa9d0e818c7ffd78a190318f8687e0c2f7a1fbd0b468763457a1bfd1be3b85abbbfa31fff066487a5cf8ee1f96e7e8c7ffc2f2a21316ee8877b3afa32d435c209454c10160c0b04f18738c2dc616b30ad9829cc13e60b930a8985dcc3d161f950bc2825e429eacdd10573bb7442af21ee6eee8dcc246dfe1f66f6e8c7cc4100609b8e6e8e17443f0a0a05060282014c9cedc410b0882c54650985d18fc1820e4187215d10abe99864485da9d1f8e8823ec2e8e81d0f8e8c7ffdc3a208470433a0743c3a3fed10e7085ded03a3d7515d687fb47cea2156957a8abb442c8ebad0d768e3b4416f6bad0c768edb44170ebad0db68e5b44120ebad0cb68e9b443d0ebad0d368e1b44180ebad0c368ecb44160ebad194118c10c91e2477961488b50c1016097945a86cb47c5a2845169288321bc5a35abf126182ee511a22d435c209454c181609e30b71827cc3be60acb0fca85e143e1a1f830ebc85de44046094d5a20af1043bfa08030ba1828142aed88d18400825c415c216e104f0858043e1a1f830a7a82c3410161ce30e798752cc109af518400825c42ea21f5105dc9bc6baea3fc41614865d47aa821756f3a8f754526a25abf126182ee5a6a248f123bc8b50df882080b45a8c738c17264c05365c74d46dc7e0cc6c9a8c200412e284510ba887d44198e1e79378d7754610020971058085b843dc209e10b008540416e208f1057d879e4dc7e72bf3ab8a854410160a0b269fa194439c609e305388324c3a9637ff28df832c342a31f0d058690e042dea0b4b303f85b8c2a66097305798562c1896c651044a821b42a0638812c4271946ca0a1f0cc328c202c18160a0b269f8738c2dc609e30ea587c4c6ffe5b790be8749462f0a08d90f8ea894611c217954128c7cd4ffd25be8de28c2f9c169e7c770b677b14618021fff0bc0b5604188df451be3b87abb68a35cf91f9c82c3328a37c770e8f79146f8ee1d9ed228df1dc153dc4518bcab090308a3156361487e1462f2ac8513e5b85adc941e2881280c721461802157106308dc2429c60ae30f718578cecf21ce30b718278c3bc648f10419832cc3b6609b30be985d2c11664bd5290c876c417620959293b8a2042fee0ad90b6d8276c2bb617cb0515854ac3b56096b04958d58ce3121d510aa882a3c661241e2cec8c7ffc2e92b59166c8c7c5c143ef591be3b82c7b6b23589352c8756462f0a7c77046c82f5b4b2317850fffa8a453322b9918acf853e413ad99918bc2a5604f8eed5810b4f87abc17de1ecf05eb82ee43af21779054785fdcecf28a910400825c4808a477924788d424c47e080b06058738c2dc60b930b2999be43be215310642829c465aa6500e548c7cd441e18a918e9a8e60c97aa54930bca85fa4b7d1a291a1c485e1385230c830b9abf2462f0a1fff4aa0a3444133e0c6704cb85d3c2e5e0a1f0f8f827bcc7ee0bb90562b62443d2a17497b88762462e921fff6448a930413adc8918ab4823843e6a17850fff85b143af217790f87857ddbe2216ed480877c4659fe4a29064d85f2c1796647955707dc466a12623f23bc8c10ca612282324788202c18160a0b0e7185b8c13c60b93056985ccc3a9615cb0f898594c11a60ab3063985dcc159617850fffa584413aef4610bbc857db1a23178504468336518220ccd056687e9c3dde0bb90ba487ebc2f2a1f35650885e94132a350923bc8c10ca612282324788202c18160a0b0e7185b8c13c60ad30ea587c4c11a60c730bb9b98443dae9611e6c09ccfbcc230c01047087c746f86153b059d85f2c14560bcb0b4d8d8839423b2110fd7823854421b2118fd787cd584221f1d5108e93043dadc2119be18fae411c9fc118a9d85cec2f96152b05e5859ac3f566ed6c608c3004111ac7e10612828943c4a158f0b1782abc3f9e17492ddbac045c021e8118f38859c43da21e3113f987553602315cf0f8ea80432023099563c0780470022a01185ab879e549818011dff0823842b9dbfe18ae7b7f862eca1f35064d82a6c2d3617cb0415828ac1376095b059d8b005d481c7e1860082235218217954a60bfb842b921dc9046385f9c3e2e17970a8b85d9c3e3a08e10ba487ba415d616eb0f7585f2c1456152b0b35826ec2f560b3b04cd8d58c580215510ade82a443bba1f350a7282394124a16a504ca8d42410160c0b0e7185b8c39e61773054a8ab0ced25fee18600a6b8418c208e10fb0875846fa60ad70eeb8555c158e174918c885904132a36ff1411923c48a120c56cd70f2e8559c28da0d570cd424c47e477918218a08c10160c0b0e7185b8c172617330ea58572c2ca60ab30565bd18359c3178550708775c2e92097904ca8d424c47e477918218a08c10160c0b0e7185b8c172617330ea58572c2ca60ab30565bd185c1c3177905fb683862f0aab61056b85d2412f209951a84988fc8ef2304314118202c18161ce30b7182e4c2e661d4b0ae58594c15660acb7a3085de42dedab618bc2a9185f2c2174904bc826546a12623f23bc8c10c5046080b06058738c2dc60b930b998752c2b961653055982b2de8c2177905e36958618462c011c90856f3f2c3d96104bca1983b2c30c010b6d87b6c13b615db0be5820ac1456152b0ed58326c2a76089b04b5824ad5cc20c4f0bd287cd46c41ae618600822347c3e35630ade925b42aa21f6d0f9ab198617420864c330c5d242f0a80a11f0f85e1568c209951a84988fc8ef2304314118202c18161ce30b7182e4c2e661d4b0ae58594c15660acb7a3085de439edf461e9a093bdb68c31f353d368836c7e025be8d230c5e146fa6155705638235c2e921f3504ca8d424f4da2cff23bc8a08c91e2080b06058582c580272290e7185b8c2fc60c5705c98754c15a61dd3049985ccc3a961f13061982acc18e6177305c582b2c3f6616c52284bae04efe1cba18b7687c746fa6174904ca8d42460862823040587a0c13061ce330048752c2cae51bf38c48795b1b430c010ab8a7b05f5420ad10b6883024154e174904bc826546a12) (ReplayFast.packedGroup 6 0x1556faa4e3924171e37091c298b3dc89f20c4f10a882a6c105617eb61b8830dc12b2256f195f8738c6be67388e8a4f89243d6a1ea7058b830bd24920ad705d785e55ff621d2543248dc251c9314e30f7182f8c39c609e30bf18202c1496db08c324ce14c59ee44f90577885443e6a0a9b04158256c7cf21e7d75988260b2493156941b87892769129c490ed78273c182e80097884771262ad28408ce24c5e15689215697404a10242ef20af6da24c200412e21f834f44a5e24136a0bb50b538745c3ee21e43066b8e93c10160c0b05058738c2dc609e30f058544c2ee61e8b04c98274c3c964e173ad8879c412b2800904b79a2142e821610cbc4c20050f1208814004a60230f13ad897dc4f6e2500121f56edc4c5e15001217950a7b8585cda3247b1167b8dc2489f21e6f0f9a85b143d8a15793e5d93a343c1e76b90bdb6b626100217850f86aa744159216c90f64827243c02098d6be88245c3e6a3509060585b8c1866179519b59e9b459fe2c010b629c8a43b7a3bff0fb3bae0418ba1fe1060c67a2610021f0d05e285f143f8a08250f13820bc171a80090ee785e546a12080b06058582c39c616e30bf1873cc13161d4b0bb987ecd4512f4890be768a263f061fff7038853d45e420c4336dc87c54107a0c995ad887513e913af090bc26d226100217850f86b18256212bb0905e285f143f8a08250f268789c120209cf40048773c6a12080b06058738c2dc617330ea582acc2ee61795738485f3d5e131f3519b58b3fc2d8a1ec50ade9988c3b79e709f038a8ec51b620a0572c09e46376138009558476c262e961d0b167ba6cc3561389096984a602553a2c4c10fab74c26100217850f8682b242d921ec904e482d1c3c02098d0b0bb5f44122e1f351a848302c2dc60c330bca9e9b466d62cff1600876f4e45216c5062e87d9dd7023014c484c305de213a9d104d76c42612e21f0d0fc1856d4176a1d1704178335c749e4d3f04058282c39c609e30e798782c6ffe1d7d04a6859b410da1714e304c25c43e1a1f830ab4ba025081209b50eda82ed43a2e3a4f04058302c14161ce30b718278c2be61e0b0bb98792d0012096f0ed7b5024129aa2511011873bba8131f0d0ebe8260c3f9a0bcd04f2610261002afb10440b7fc53013a9d10f937a0263c4e082f41b87202610021f010e7082dec11f60c07048387a1d6fe280098bc282e543d8a8780eff8c7ffc16a20c270f5382e9c10ce166779986dfc6100209710b80827c5b7e1a7f1857c8779c131e164f0aa7a57c3b7e3a9d10f8366fc63ffe1e97060f85c7de3a2176ef9f8c53ec140e150704c385e1dcbe20886e1f8c55c506e21d090ef38263c2a9e0ccf44188320c2ac695f152f882384171d95f18fc7b97c62e6aa9d0d2f8dbfa4172aeef105e5824ac2f96152b064d8576c76be0b8f0bc28749595221765062785a94a2a609e304f987e5547621d7904077bbc618021785044682e3c3e3a0bb90b6287b142ef21d7905bb8203d11e217cb0acd85b6c3a4ad8f1054d85a6c1336082b0515854ac11d61f9b059d87bac3b7a15bd1ff187574186e15cd0402823b4147a1ee90572826dc155208850b2c85f04506e0a75060a763c642a2f771062787744e2627246c478c76ac3ed60aeb064d854ec3b7a3fe3793885c942eca16a510a88313ca2a6a3b104f1827cc3f29f771840085d9442a216a506279454c13c61ee304f9877cc2d021f950b988c50356e30c01044682e843f421fa505cc857342a7a1d5d0f5e70dc611ba2e12c1b8c55c41086afb10bda831d4162e0c2f0ff78247deb22156377d88a1142f0a088d05d7bfec42b2a16c50f6285de411c282710e92a79c42f361f9b0be5820ac2db60a9b0e9d85d942b7a1dbd0fb68f7033ce30815060a823743abac671057587bac2f96152b0b6d8266d30e1c6718600822342a2216415938857342db617cb0ed587dade4e352e90aa86c9c614d21fa50f7485d9415524501054d609c61802088d05e5824ac44e617cb0a95823743aba1f6b05758326c2a7615db0ae6856f411da1f6d0f748e37c2ec99871860082234102a17650eae857343f4a61530b20641c63dfa0b54f038c7e0c2e861dfd1660601c62d6abfb0ffd8f87442addbfb18aca8b2c43a4a4848f7d8c320c9bd1afb1840087c352b6217c50412878bc3e5e09010e80aff441906156304e787c745e0a17857ad887b143af20c0f51d885f3d7b621f353f6d68ec6a2a61f3104f1877cc60c1bdb18ee791de544a217cf311f87984c7618db1a97c87e0beb630c6119286d6c62e2a1f190f8a656c7336285b12edf8320c730585b18f8e85cd4f8ee5ee32edf666c7ee6281b10b318258c2ac60a450f22825142a8a5dbf0f8e85e54412d81b1c558a9145bfa27c777998853bc91e247794ec8976245a8609e30405827cc3be61ce305c982ee4d97217850a7a87e54d4e21d79054762ac610021f0d665882b242d9209c9044b87804131a0c171d28bccc42c2ed7d151288245b99631f0d0fc1ae2c43d3a099d0ace87674151a16436198bccc43addb8b1f0e8bccc4135e1f1d0bca82384b9266d190f8687e5504a21e6f2ec48278c3be61e4b101182534177217855a208200d1e631d790f077dcc7c8a2156348188278c3f260a0b058685c35b662f3310fb776cc64c9e0970cd98d78fc1305eb3185258c8bc3c95cb318f419eefc1305f331a8c49d623666308dd0b888cb4b266315957198dd864a0f2af80e198c5e1417720ac50b6287b14132a17af0bca85d242e6a354f5298bc4c412b21e594618694c62f0a16d70ebc823843e3a0b0f412885bbc29ea08030f9893413e26337095a1885bbc3e6a9e311e7785cdc941e28813d368cdac7e019e318bc287bdc2af20b0f2c5cb68c4172617930e7185b8c4ade15330b768ad3c9d1a0c76ed18c200466c61ce304998ad3c18ee4e8d0b768260c11fa0b8b0bc587e2c2dc609e30ef187b4ccb1216730b7482b0454698c318b9bb114418edb4318400853d45e420b0d04d28202c141616810e718278c19260b930e798264c789d)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9db0be5820ac14561dab0f2d87eec16b61dbb0b62875441086e129626082a9c178e1f35141f8255418461fe51c90884cb49331f1d0b93712662f0a234505dca82642ad21d790bbc87f1c178e17270e92885442eca0aa70b52b146341330ac70b9388545c2520aa6df8cec0c4114ddf19be3b8759b3e3317950b937bc6610021fff4d8c85c0411f6090704238591c8d7efb190f4a82e556fe1fb19ed8cac0c43e0ddb19f19882c1b363317850fffa0064133e1e9704cb85cbd20320c8331fbac06510321d252849b446413ae265f393c885442eca09ef0b52959e43af217790f87857dd8a33f919428cc53d5fcd1f9198fc1b2cc414961ce30f798752c3f2ae0710621853d528d1d119844687ffc2ad21e797094b130413de15f710a887cd42dda0b6505b685e95743217850fff85b143d8a08c50abc87c3c5c3eea18dd0cc22342b9a3463064e7a8661802088d0f9685cb5c43216410a88828c4719de219842187ffc17960c2b0be5828ac3b560beb0fdd876ec3aa215511ca88d9bc50260c230a888c3fc116e0aa305c485e4412b23171053b994dc4415c8199fdc8dc2310331fff581885dbb60331e950ecaa6fc320331fff0acf976fc156a6d0ec00cc223547d2dfd157f4a3fa4139af450d7f4c22343d9a9580c7f4c2ee5e7d27c7749f482f5c2cde17957198853bcecf248f123bc8d42410161ce305c98dc245b55f3e98bc28215c29f2a928c9f4e4925e6627678d1f4c20043e1a0c8374f483324159216c90ff38765c17720c170bcab8cc42c2e09952984b7125e0520b670b768a20429d24a0f30c47a7a61802088d6c94a1ba4148215c90ee485e5c3b0208cd5494825e4142e1f1d781487ba4132a0aeb0f758785c2f96152b0e9287c6c1336176510a8821930dd30c010446a6da4184a0a250f1282abc2b02174d04bcae3a43f9e15710ae7b98a43e6a0b5705b2b13041936169b686085f2c14560bcf0b358756c2f5635630aa88e5441612164904a4828d371d317855db4826542b9e0bcf0f58b84a416ae1f1d1fbf8326c1536169b0be5820ac1456166b04dd831ac12b608bb0bd582cec6ac62c010ea88e5443b7a1fe50baea1da62ef2163148386eda7339216ed529466da74f5215697d34ac0c411de09af0f8ea094417721e6f136887c34b1e214f760b4a98a489f2cb3105258592c1296154b0e7185b8c3bc617e30b9987bcc2be61e0b05598784c3b261f9510119a9c4129a16d90ebe8ba143cc209a54834b9ea382d317854798bf9a63e6208037734a79a6aa0a0a4af734ed1042d06cc290abe87a949df2693f0e7185a4c17e6080b6000829c3f4d3f331053787c74a1261d2510a885d943bde16a504bc853d5a8d29c290f988200d94521dd50af98738c2d260bf304058292c14e216830abeb0003a8d3e0e10bc2651a612e21f8305258792c39c609e305c987bcc2be61d4b050587e542e86150d0f6a825d459c59069bddf8260c1496164b04a58738c2dc61de30b9987bcc2be60ab30f0985b643f2a2e85312b87b53cf539ea90f4169ea62f0aa2a90b72a26a414de80090b7685d5c3cf216c549d4878dd8982c3a9047b64ea611bacda90b9e9b96387531f0d04acb5c05d55217850abc8583bdb530bcb0b358cb5b9b5317115ad48ea4c3aa1b5a98446823750b5209bd0652875b444c585a98b88875443b560bab0be5820ac2b361f9b5998626a7c66250930eeb879e43a4a3aff7f5487cd5c2521deeff54cb2c416ca16ed475467aa614961ce30f79857cc451d8ea98bc287c35c252c4c10ef782fdc2f4acaa9055b82565ae0215790647baaa65c3e9f29110572aa611ba17110ea8876ac2f96159b0572a50a34553b929581885e1411de1f570f3cb84a589821e6f0a7b87cd47c3e16c55994bc2a51c92eb317dc48dc24130628812507824dc12b271893e6c8b87c3c1df0a9e8549c6243c1dd0a98f868b87d6e5228812507aee0412b2220b6b80a7ca66e1214e3103f8738c129a0a4b12c16dca666d6496d167f9e9b42b7a7cbb39148554442821ddd5dc082a442f6e220b16208a4cc6e11b3298bc285bb459ee336b24b68b3fcf4da090b0aa887b142af221410b7182a442b7a7cbb0f0785edc2a661ddd1620694a6da32eb310f41a20a41305b929cba8826bbb2531e950bca82e55e211a9298600822342b921dc905e485f242f2ee7c8f094f41055c522cf70f058742c39c617e30b4982f8ca87dae29d3148dc2489f18e298600822342a9a1f25633085d93cc531f1d6ff0698a629c61ee305f18738c13c617e3052585d2c3a16ac40e514c54345fbe080af914c30042ae21fff0bc087e04121215090fc38311c128ed4290b7d670a62f0a1dd70ebc8323b98531f0d0fff825345a2a1decea14cf87cc5259429860082f2c2cd65ddd0b2082eac2a22082b0fcd82853d0531785046c87c75339188298a7aad143e0530c010446b202533920cc90ae487724179217c90e7d85d1c118e17e7040b85c5c3e2e1d816ce4b9f24172aa7c8f3e4fe6042ecda7c9842187ba415d616eb0be5828ac3d56166b0b8d826ec2f560b3b1600876f42b7a643f046e85d7411ce0c230551858f410c61ce70b2c8d58c2aa23d410fc8876e4171209e718b8822143a8a29f325c4876cbb393a9d10f0b667261802088d466487714184a0a250f128741c3a4e1fe70ac7828bc2c5e0b814f64aa744179d9ec9842185b94172a15cf0bb28326c2d3617cb0515859ac3ab609bb0bd582cec58021dbd0ade990fc2eba1ddd0611858f43f4635630aa88f504152215350fe7853d4161a080b0e71855cc39e61ce5064a633262ae284c9048485425e7e20b953b808f87c63ad84c98ab8b4d2416a216090f0487d1c2a4e09a74fa4855a51c92e0c954e88229bc1930b9511a285c9c42a2205b05539c4c5d6919f49856385c9d6692159511a285e143a4a21510bb282a9c2d4a515304f1827cc3f2aa3b10ebc87f1bd6936cb91f6582e4cf512263111fc6cd275da208a6e9a4c55c41086d1490efc85fe4184e1de704c78593d4fe216e505cabd52587e2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x92b0ea885544475e0b64ec02c5e542e92e5f95002b5be42ac6b0316b7c8558c3f1ebbd90fab68017adf215690f3c85e15adf20c830ab1b57e43f1ec4c17094ba7a4acee14f70f3783184426231910fb087cd4f4da0bcb1b7f8cdac92da2c010be5824dc428215bd75c082aac3b5617b70eee8dafc13c61f930e998282c2e9670a916a78b1042af2db80eafcf5be42ac6b030f2fcc5cd5adf1a5f9842187ad410461e870f5382c5c3e2e0a4f0617858bc3fde081f048f8547c2e92d6f90b9a825e442420baf6b7c8558d5df2b0310ab76bbe7adf20c830ab185b942b2ae0b8eb7cc7ffc3d6217496818bb145bfa2b67966c885e143ffec3790ab4859e5d9f21e9f04cf8319c132e174f060f85c7c3e3e159f2edf82ad43d8a765ef67cc3004111aafe9447c857243b920bc90ba38231c2fce08170b8b82a5c2d2e0b9704668215c142e0ab562c0623e772f2f0314a28b7c65c8a288315fe8a9144f8ee1eaf0bc2833642cde17957198853bcecf21ec50bc285b154af2ab793e1f91ec417de37090f9abe144148a1e45142b6ade63a6a0b3525ea8e3c5f0a217e93489829143c8ac818e1bcc7ffd4522dd796f8c8319bbaf317850fffae5e573227c7757f4bc0c528a288316ac887abdecf1a57984ac879642d6ec45104bb6e5e63ffe9d810f8f665e7e662096f04ca82ee5d0521daef8bcc53ec3e8e1fe741b882d9bc2f316e57c3c685e750f21616e0bcf8cc4bb75817984dd876ec2f7617cb0515854ac3b560c2b0ab597773ecf393e905eb6d9e611f646beeb3cc7ffc102e098f0497be9e4165d8679f198904fbf4f3212104cab69e7f0f21dcecd3cc563c179e0b957c3c729e611c20a6ec53cc55c43a4a1f352b3b884c417960c2b0be5828ac3b561e5b04b5879543aaa0b750f6882c243ce26fb90f2c825643cee0ab70bc885c4412a1f879e43c853ec3e8e1fe7058baa1e7c6620c16e43cf81e43b8a15070a93830bdc66209cef03cc3004111a98b90612828942c4a1e250e838749c2c5e15cf05dc85e1523721f4505b187d8c580209bb0add85eec2f96082b0a958326c2f360b5b0ab5aa6e418c281b9709487f3d07721f350eb260ee62ae216ed0b9e822f42aca08151f898ca4c16ea0a750428858dc1612777104ac82e243b6e6fb97acc859c413fa1e310f1a6a6e62eca0b650f8e82d5dc2521f350fe7646e762b20c61535cbfae5037308e105ab7fae640a616377094b130412b21fcf0fbb9bee43ce21ed10bc287cd450fe65e4d35cc5bb43e3a156505ab913e589821fcf0fbbbb2e42c6e0959195f9bee5ae0234e315b98574c3bc6094b04c187a0c3cfa09fd74087b2e62f0a08dd0b8885414142a179b0fcd8216c2f96082b0f15874ec14f609bd1ab79322331730bb9705c7a2e62f0a16c50f6285de42aa21d5118af85444a5d1e0b98ab885e141086d7d90bda87ed410ea0c750ac38569c10120cc30f6182ebc3a4ace390f8e8238500e29fd94d9c87b142ef28270cd9cc5e14111ac1390be5827ac18361f1b0b6d878ec3bd2c5390fcd820ac17560a9b0e9d885442ecad5390ae6821951c524dfb55b8754e62f0a088d0fb687b142b79c539860085e14111a0815060a9854c3aba16410ae687e942eca099b0a9585b142ef21eeb6338704e62f0a086b0bcd8796c3e76081530a9875750ed1ce39844682b5d1872b23910988c6441796092b0be5854adc2520c9b0bcd8796c2bb60aef0eb282054cb0239d0d91cc3005687228810b6d8576c2f96152b064d85e6c12560b6530a9859042f4af438c61cc7cd5e873e12905776d0e618021785709482bbc42a21f35064d82a6c64ae2cff0be5820ac17961d5b0b6d87e6c12b661530f2a859042f4a3b71051a8aa5c2b4215c50aa867f662f0a1711254c8cb3c3f3615c504158a44bafb3abd96deca1f642eae1727799861f6777b20ac771986ef6611c2fb98edecc5bec2e0e08e179146af66180215710ab4a23642dda89d90af0877842fc21707144087fb4a0f21d250b6d87b6c2f96082b0ed585e6c16b6097b050a8237444de09fb05518794418c215650f32b84a58982e2d9054362767a3b21727706cbee63a3b30c010ab88210c510250790b6d87b6c13b615db12b985f2c10560a2b0a95876ac3cb60b5b0edd824ace55a0cd1056885b443a4afb990ab28799412aae1290eba82a9c18461e3505d1828d3c5b309710f8682564657e36bf37dcb5c046be63e8b04f1879c42ce2094d0f0287e4c2f661e3115b98751443f243b90ae987e243bc61df104a582224591588d991a2a03642e0e172751f4b836618c217850f5892cfb01b30c010ab885e14111ae1296260b2d642bc21de10bf082a1c7c3e1d250f9a8c0943aca1d5d05d2857342db617cb0ed585b1412a1cb598600855c4111a1d253b0c8334415a216d1055382f1c3e6a1d6505d2a95642b9a16fd0eaa8796c12b617cb0415826ec3a763b72d2acc210c2db61edb04ed85f2c10560a2b0f2d854ec16b61dbb29dca958362b31fff7dcc8201c144e15e705f387a3c129e0b4f0467b40c50f328e5971988763b1cb317850f8682ee43b1e9b81412c87c7544a2084f0a7a82c3410160a0b0e718278c3de615f30f058792c3f2a202304a6ad10410065588c12cc5e1412ae8f994a2c8213c3e6a3e1f0b6298f6dc70237090f2caf60328b31f0d0a7a82c3410160a0b0b05934fc39c609e30bf18200c2ffa14e305698782c132609d31bff87ecc129a3709167b8b1c4125a16710f2c873a42e620c68c7ccc5bb451024a0f041b8256444962c716ec08dc230f3317950ec77ee66111a08430fffb4664199a0acd05ce85e743f4e0c970f8fa7605fb321e9505caaa74416ddfd998bc2b366416de1faf54e8bf044713dcd998bc2aa664713df5998fc187a0cc0fe507f05258f8fc13c61ce30fc287a142d963adf297f85d0b5333153b0b9d85f2c2a561fab76d474666180215710fffbbc6410820c41066882b442da20b7b0fa38319c12ce9f196f8cafc6589320bb90bc2a9264158e17270e928a204a0f21e1d0ff685b6c3db6) (ReplayFast.packedGroup 5 0x1d2f0b97832bc155e17490bc283365adf20c830ab185cd560629a78f4e2c25c43f06c2c50af885be43df209f90afc8201c104e15e70b478793c3e9e17710a788250c2a860bb90ba4b5be42e6a17855d628255c11b2c6c5eb7c8558c11c2b158dd62c5e15adf21563066c85e55c662b1591098a3e6418c236ff1e7b82564106dc2c58f86bb314189a1d870ed388485d489ecc58bc2ad3142d0e16a70e8ba1313698b17850f86be3142c9a0a470533a131619b2ac44fc62c2005adf2cf457862abd141902174904bcbb513e18b08016b7c8320c3e022b650ba485e15adf21563066c85e55c66286795bf86bd164242ac44e7a2c20042f0a1f0d6b7c8320c2ac60a81056485b243ef60b4704c685e34410a174904bc833642f2afb9960bcaf51542f20c6118c894c248776cfd10e746f517588af1790f4ab05e3da8b080104b885e143ffe0b510ba887d4439e2177b0ba38309c124e1ea705d38219c2cce9645066383365cbf20b276b7c8558c14e2169304c98764c39c609e30bf18782c3a960a0b0aa58b3dd36621e9504cab8cc43e4d96458bc2b5be411b217356b7c8558db892f33104ca87c9bd48b1f0d0fc1b5be42ac6ac450fc6821343d3a099d0ace876741686154f05468590d866293310eb76b11610021f0d6b7c8320c2ac6cd8505e285f143f8a098f041787cbde70a17491782825e5370af0450f4ab59e3e08bd6f90ab1b8924510217950b6d8276c2f960a2b1a84876ac12d6080b06058f1fc6ac61ce30b7187f842aa20b930e798752c2ee615e505488cc443e299b85eb7c8320c2ac61dcf0acab69e3e70b17496b7c8320c2ac6fd850b72856545e0ac878fec2f5be42ac61dcf18c885cd4132a3890e6c2c25c43f06d6f90ab1aaa14136a15b50b278587c2e92173504bc8543410160a0b0e718278c29c61e0b04e98792d2662096f5b4283185adf215630bca884c4632208e11b7f8335c3a6e09593ad86da17adf215630bcaa65e419ae09951b84b8924eb62288104ac9283c3a6daa85c2428333d26621f6f0ba482ee4132a92490aebb5be42ac617351cf18292c3c96154b0e718278c2fc614e305c98282c3b2637096b7c8558c7ac58485eb7cb60143a4a15956682adc143a6a1f3571988555c189e174904bc85e15adf217790ebc82ddc101e08030f98b5be42ac685190a7aa79a59661b7058ab88210dfa0ae3310efc85fe42aae08e10a728c95c59fe0c9b054d8266c2f96082b0a9582f2c2db608eb0bf587bad86e2e8b8fe82f5be43e3a17490b9a825e42aaeaef8e682c55c42f0a08436b7c8320c2ac61e790ba4b8cc417f217f905048270cdfd2e129062787cd5220a288118c885b15180991058bc28223470969605109882f2c125617cb0a958326c2bb61d6505d2857343aba1ec50ede658162fea14e5167f8326c2f960bcb060d8756c19b616db0f1d82fd418021785044685b143d8a3bff0aa8856f43b7a15110eae859042b9aab710ad085db412698c05860085b6c2bb617cb0a95876ac1936))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1fff6b7c8558d878aef1940bc831843ac21f611098959dc17961fcb0615824ac2f96082b0515854ac3b561d6b05f58796c2ed60b5b0af58576d094a09590f2c822dc14ee15050b88825442f223053187f612962ae2178504468210c3ffed6f90ab1b0f14df7216710f38878c43da253b9061182a8d364a08b70a8285c4462260951187f85e4412920be9053b973745c2616ed0f3285cb4ed7209350ae68220c3e1d9b2584b885e143f061fff6b7c8558d878a36bf04f187e4c2f66174b0ba1878143a8a1f890ef885c2461fe3a210bc8829dc66d215790f8765497adf20c830ab1bf2438a4bd6f906418558d4bf2fc910bc2822341086d6f90ab1b0f15cc4a17954712884853c4a0b9d0bce87e9dfb325e233b6b67897adf20c830ab1b85e5bf898e258bc2b0f142c4e1d4f066caaa13cc4b157161e2824243f0e08873851abbe3b44b0c010fffa5d45e44a178141128311be44b1fff5112b48962fce1f1753e28265b444b1fff0437a0897adf20c830ab182e3dbf021faf51e2826bb984b088d042187ffdadf215630f66831f42cfa15c30ee182f0c128e096704cf88485de320c61653c8775dc2521def0537b5be42ac6c3c50bcaa29e5c98208eeefe2f0f14135e08a774e26bf17adf2156361e2b5f655df21e950bab85c9d3361a7c5860085e14111ad6f90ae487724179217c90b4b85e5c2e6a0cd973e4b5be42ac6bbd9050b68f16172ae178e1e2c22343ffe1dc504e68241c124e1fe70f47828bc2a5e) (ReplayFast.packedGroup 3 0x1daeea32c2ee42e921fff76a2ac19439c20b7b047d8301c3d0e0b8704238591c160ef065e1e2b0b1360cbcc257ad287ffd3f4a0c470ba78287c10dedda50ab4a0e933f4b084352fca5e943f861f871090b76942ad29da4cbd2e9e942ad2dda4d3d2c55c42f0ad6f90ab1b0f15274a08d945d282425fb4a1706c5d2f0f153b4a1627424282e3b274bc3c50bab85bec2aaed9a4c1d2d624d8d89fda5d77cac0c4110ddda5ead2b68933b4b8da56afc87ebd5f8a09aec6d2f1b15ab49f5a58fff873eda449d5a58fffb0f15334a09d7056b85bec2aae1ed76cd2c2b1d858999a58fffb5be42ac6c4c17094b1494188e0c670ba78287c3e3e15f704f787cd52a4a176f0e9285e15adf21563580c82b142f0a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1fff7f328541c2a4e08170b478263c185e092f0597822bde0ca09ceff32c7ffdccca0af905038289c17ce0a4f04a782d3c119ec3c574e28763bcccb1fff5d3287a7c183e171f6a326e9974bf2d2650b4e85e1c2f4e0a970aa78227de0ca17aee932f7194177a1e470f3382e5c199e0c9f7832831bbb8cbd46504c38269c2e2e164f0bf78787de0ca) (ReplayFast.packedGroup 0 0xd6f90b9a87ffdd2ca0cc90a7d87d1c2bce1de7058b8325c3d2e1d9778328305bd2cb))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 12 ||| neg 32 ||| pos 36 ||| neg 39 ||| pos 42 ||| neg 48 ||| neg 72 ||| neg 92 ||| pos 103 ||| neg 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 12 ||| neg 32 ||| pos 36 ||| neg 39 ||| pos 42 ||| neg 48 ||| neg 72 ||| neg 92 ||| pos 103 ||| neg 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 12 ||| neg 32 ||| pos 36 ||| neg 39 ||| pos 42 ||| neg 48 ||| neg 72 ||| neg 92 ||| pos 103 ||| neg 106)) (b8 : f 8 = false) (b12 : f 12 = true) (b32 : f 32 = true) (b36 : f 36 = false) (b39 : f 39 = true) (b42 : f 42 = false) (b48 : f 48 = true) (b72 : f 72 = true) (b92 : f 92 = true) (b103 : f 103 = false) (b106 : f 106 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 25, 65, 72, 79, 84, 97, 145, 185, 206, 213] := by
    by_contra hno
    have : (pos 8 ||| neg 12 ||| neg 32 ||| pos 36 ||| neg 39 ||| pos 42 ||| neg 48 ||| neg 72 ||| neg 92 ||| pos 103 ||| neg 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 25 ||| 2 ^ 65 ||| 2 ^ 72 ||| 2 ^ 79 ||| 2 ^ 84 ||| 2 ^ 97 ||| 2 ^ 145 ||| 2 ^ 185 ||| 2 ^ 206 ||| 2 ^ 213).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h185 : (2 ^ 185 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h25, h65, h72, h79, h84, h97, h145, h185, h206, h213]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 185/2=92 by decide, show 185%2=1 by decide] at ek; simp [b92] at ek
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
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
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
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b92 : CertH5.Sinz.extAssign p w 92 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (92 : Nat) = CertH5.slot 27 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (27, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 27 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  exact Packed32Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b12 b32 b36 b39 b42 b48 b72 b92 b103 b106


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 :=
  (Packed32Bank.R0.main Packed32Bank.L0Proof Packed32Bank.L1Proof)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (∀ z ∈ ([(12,false,true),(53,true,true),(60,true,true),(45,false,true),(31,false,true),(31,true,true),(55,true,true),(19,true,false),(42,true,true),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(12,false,false),(53,true,true),(60,true,true),(45,false,true),(31,false,true),(31,true,true),(55,true,true),(19,true,false),(42,true,true),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (12 : Nat).testBit h.val) ∧ (s i == s 0) = false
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
  (∀ z ∈ ([(37,false,true),(12,false,true),(53,true,true),(60,true,true),(45,false,true),(31,false,true),(31,true,true),(55,true,true),(19,true,false),(42,true,true),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(37,false,false),(12,false,true),(53,true,true),(60,true,true),(45,false,true),(31,false,true),(31,true,true),(55,true,true),(19,true,false),(42,true,true),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R0.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R1

namespace Packed33Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 4496449539) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 9329238147))) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 13087432835)))))) (.fork (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595)))) (.fork (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051))) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379))))) (.fork (.fork (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547)))) (.fork (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731))) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851))))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507)))) (.fork (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691))) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))))) (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 13745036271623)))) (.fork (.fork (leaf 40133315338247) (.fork (leaf 40133852209159) (leaf 13745036271621))) (.fork (leaf 40133315338245) (.fork (leaf 40133852209157) (leaf 40133852274697))))) (.fork (.fork (.fork (leaf 79791760605864921497911300) (leaf 79791760605869319544422404)) (.fork (leaf 84122371432583) (.fork (leaf 110510650499207) (leaf 110511187370119)))) (.fork (.fork (leaf 84122371432581) (.fork (leaf 110510650499205) (leaf 110511187370117))) (.fork (leaf 110511187435657) (.fork (leaf 118480929112868742923075716) (leaf 118482109776551452418818180)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118482109776551452888604806) (leaf 118482109776551452888604804)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 111610833232003))) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149))))) (.fork (.fork (.fork (leaf 42332338626565) (leaf 24740957921293)) (.fork (leaf 42333143965709) (.fork (leaf 24740957888517) (leaf 81000833945388945089052676)))) (.fork (.fork (leaf 81000834017446539126980612) (.fork (leaf 81000834017453136398098442) (leaf 81000834017453136196747268))) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525)))))) (.fork (.fork (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 1171471)))) (.fork (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727))) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039))))) (.fork (.fork (.fork (leaf 25840603750407) (leaf 43433863667727)) (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723245044522893318) (leaf 87420906365063)))) (.fork (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759))) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 113811198697607))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113811198828687) (leaf 1187857)) (.fork (leaf 9346855575561) (.fork (leaf 82208726765350394861289480) (leaf 82209907429028706310520840)))) (.fork (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))) (.fork (leaf 79724190736521) (.fork (leaf 97316511015053) (leaf 97316511015049))))) (.fork (.fork (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)) (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)))) (.fork (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731)))))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357)))) (.fork (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83417800140907063963435012))))) (.fork (.fork (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))) (.fork (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 99516339626117))) (.fork (leaf 122109329903209914249134212) (.fork (leaf 122109330011298504329281668) (leaf 1237015))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279)))) (.fork (.fork (leaf 47832447000599) (.fork (leaf 47832447049751) (leaf 47832446984199))) (.fork (leaf 84022336846697872777953286) (.fork (leaf 87421443301511) (leaf 100615985504407))))) (.fork (.fork (.fork (leaf 118208171548823) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 100615985488007) (leaf 122713866609000723063652486)))) (.fork (.fork (leaf 122713866717087114120544390) (.fork (leaf 122713866717090412655427718) (leaf 1253401))) (.fork (leaf 18143619768341) (.fork (leaf 31337759301653) (leaf 84626873552489231146975240)))))) (.fork (.fork (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 101715094462613) (.fork (leaf 119307280507029) (leaf 119307280507017))) (.fork (leaf 119309428007063) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440))))) (.fork (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 2080612379)))) (.fork (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571))) (.fork (leaf 6107144219) (.fork (leaf 2080595987) (leaf 3959676955))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3959644179) (leaf 6107127827)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 12550627475)))) (.fork (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 18143888236565))))) (.fork (.fork (.fork (leaf 15944730714125) (leaf 33537051025429)) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 85837127663781805736230924)))) (.fork (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805))) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 1302559)))))) (.fork (.fork (.fork (.fork (leaf 18144022454295) (leaf 18144022454287)) (.fork (leaf 52229017165851) (.fork (leaf 17044242358287) (leaf 34636696870935)))) (.fork (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343))) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247))))) (.fork (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731)))) (.fork (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749209))) (.fork (leaf 35736342749201) (.fork (leaf 35736342732825) (leaf 35736342732817)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35736342700049) (leaf 87046200935750735069642768)) (.fork (leaf 123708011454623) (.fork (leaf 123708011454621) (leaf 123708011454617)))) (.fork (.fork (leaf 123708011454609) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717))))) (.fork (.fork (.fork (leaf 55528894275589) (leaf 88253503491431971867082756)) (.fork (leaf 88255274414894044227608610) (.fork (leaf 88255274378863047984037892) (leaf 99517413499013)))) (.fork (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 126945623549545180858433668))) (.fork (leaf 30239724199943) (.fork (leaf 56628540203047) (leaf 56628003266567)))))) (.fork (.fork (.fork (.fork (leaf 56628540137479) (leaf 88858040197222780681601030)) (.fork (leaf 88859811120685952419553314) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)))) (.fork (.fork (leaf 100617059360903) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910))) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))))) (.fork (.fork (.fork (leaf 128759233702949702855835786) (leaf 59926403964965)) (.fork (leaf 59927477723179) (.fork (leaf 59926403964941) (leaf 59927477723149)))) (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1433647) (leaf 61026049810447)) (.fork (leaf 61027123585039) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))) (.fork (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (leaf 131403519221927) (.fork (leaf 129966536164050399005032590) (leaf 129968307051481475121987726))))) (.fork (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 129968307114531869905174670) (.fork (leaf 1450033) (leaf 62126769446959)))) (.fork (.fork (leaf 62126769446957) (.fork (leaf 62126769446929) (leaf 106114751783085))) (.fork (leaf 106114751783057) (.fork (leaf 106114751766673) (leaf 92487031319405306755432466)))))) (.fork (.fork (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (.fork (leaf 33538661834773) (leaf 64325524299827)))) (.fork (.fork (leaf 64324987412501) (.fork (leaf 64325524299797) (leaf 93089501971846011145191444))) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))))) (.fork (.fork (.fork (leaf 93091568025198314593222676) (.fork (leaf 103915996995733) (leaf 134702859460757))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 65425170161715))) (.fork (leaf 30239992635415) (.fork (leaf 65424633258007) (leaf 34638307581975)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65425170161687) (leaf 65424633159703)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))) (.fork (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126))) (.fork (leaf 135802505322647) (.fork (leaf 135801968320663) (leaf 132386453901671256282251430))))) (.fork (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453901671256282153110)) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558553)))) (.fork (.fork (leaf 66524816023607) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719513)))))) (.fork (.fork (.fork (.fork (leaf 136902151184567) (leaf 106115288703129)) (.fork (leaf 136902151184565) (.fork (leaf 136902151184537) (leaf 67624059232283)))) (.fork (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 1548349))) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))))) (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))) (.fork (leaf 139101174472877) (.fork (leaf 134200063987519584241811612) (leaf 1564735))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))))) (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313)))) (.fork (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 8657575999))) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905)))))) (.fork (.fork (.fork (.fork (leaf 8657575997) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601)))) (.fork (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601))))) (.fork (.fork (.fork (leaf 12953575585) (leaf 17248559295)) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 17248559293)))) (.fork (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 46734412161093))) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805))))) (.fork (.fork (.fork (leaf 55530236715013) (leaf 97926681079912863791333380)) (.fork (leaf 97926681115943859833552900) (.fork (leaf 117111747322053) (leaf 125907840344261)))) (.fork (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (leaf 125907571875973) (.fork (leaf 125907840311429) (leaf 1630279)))))) (.fork (.fork (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967)))) (.fork (.fork (leaf 56629748359175) (.fork (leaf 98531217785703672605851654) (leaf 127007486189767))) (.fork (leaf 113812943986823) (.fork (leaf 127007083520135) (leaf 127007486173319))))) (.fork (.fork (.fork (leaf 137221566992414602499211398) (leaf 1646665)) (.fork (leaf 57729259987013) (.fork (leaf 40136939708425) (leaf 44535120453641)))) (.fork (.fork (leaf 44535120437257) (.fork (leaf 57730333810761) (leaf 48933703852041))) (.fork (leaf 57729796874249) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 137826103698209809360273604)))) (.fork (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))) (.fork (leaf 99740291233316286277107722) (.fork (leaf 99740291233317385788735498) (leaf 1679437))))) (.fork (.fork (.fork (leaf 59928551661581) (leaf 100344237589254090412032012)) (.fork (leaf 121509793849485) (.fork (leaf 121509793800333) (leaf 139035177055746581992079500)))) (.fork (.fork (leaf 1695823) (.fork (leaf 52232238784527) (leaf 100948774286038799349235726))) (.fork (leaf 100949364581849158054887438) (.fork (leaf 131405532717255) (leaf 113813078204559)))))) (.fork (.fork (.fork (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)) (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366)))) (.fork (.fork (leaf 1712209) (.fork (leaf 62127843434573) (leaf 62127843434569))) (.fork (leaf 62127843434513) (.fork (leaf 62127843418185) (leaf 62127843418129))))) (.fork (.fork (.fork (leaf 62127843385361) (.fork (leaf 101553310987325458780586000) (leaf 114912858317001))) (.fork (leaf 123709085573325) (.fork (leaf 114912858316945) (leaf 123709085573321)))) (.fork (.fork (leaf 123709085573265) (.fork (leaf 123709085556937) (leaf 114912724066449))) (.fork (leaf 123709085556881) (.fork (leaf 123709085524113) (leaf 102158438020455122562727954))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140848787191137255437123730) (leaf 1744981)) (.fork (leaf 64327672045651) (.fork (leaf 64327135158341) (leaf 46734814781461)))) (.fork (.fork (leaf 51132995510293) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164))))) (.fork (.fork (.fork (leaf 121510330671253) (leaf 134705007206549)) (.fork (leaf 1761367) (.fork (leaf 65427317923927) (leaf 65426781003847)))) (.fork (.fork (leaf 47834326425623) (.fork (leaf 65426781003799) (leaf 103367511432038939215151174))) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)))))) (.fork (.fork (.fork (.fork (leaf 103367511432038939215052822) (leaf 135804250415303)) (.fork (leaf 135804653068487) (.fork (leaf 135804653068439) (leaf 135804116066455)))) (.fork (.fork (leaf 142057860602721072089546902) (.fork (leaf 1777753) (leaf 48934106603593))) (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526426882121))))) (.fork (.fork (.fork (leaf 48934106505241) (leaf 66526426882073)) (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689)))) (.fork (.fork (leaf 66526426767385) (.fork (leaf 136904298930391) (leaf 123709622509721))) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (.fork (leaf 142662397276985583665217688) (leaf 1794139)))) (.fork (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811))) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 1810525))))) (.fork (.fork (.fork (leaf 51132995575837) (leaf 68725718556701)) (.fork (leaf 105181121531399715726983244) (.fork (leaf 105181121531399715726917660) (leaf 123709890928845)))) (.fork (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701))) (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 1826911)))))) (.fork (.fork (.fork (.fork (leaf 69825364418639) (leaf 69825364418591)) (.fork (leaf 69825364353055) (.fork (leaf 105785658228184424664121374) (leaf 123710025162959)))) (.fork (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862863))) (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 140202699514015))))) (.fork (.fork (.fork (leaf 123710025212121) (leaf 123710025179297)) (.fork (leaf 141302345474265) (.fork (leaf 141302345441489) (leaf 145080544100153216701431968)))) (.fork (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 6778806307) (leaf 6913024067)) (.fork (leaf 6913024035) (.fork (leaf 7718330435) (leaf 7718330403)))) (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15369789635))) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 15504007363))))) (.fork (.fork (.fork (leaf 15504007331) (leaf 15772442819)) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107))) (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520133)))))) (.fork (.fork (.fork (.fork (leaf 59930162520101) (leaf 64328209031205)) (.fork (leaf 55531981545509) (.fork (leaf 130307766132963) (leaf 134705812644067)))) (.fork (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523))) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165))))) (.fork (.fork (.fork (leaf 1892455) (leaf 65427989127267)) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743))) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411)))) (.fork (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 127008828350631))) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913))))) (.fork (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 66528037642313) (.fork (leaf 108807751456828358694338600) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835899593) (.fork (leaf 147498100659037338362216616) (leaf 147497805479605312215908520))) (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567723)))))) (.fork (.fork (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613)))) (.fork (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957))) (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349))))) (.fork (.fork (.fork (leaf 110016824868412175078228012) (.fork (leaf 130307497500845) (leaf 1957999))) (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071)))) (.fork (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463))) (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203773452495) (leaf 131407143362735))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140203773255855) (leaf 149311710749391465442230446)) (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 62129856946257)))) (.fork (.fork (leaf 62129856913489) (.fork (leaf 62129722695761) (leaf 70926084186193))) (.fork (leaf 70926084153425) (.fork (leaf 111225898279995991730552880) (leaf 67627817787491))))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 2007157) (leaf 68727597867109)))) (.fork (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013))) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300565)))))) (.fork (.fork (.fork (.fork (leaf 68727329169461) (leaf 64328208916533)) (.fork (leaf 112434676557187077582389300) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)))) (.fork (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 151125025714356761367576756))))) (.fork (.fork (.fork (leaf 2023543) (leaf 69827109511271)) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127)))) (.fork (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975162455))) (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 113039213253971786519593014))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055)))) (.fork (.fork (leaf 136905775308983) (.fork (leaf 140204310323383) (leaf 151729341059218685667492022))) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 113643749955258445950943320))))) (.fork (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775554777)))) (.fork (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624))) (.fork (leaf 152334099125939478508273848) (.fork (leaf 250) (leaf 8523849851)))))) (.fork (.fork (.fork (.fork (leaf 8389615731) (leaf 8389615707)) (.fork (leaf 8523833403) (.fork (leaf 8255332459) (leaf 8255332443)))) (.fork (.fork (leaf 8255332411) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))) (.fork (leaf 16846315755) (.fork (leaf 16846250203) (leaf 1252872095844639916863203786938))))) (.fork (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019293)))) (.fork (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 139105067245789))) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067049149)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 69827243729007)) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455)))) (.fork (.fork (leaf 69827243663423) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967))) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578693311))))) (.fork (.fork (.fork (leaf 154147487882384119948886206) (leaf 2105473)) (.fork (leaf 70927023743041) (.fork (leaf 70926889525313) (leaf 70926621089857)))) (.fork (.fork (leaf 141304358969537) (.fork (leaf 141304358772929) (leaf 141304224751809))) (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 4210947)))))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))) (.fork (leaf 4366867) (.fork (leaf 4227333) (leaf 4243717))))) (.fork (.fork (.fork (leaf 4210951) (leaf 4260103)) (.fork (leaf 4276487) (.fork (leaf 4227337) (leaf 4309257)))) (.fork (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959))) (.fork (leaf 4260111) (.fork (leaf 4227345) (leaf 4260113))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4243733)))) (.fork (.fork (leaf 4210967) (.fork (leaf 4227353) (leaf 4260121))) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))))) (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4342043) (leaf 4227357)))) (.fork (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4260127))) (.fork (leaf 4342047) (.fork (leaf 4227361) (leaf 4292897)))))) (.fork (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4210987)))) (.fork (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373))) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911))))) (.fork (.fork (.fork (leaf 4210995) (leaf 4243763)) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (.fork (leaf 4210999) (leaf 4260151))) (.fork (leaf 4276535) (.fork (leaf 4227389) (leaf 4243773))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211007) (leaf 4227393)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397)))) (.fork (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4227401))) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))))) (.fork (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 4227405) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4227409) (.fork (leaf 4292945) (leaf 4211027))) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4211031)))))) (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 4276567)) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4211039)))) (.fork (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811))) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))))) (.fork (.fork (.fork (leaf 4211047) (leaf 4227433)) (.fork (leaf 4276585) (.fork (leaf 4227437) (leaf 4243821)))) (.fork (.fork (leaf 4292973) (.fork (leaf 4211055) (leaf 4260207))) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309361) (leaf 4358513)) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063)))) (.fork (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217))) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))))) (.fork (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523)))) (.fork (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4292991))) (.fork (leaf 4358527) (.fork (leaf 4407683) (leaf 4432411)))))) (.fork (.fork (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))) (.fork (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))) (.fork (leaf 4424069) (.fork (leaf 4440453) (leaf 4473221))))) (.fork (.fork (.fork (leaf 4505989) (leaf 4473223)) (.fork (leaf 4424073) (.fork (leaf 4473225) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))) (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4407703)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456855) (leaf 4473239)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707))) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))))) (.fork (.fork (.fork (leaf 4538779) (leaf 4407711)) (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4522399)))) (.fork (.fork (leaf 4538783) (.fork (leaf 4424101) (leaf 4407719))) (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4407723)))))) (.fork (.fork (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))) (.fork (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647))) (.fork (leaf 4555183) (.fork (leaf 4407731) (leaf 4473267))))) (.fork (.fork (.fork (leaf 4522419) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4522421)))) (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))) (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4456895))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))) (.fork (.fork (leaf 4407751) (.fork (leaf 4473287) (leaf 4424137))) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4440525))))) (.fork (.fork (.fork (leaf 4407759) (leaf 4456911)) (.fork (leaf 4506063) (.fork (leaf 4538831) (leaf 4473299)))) (.fork (.fork (leaf 4473303) (.fork (leaf 4473305) (leaf 4424161))) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))))) (.fork (.fork (.fork (.fork (leaf 4538849) (leaf 4407779)) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4424169)))) (.fork (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 4456943))) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4473333))))) (.fork (.fork (.fork (leaf 4407799) (.fork (leaf 4473335) (leaf 4424185))) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489)))) (.fork (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 4456959)) (.fork (leaf 4489727) (.fork (leaf 4555263) (leaf 9663807499)))) (.fork (.fork (leaf 1204235) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067))))) (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080021515) (.fork (leaf 12214255627) (leaf 483339)))) (.fork (.fork (leaf 1597451) (.fork (leaf 13422362635) (leaf 13422911560))) (.fork (leaf 14228217940) (.fork (leaf 745483) (leaf 1794187)))))) (.fork (.fork (.fork (.fork (leaf 15033171979) (leaf 876555)) (.fork (leaf 1925131) (.fork (leaf 1925259) (leaf 942091)))) (.fork (.fork (leaf 1990667) (.fork (leaf 1990795) (leaf 16643981323))) (.fork (leaf 16644137080) (.fork (leaf 9663832080) (leaf 9866182672))))) (.fork (.fork (.fork (leaf 83572547584016) (leaf 9663963152)) (.fork (leaf 10939924496) (.fork (leaf 92368640737296) (leaf 94567664025616)))) (.fork (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416))) (.fork (leaf 9664159760) (.fork (leaf 12550537232) (leaf 9664225296))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13087408144) (leaf 109960827043856)) (.fork (leaf 116557896908816) (.fork (leaf 9664421904) (leaf 14698020880)))) (.fork (.fork (leaf 123154966773776) (.fork (leaf 9664552976) (leaf 15771762704))) (.fork (leaf 9664618512) (.fork (leaf 16308633616) (leaf 136349106503696))))) (.fork (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 11274616851)))) (.fork (.fork (leaf 11275493416) (.fork (leaf 11543085075) (leaf 11543928876))) (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523)))))) (.fork (.fork (.fork (.fork (leaf 12214255635) (leaf 483347)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1597459)))) (.fork (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 14227767315))) (.fork (leaf 14228283476) (.fork (leaf 745491) (leaf 1794067))))) (.fork (.fork (.fork (leaf 1794195) (leaf 15033171987)) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139)))) (.fork (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675))) (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10939990040) (leaf 92369177608216)) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 10201030680)))) (.fork (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688))) (.fork (leaf 109961363914776) (.fork (leaf 116558433779736) (leaf 10201292824))))) (.fork (.fork (.fork (leaf 14698086424) (leaf 15771828248)) (.fork (leaf 16308699160) (.fork (leaf 136349643374616) (leaf 11274616867)))) (.fork (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948))) (.fork (leaf 11678277678) (.fork (leaf 12215148598) (leaf 1531939)))))) (.fork (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 14228414548) (.fork (leaf 1335387) (leaf 15033172003)))) (.fork (.fork (leaf 15033720928) (.fork (leaf 1335403) (leaf 1925283))) (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688))))) (.fork (.fork (.fork (leaf 94569274638376) (leaf 95668786282536)) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520)))) (.fork (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776))) (.fork (leaf 109962437656616) (.fork (leaf 116559507521576) (leaf 11275034664))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698217512) (leaf 123156577386536)) (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 11275231272)))) (.fork (.fork (leaf 16308830248) (.fork (leaf 136350717116456) (leaf 95669054717996))) (.fork (leaf 98967589650476) (.fork (leaf 100067101294636) (leaf 11543207980))))) (.fork (.fork (.fork (leaf 11543273516) (leaf 13087637548)) (.fork (leaf 109962706092076) (.fork (leaf 116559775957036) (leaf 11543470124)))) (.fork (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 11543666732))) (.fork (leaf 16308863020) (.fork (leaf 136350985551916) (leaf 98967723868206)))))) (.fork (.fork (.fork (.fork (leaf 100067235512366) (leaf 13087653934)) (.fork (leaf 109962840309806) (.fork (leaf 116559910174766) (leaf 11677687854)))) (.fork (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 16308879406))) (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 12080078900))))) (.fork (.fork (.fork (leaf 109963242962996) (.fork (leaf 116560312827956) (leaf 12080341044))) (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12214296630)))) (.fork (.fork (leaf 12214362166) (.fork (leaf 109963377180726) (leaf 116560447045686))) (.fork (leaf 12214558774) (.fork (leaf 123157516910646) (leaf 16308944950))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136351656640566) (leaf 548923)) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))) (.fork (.fork (leaf 13423304776) (.fork (leaf 14227767355) (leaf 14228611156))) (.fork (leaf 1531995) (.fork (leaf 15033917536) (leaf 876603))))) (.fork (.fork (.fork (leaf 1925307) (leaf 1990843)) (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (.fork (leaf 14228676692) (leaf 745539))) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 876611)))))) (.fork (.fork (.fork (.fork (leaf 1925315) (leaf 942147)) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832)))) (.fork (.fork (leaf 116561655005256) (.fork (leaf 13422518344) (leaf 14698479688))) (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512))))) (.fork (.fork (.fork (leaf 13422714952) (leaf 16309092424)) (.fork (leaf 136352864600136) (.fork (leaf 14227824724) (leaf 15772319828)))) (.fork (.fork (leaf 14228021332) (.fork (leaf 136353669906516) (leaf 15033172059))) (.fork (leaf 15034179680) (.fork (leaf 1925211) (leaf 1925339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990747) (leaf 1990875)) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 15772418144)))) (.fork (.fork (leaf 15033327712) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))) (.fork (.fork (.fork (leaf 1275109379) (leaf 79790579942186610048679940)) (.fork (leaf 118482109776547054372307076) (.fork (leaf 14844279480323) (leaf 119691183116071077963448452)))) (.fork (.fork (leaf 119691183188135269071143044) (.fork (leaf 113810124955783) (leaf 120294539230241169366663302))) (.fork (leaf 114908697059465) (.fork (leaf 114910844559497) (leaf 30238650327047)))))) (.fork (.fork (.fork (.fork (leaf 84122774184073) (leaf 51131384569883)) (.fork (leaf 131404458746027) (.fork (leaf 129968307114532419996565670) (leaf 132384387839312852956790934)))) (.fork (.fork (leaf 54431396159491) (.fork (leaf 55530505183301) (leaf 125908377182341))) (.fork (leaf 136617030286625992707948676) (.fork (leaf 118211393167559) (leaf 138430640403998419151503498))))) (.fork (.fork (.fork (leaf 59928820162629) (leaf 61028197523471)) (.fork (leaf 114912858267791) (.fork (leaf 131405666967695) (leaf 122609439662223)))) (.fork (.fork (leaf 139639713815581685712470158) (.fork (leaf 140848787191138354948751506) (leaf 141453323878914215296663700))) (.fork (leaf 65427317907527) (.fork (leaf 65426780905495) (leaf 103367511432038389123694614)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 142057860602721072089448598) (leaf 123709622509769)) (.fork (leaf 143871470688569400049107100) (.fork (leaf 123710025212113) (leaf 141302345474257)))) (.fork (.fork (leaf 7718363235) (.fork (leaf 16309313699) (leaf 131407143526599))) (.fork (leaf 135805190037671) (.fork (leaf 148707174052606756505026764) (leaf 70926084202605))))) (.fork (.fork (.fork (leaf 67627683438675) (leaf 151125025727869210456785108)) (.fork (leaf 69826975162423) (.fork (leaf 140204310192311) (leaf 151729562424653919393988822)))) (.fork (.fork (leaf 8523833459) (.fork (leaf 140204578824415) (leaf 140204578824383))) (.fork (leaf 4276563) (.fork (leaf 4424077) (leaf 4407695)))))) (.fork (.fork (.fork (.fork (leaf 4424085) (leaf 4440485)) (.fork (leaf 4424133) (.fork (leaf 4473285) (leaf 4456903)))) (.fork (.fork (leaf 4407755) (.fork (leaf 4440523) (leaf 4489675))) (.fork (leaf 4506059) (.fork (leaf 4489679) (leaf 4407763))))) (.fork (.fork (.fork (leaf 4440531) (leaf 4522451)) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301)))) (.fork (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4424157))) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4440547))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4407791) (.fork (leaf 4456951) (leaf 4522495)))) (.fork (.fork (leaf 9664815120) (.fork (leaf 1531915) (leaf 1532043))) (.fork (leaf 13690830859) (.fork (leaf 14227767307) (leaf 112159850332176))))) (.fork (.fork (.fork (leaf 1532051) (leaf 13690830867)) (.fork (leaf 13691412556) (.fork (leaf 112160387203096) (leaf 10201489432)))) (.fork (.fork (leaf 483363) (.fork (leaf 13691543628) (leaf 14227767331))) (.fork (leaf 745507) (.fork (leaf 112161460944936) (leaf 112161863598126)))))) (.fork (.fork (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 112162266251316) (.fork (leaf 13087719478) (leaf 112162400469046)))) (.fork (.fork (leaf 1597499) (.fork (leaf 13690830907) (leaf 15033172027))) (.fork (leaf 942139) (.fork (leaf 13690830915) (leaf 13691805772))))) (.fork (.fork (.fork (leaf 14227767363) (.fork (leaf 1597547) (leaf 1597555))) (.fork (leaf 112163608428616) (.fork (leaf 116561923440716) (leaf 13690953804)))) (.fork (.fork (leaf 123158993305676) (.fork (leaf 13691084876) (leaf 13691150412))) (.fork (leaf 136353133035596) (.fork (leaf 876635) (leaf 154))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [23, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), (sz.lift (by decide) (m.bitC 15 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 3 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 4 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 4 (by decide))), (sz.lift (by decide) (m.pairC 4 0 7 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 1 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 1 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x797039740cba1a5c0a5d012ec38b818ba045d042e002ee1f9c0f9d03ce86e702e76039c1d9d06ce816702677806707a741d3a069c1a9d82a700a74393a0c9c049dc1138013a1f1d078e038ec3638163a031d0e8e068ef814702474023a1e1c0e1d818706874143a021c1c1dc1838083a081d000e0ff6c1fd80fda1bed05f601f6f0ef606f6817b433d813db00f60f7683bb40dd835db82bb00bb439da0cec04ed823b003b43eda0f6c076df86db02db406da1d6c0d6d02b6c12d802da1e6d07360336e1a6c0a6d0136871b031b6046c086d003687eb03eb781eb06eb4175a03ac1dad836b016b4135a01ac1eadc1d580d5a1aad05560156c3958195a04ad04560056f87cb03cb40e5a1b2c0b2d80cb074b41a5a052c092dc02583c5a0e2d03160d16c1458045a1c2d06160216f0416001687f341f980f9b0de605e680f343b981b9b817302734039a1ecc0ecd81b306b34159a02cc1ccdfc1998099a08cd00660fa683d36074c1b4d05a680d30753706a602a68253402983c9b07260326869341498049bc3898189a044d04260026c3f181f1a078d0dc605c6e038c1d8d06c6816302636018c1e8d074681a306a37c1518051a1c8d06460246c1118011a1f0d07860386e1b0c0b0d0186874303436050c090d0086878303837818306834141a020c1c0d830301034101a000c1ff5c1fe80fea1bf505fa01fac3be81bea05f50cfa04fafc03e83dea0ef5037a0d7ac15e805ea1cf5067a027ae08f400f50fba83dd01dd61b740b7501ba875d035d7815d025d402ea1e740e75819d069d414ea02741c75c18e808ea0875003a0fdac1f680f6a1bb505da01daf876d036d40b6a09b401b587ad03ad40d6a1ab40ab5c0568396a0cb5025a045ac01683e6a0f35039a0d9af059a019a874d41a680a6b049a009a878d41c680c6b868d028d4046a1c340c35810d020d4006a1fd40fd5fe07d41bd505ea80f5077541bab02ea04ea807543da81dab81b506b5415aa02d41cd583350135411aa00d41f55e0f5407550daa82d500d561d540d5502aa8255005570f2a072a8195434a814ab012a0e2a8315408a810abe00541f9507ca81e506e560b9403950eca83650165704ca00ca87a541d280d2b0d4a054a80a543928192bc0928112a00950f8a078ac0e28362a0b15018a0e8ae0d140515048a8045078560e1406150d0a828500857e1c140c15020a8205000543fcb07f203f286f9417c807cb8779037940bca09e401e587b903b940dca1ae40ae5e02e41ce5067281390239600e41f6507b281d906d9705b201b2875941ac80acb04b200b2879941cc80ccbe1a640a65013287190319604640865003287e903e9703d20dd282e9407483b4b06d202d28269403483d4bc1d480d4a1aa505520152c3948194a04a504520052e1f240f25039286c902c9603241d250692814902497f00920f12838940c48344a0a25808907094184a04240825c00483f8a0fc503e20de2c1788078a1dc506e202e2f04e200e287b141d880d8b0d62056280b143988198b813102314018a1f440f4581d106d14168a03441d45f06a202a28251402883c8b07220322869141488048b871103114088a0844004587e103e140f0a1b840b85e03841d8506c281610261601841e85074281a106a1705420142872141908090b0442004287c141e080e0bf0d82058280c143a081a0b02820482804143c081c0b818106814140a02041c05830101014100a00041ff9e0ff807f90dfc82fe00fe61df80df902fc867e027e700fc0f7c83be40df035f3057c017c873e419f009f3e08f800f90fbc83de01de61b780b7901bc875e035e702bc04bc805e43cf01cf3033c0d3c829e404f038f3c18f008f20879003c0fdcc1f700f721bb905dc01dce1db80db902dc826e006e61eb80eb9035c86ae02ae7fc057039720cb9025c045c802e61f380f39039c86ce02ce7019c0e9c834e40a701273009c0f1c838e40c703473c147004721c39061c021cc107000721fd907ec03ece1bd80bd901ec87760376605d809d900ec87b603b67c0db035b20ad9016c0e6cc19b009b208d9006c0face0f5807590dac82d600d661d580d5902ac8256005678796039640cb21a580a5980960716418b204580859c00b03f320f9903cc0dccc173007321d9906cc02ccfc133003321e99074c034c86a660a9802990e4c832601267044c004c87c641e300e330d8c058c80c643a301a33c0a30123201190f0c070cc0c3034320a19010c0e0ce0c180419040c800607fa60fe807e90df482fa00fa7c3bd01bd205e90cf404f4c03d03dd20ee903740d74e0ae802e90e74833a013a608e800e90fb483da01da786da02da406d21d680d69815a025a402d21e680e69c0cd034d20a6901340e34c18d008d2086900340fd4fe0fa807a90dd482ea00ea43b5306d402d4826a403503d5383aa01aa435520aa802a9872a032a4095208a800a9e1f280f29039486ca02ca603281d290694814a024a700940f14838a40c50345305140114870a418500853e082800290fe483f201f261bc80bc901e487720372702e404e4807243d901d9303640d6482b2405903993c1990099208c900640fa4c1e900e921b4905a401a4e1d480d4902a48252005261e480e490324869202927e02481c49062481120212600481f8907c481e206e2705c401c4876241b100b1304c400c487a241d100d13c3510151202890e440644c0910111200890f840784e07081b09058480c2074260d0805090484804207827c1c100c121a0905040104c38101812040904040004e1ff00ff103f886fc02fc603f01df106f8817c067c7827c007c43de20ef006f186bc02bc405e21cf00cf1c09e011e200f10fb807b8c0ee036e20b7101b80eb8ff06b802b8825c402e03ce20e71819c069c414e202701c71c18e008e2087100380fd8c1f600f621bb105d801d8f0ed806d8816c4136003630f58075881ac43560156380ac072c4196204b008b1802c07cc41e6207301b31f05980198874c41a600a6304980098878c41c600c63868c028c404621c300c31810c020c400621fd00fd1e07d01bd105e880f4077460dd005d104e8807407b470768036886b4415a005a30e6806688134411a001a3f0fa807a881d4436a016a203518754035440aa209500151c3ca01ca206510d280528c04a038a20c5102280428f00280fc883e440f20372305c801c8876441b200b238264006443d220e90069186a402a4405221c900c91f02480448802443e201e2303880d8882c4406203a23834401444122201101e1183840184434220a100211e1c100c1102088204000461fe00fe103f086f802f8701f00ef0837840bc013c300f00f7083b840dc035c3f82b800b8439c20ce004e10470c01c03ec20f6103b00db0e0b6003610eb0835801586096001610f3083980198786980298404c21c600c6181180218400c21fa00fa1c0f4037420ba101d00ed0c1b400b4209a100d00f50f83a801a8435420aa002a1872803284094208a000a1c3e401e4207210d900590c06403a420d2102900490f00900f10838840c4034430510011087084184008438208000843f820fc007c186f002f0407821dc00dc1f81700270403821ec00ec181b006b04158202c01cc1c1980098208c100600fa0c1e800e821b4105a001a0f0ea006a081504128002830f2007208190434801483809007104188204400841801007e041f0207801b81f05c001c0876041b000b0304c000c087a041d000d0386a002a0405021c800c8181200220401021f000f01e07001b01058080c0074060d00050104808040078070700030086804140004030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x993067c859ac15160cbb18044df263e16168b044587a2c12760abb12044f7265a121fc896e4ca824721225c99b04820a2739316b304c9827ca63931e190b2a487263d02098906344bb263e0617d29b64c5acc12763ac98445822ea55930ddb0bed8222c3d1608bb059d85acc132617d29464c586415f130c98f4082e242be20c6897a4c5f4c6e9308f30b5949d2610020ca9059e85ef42cb6095b05ad8222c3d16178b0be5877ac3fd60a1b061d824ec12560b8b0fe98d82447e20829061489c2418d21e1904c4859543d020c730b4287fc41a2527898f7282c141b092b898bf28368c531123899644858c4124630109ac4c5bf4167925898ff18204c3c112989859e82be414d6166b044582a2c12761e5b17784aa2615a215fb05b848a2619a20b689e44c364c13e52c8985d18233411c52489859e858ac12563089844587a2c1276095b17784dc2617720ab89384c20042be20bf10f40832d413420a0c9684ce4244011350986c985aca4a1317930be94e4262f960a2b044585e2c11761f3b12044d826195208590bcc831a25413162b06958222c2f16093b0f5d890262fa61fd304c98c0263f6616b29004c2cf42f963831059e828ac2f1616fd0f9d87f4a47e308010570827843d0135f1859e87c2c1716088b0bc5824ec16b62ef18fe98dbc62dfa17bc9378c2da46ac20bb29578c378c2d6532f18f458256a45e30ca90b15822ec18d216b3042c859942fca08291fb8c59545ee3082b0f4582faa4ee3173d187087e8c67a13371844587a2c2cb608bb0bed8b5824ae333310fd74e5c6100208e10b7087a0242e30a590f668378410521e0d1d38c30ac1b16091a9938c32fc15fe083705ff87cbc3fbe15ff06c7831fc12ee3e31064f4bec61802173d0f5a85ad41482177d0fba85d843f060b0c9ad8c5ef43fc61fd29cd8c24cc556216050f5c892c42e7a086305a68590c2ff12ab18b9e8d2c410c60b4d0b2182fe2696309331258ca2c471630b5d05d94a2c618020c6305a687fcc1ac20aed067a49cc62f221e809d98c7f642fb20ae49998c7d0c2edd2331845185f642cf12d318bf2859526a630c5d0f74494c63d9a0de111e88a7443c192131850282cda7c631ecd1b184b8c62cb617bc9b18cea84674228611518c232c3d96088b0bc58596c1176083b16b04e0c62f7a283184458596a60633491059d480c62f2617bc9fe8c2f8c3fa52fd1840085a2c10561e810fc487f2267a30a430ff948f4614b20de10f6685ec26ba31fa30ff9497462f6239d198e8820aa53a31e1b18e8c7a2c159521d19368834ea7da3088b049d4bb46127636d18445833aa4da30a8b04cd4eb463d6a0b7506864cb4616ba26109168c5d7418022f510ff0828441482167b1a28879ec190e0b6897a8ca5446c420d3d0f948799c16ce087b06bd87c1c2ff60b69044c879c252a309331d2882da42d0e177b044b8994616ba3b109d28c7a6415321e710f9482fec58a31e7b06834d14612661fbb0b3d821ec3cf61e670b8b8f7825f230c01069e8799c16ce087b06bd87a1c2ff60d990fd0835c24b2309330f8385a1c10f6177b06938799c112e17d5069e82d747fc1329185ae8bf82452317db0f458786a59231fdd06cc4d2463d1617da9248c990416d1389185b487c1c2d0e087b0bbd8799c112e0d3d1d88c5f7417652b11856887bba66230ad1060f48c4612660c870b938359c2e2e0b69069e82664107a17d51708c5dcc17653611856885fba4c2309330afd85fec10f60d7b0f838345c16ce0b6905d9820f41a793011855c82be24023091505d94ff862fe60bb297f0c24cc107a099905d985f541a2e087b06934f7861a7a0b5d1af0c20f4176525e18b9e8239c2c2e177d10f0c28cc17061e329770c21ec3e8d36e185fd8321c5a0209709570cb0842d6532e18bbe826e43cf20a03063c4d38612b61e8b055d4e3861a2e28e1843d8799a61c317dd0fd182d327ec317b305d94bd86167a09c319d049d86167a09c31d504ad862e7a0bfd0601878ca7ac317e5047c4b586584236609ab0c34541b31256184008d004195129618f4585a2a62c3080106708e3027cc30a7b05a34b98614f60bc69b30c2cf444c20dc312308c9862c4616b29130c2cf411c609c31a30c282c2d652461859e8370c4e4128618400832a47d421e8106e8833842f623121062c831a267430b3d0f8585a2c1716088b0f4585e2c1bb60abb05ad8c2827d430ca90f708f88462420c689d50c2cf42c56092b06958222c3d16178b06ed8256c3d7630a1961085acc14161623047189c863d4617bc9d90c7f7416d12b218654831bc135e0c689e90c27741a792d21869e87f744a43175d05b44e4863cb2095905b44c4863f3217d10bd84f88618b20b910fd84d8863c0e0d07043d879ec1a2e0d671e10cd8041a792c2186058368c11c5242184008796c16b60a8b0bc582e6c171631410f4049f06167a1ee10bc88eb04698217bd0b2d8222c11960c6b06ed836c43f620a5504ca8238c16f229009d60c2cf4143632c184458596c798309230bde4b3063e120a409a60c7b843e6a1e0c9c60c7b843d0128c18b2d8796c16b6088b054585e2c14361e9b05cd82e2c7a81234184458366a7a83080118a087a042e6a16ad04a087832628308010f3a825b42e42160c9b20c2ae411f12641843d87c1a748317bd1520c7a0464830b5b1120c5e2c17153c41842987b1258830c010b20820b44b021e7b0b3d8341c14821f290454829843c920d7119c0c57ec10f61f0716c0c77a416d135818f1185ef24b0317171b008da0253030c010b3d8341c14820b490f944da0617f60c8706b38aa0616e20d71069e87a6417d20b689a40c285416d12481843d87eea71030a650f128595261030c010b3d8341c3e5208a905a48ec062e120a409580c5f941b4616f89180c321c1ae22d018f9882da26a030b6904988290272030b050f424a406180a08789880c5a743dbe177f047f8d806600209329300c30042cf61ec70be3829043e0a170906224d0063d020c690b4587a2c12553001848582c2c1765) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e4c9aaac26243d0125559c48824ca72ab1e0d1d38830a262ab1f890ff8895827cab0a750f404b95616d2173106b849956195208bb0f5d8222c2f160b2b0695831a46c12385585f887ba250ab08b106b84c1561a4e1f270453821ec1af6177b0f8385fec2ece2a8091cac7c9c2fa93d95849987c1c2d0e087b0bbd8349c3cce08970bea834f43eca269586ee82eca752b0c9d1b8a8a4542cc61e07058385c1c6c42087b06bd85dec1a2e1ee7048b8e4526e2b16630f8385a1c10f6177b0f3382b9c182e0897069e8e4563d862414948ac22a43e520d0913a24f8564ca20d3c970acc8542faa32050be287c4c14653215849987d94108a0bb305a9828ca482b09330f19858cc12e61df305d94ff963dd20c6897f2c7a2c6fcb0b3b0be949f9611522c5112c04af9614de33e58f578329416de21e496f2c9114148135e5860087eec3e0e29e5852082d4416d121e586d78fa94169230e5059885abc3ce215fb05fd821ec3cf61f070683834a41a1233649872c25bc16620cd111b2835c42bf6087b0f838cd9669023e2891b2c3554534a1e7b05138d994162e0897053d85dec130e168710d24d99640ca0b690443829ec2f4e22658600824cc147a1e8d05ae835343c9a25a505d948196180209330fee836643d1a0b5d05c382ecc1af61fa706a6879344b4b15f305b082892534b0c8706c38869659220b689f52cca942d5d2ea584a4834a26d4b09330bf48fd12754b17d50b0a82eca654b0c010b9e824cc12de3b4512e2837541aaa28250f838221c190e1687043d829ec3cf6177b0fbd82a5c2cf608e7044b829042e1226250bbe8a89416ba1fa305d9498963fb217b504904a8962e7a09330bbe828f416ba0bb3066987fca704b1fe30bde4a096404a30258f9889482404b0c010f38857ec17f6087b0f3d87eec1a0e0a410b84834a41292252092e2c300412660b710afd82fec2ff6087b0f3d835ec3f761f07068b8341c3e4e0a411b0085c241a52094905b485d947e8b17d50b0a8dd163eba0bb293a2c252416d13b458600833443ea20a41063d859ec488a0a7b0f3d8355418e20987064382da412922c909322c5c8c195d3a45848887eba548b089d0b8e85afa448b0ca9062c87e6418d134458fee834f2488b1fbb0b3d821ec3cf615fb11804fe166c421f2897c2cb61410013785840082cf414d6165b0bde8918417862d85903482be26b0b09c3059e496163fc609ac9cc2c31bc5e0929858be5830a2630b17930be9879b44682093a9b42c29043f76087b0f7d82c42650b175d196848a163d062a289e42c30041a2e1717043d879ec2bf6167b05b88fc163ea20a409782cc0143f2e3d049382ccc641116093b0fe987ecc5e313d059b04858ac1a56088b0bc5824ec3d7617d30fe982cf4138626058fd98d422740b0bdd05b44a8162fba0d3c9902c24cc142a161505b482ecc2d0e38058bbd8225a500b087b068b4c01610020b3d15fc878042e0216bd04de8c0e257f32df9059e8270c3f2e21f896fcc2004167a09010f8082af43d7a31d890fcc20045a12082906148d5e42be22059119c87a8c6f921e810f50826841942236904c989de411160a6b19bc833e24ef3093b0fe987ecc42b133798bd5822ec15722d79859185aca6af325b9194c8c9e42ce60bb91b8485eac11161eeb049d835942d0a1fd2993cc32a4167a23d9175c8222c2c5617ab05358596c13760c69055c85ef448c20be50b0c82464164616f90b5985a0c13e525b9995c88f645d72088b171c8588c7a712eb98ef5824ec2caa1fd30bf28c02265730801059e859cc7a72088b061d824ec3fa616850b7e8344c4e321ff1119c8df2458523339865087a0246733c3911ac4f4e619520b3d0b15822ec5c720c690b5987cf42c322b88971cc32a42c560a6b0b2d831a448c20be514644f0e610020b3d0b8087c0413862d091d344c0e62d9e31d8901cc371c178e087b053d87c1c1a2e0b271c90884a247b30ca9045d87aec1116178b0ef5834ac4ab131d98400832a4167a335906408224419221ed70f5485ef45a122b890b2d8256c1852088b0f458272c12760abb0fe985acc17c617e30f044cd66175e2359840082cf43d0209c31af84956618d20be50b2a4a5661b2617d298acc5c8c139921598be5830ec18520bf10ef88344a74b30ca90bed820ec3d16178b041587b2c185208e90fd84a16610022f610f4048166167a1f3d045e832f4157a16bd1f0c880246be208290fc4820043f2e1e809cccc7eec2cf6087b0f3d8799c2e2e3c209b4cc58ac564126998bc5820ea75330d711b5482e9a65330b3d0b7e8248c53512c9986548922418d1249984668b22445221e0c984cc272c127625890fe94bc664e322c2914c449c661b462461158ccd3842d65331985358596c48c20af8968cc222c1bb53519849d87cec1116178b0b15828ac48313e198400832a415021f71047887ea410d2088f0b478f72258332a091c84890666c120c289c0cc2004158208c106148e7443f612fe98f7e82cf26fd31fb10474831a277d308010654885c44a621e0d0b0c822441436161b0f0d8246c11160a8b0f458362c2bd60b4b056582fac2fb60c2b0b9d87ec411c60c290be9823a411e6174106a887ee42caa0ba5046285de4102923698be98260c1276088b0bad495a63fc61fd310e882ab262d31f4905b4485a61ae20b710f9888a226cd30b310520499a62cf60a409d34c7e2410512a69840082cf412ea09a10bde820a42cb63869844585f2a50d31ff10bf88344a40d30aa1047c4fea6167a174b05358596c2f7a2461057c823e42c7216830b1885f4c60622c8894d4c7f4c1572093b044585eaa5d5317e30b594daa610f615fa9354c24cc2d0e177b044b8e2c245530b230539879443dd134a985c485f224953090505688a2a616e215fb043d87c1c4a412f2986c4831a26e530c011f14821ec2bf60b7106b887d443e620b3105b482904190e31298f3d859ea425336010bea4f8a63e0e1e8705b487f743e620d989514c32a419f208f9068c858c258530b3d0be987f4c2d06) (ReplayFast.packedGroup 6 0x8e7044b8c1b249872d430bea880e41a4e1f27043d835ec3e0e17fb05b4897341a6e2dd504f482dc25a871ff91ec1885f24a870c9d1d9e8cc7414813143860085cf412661759066c85e3c193a303505b487c1c110e1687043d829ec2ef61e0706e38799c140e08970f94829141a7a0ac90f8989a52470717210f404f60e12661f970b67823dc1ade1eaf16ae831bc175e09af0f6787b9459061f8f1c5e832747a3a33ac9641c5b24124a33fd0b2082004166e1e6f0482832bc60062c030b90830e44aba0b2105628cd741a0a088b06b582dac3bd60a8b0f45859ac12560abb15808d82446aa16b30f3285952580708010f4082f8470071f0b04458792a60070b3d057088fc460ba0b8b051c85e2c16b63cc099fec300414821fbb0b3d825ec16f6087b0f3d835ec2ef61f8706e38799c182e0c870b8b8271c19ce306d05b487c143f5e176904f082b8447e23acd12b087c2c17ea179906c48222c2f9617c904f8831142c8a0c93059b824141071217d86008d8f43f2e16cf047b835bc3d5e2d5d063782ebc135e1ee51c5e824943d9e0a410fdd859ec12f6087b0f3d835ec3f0e0dc706438271c16d21f050bb482cdc3cde090506578d2f43dda0b1d1bee821bc3fe239cd04248c8b470d21fc89a5eca7543bd2273c9c5ec30043f1e0c9d1d9e87b3c14812f3d8b15831a26e7b0849056249cf610720c449d9ec7eec2cf6087b0f3d8781c190e2d810454494f63f76167b1ccc821ec3cf60c170b8b890526c7b164104d787e5c2d9e08f706b787abc5aba0c6f05d787b94407a092517ee480f66bba3fdd864e87e3a5fbb35dd1beec7bb4163a25dd04374af767bba17370b0287cda7bbb1e05048287dba6bbb175d15d649776100221dd196e8fd746ab921dd840085e241b121e8112b087c2c10b230ec996eccd74111617cb188e8d3763c56092b054587a2c15d60b6b1eae4fd763e16168b044587a2c2f96092b12e44cd7612d60ceb1eaec341415892d5d91a682cda6abb0c390f404957619d6315d0445877aa62bb0ca9057585bac15161e8b0f15832ec3cd6360911aa859542cca1e65063485acc18622b00982ec20043d021f0b064585a2c1316088b054587a2c1b161deb0575824ac1576176b1b0488d541a0a16550562859944d3b0d8912b04ea7610021e5b06ad82d6c15160d8b0bc582bac2ed60b8b138e4c2765d5a0800904ec222c3e16096b067589c763d020d050bc482b12663b33ad04998f4763c0e3621043d87c1c1a2e335505b44c4763f92082905f885e645641361d859e87abc11ee16cf06b7879bc18de0baf04378249469da17bc940ec30042eba0b690f838221c190e1687043d829ec3cf6177b0f038371c1a4e1e67060b8281c188e0c27054b859ec11ce08970bea8f6b4148233ad17b64f3b618520bf113164d3b6739a24ed842c8e3b62cb639cd1876c222c17e229849fb6c23a41aa12f6d84998e2c42e7a0b5316b687874147a08c91a364b5b61a7a366d0b19495b6120a26449cb6c5cf419ea1f530bc1830ca7cdb0aaf0b02899126cdb173d05a983774146608c90649828943f06177c9a36c7fcc144a0c430f7c822e260db173d0f8e834f4482a37ad866182b0c2ef93bad864985df2575b0b5d12aa4ceb6193a170904544f6b61802173d049985d643eb20cd90522820943e2633d49756c7c2c6f0a1e809356cc8b470d2262c9556c2004167a168b0b2585e6c3d021e75050682cd4195a08ad0bde82db42c720b23062982e842d660c31132a4f4b610021fff0fc487b243d0217350506829b47c5b16ad04d6821cc2cb9262d8414830a4171231549916c32a4167a162b045d826ec18d2360911aa82e2417ca0829041587a2c17d616550f3285acc15ba0da304f98314c798125cd912682cda739b0ca90b2d8256c11161e8b0be5824ac609926cd85ad85ef2759b08f70fcb82cf4619a174306a187e3c3cde17bd192088fc2619b1f8f04f082b843f2e0b370f67831bc449a285911a6c7814155d3d4d8b2d8256c11161e8b06ed82aec58422d7890a6c5cd43c193e4d8ff885cd472a9364d859e8fed43c1a160d0f7e881d2449b17d5069387c9c10f60d7b1af285fec16e1304d86348d8241712082897c6c2c6412d9378d8be58a0c47f693b8d840087ffc3f2208c10ba0859741b59358d859e87ffc3f121e7505e8820a43dba1f950bb68238c3e061e529546c20043c1a160d123a85cd43cea2a409246c200419520a591b068222c119609cb0be58286c47a21fb10f06858342d4208c10f4089584171616190bc582f2416b624750f044d83619520b3d0f85858ac2cb608bb063488d5467ea0acb0f6587a2c2f161e1b041d878342c1a08e31dfac7bf4110617bc99fac2004195223d10fd8827442c321e81046085d043c1a3a7105e44bbd610020ca90b2d8256c16b6088b0f4585e2c119617cb049582e2c448a0c690bd887ec42c3209d10f4085d0417921f8e99bac5cd43f121e809ebac5cd43d012d759b188c2d47f6925758bd887ec462420dd10bc8895827ceb0ca913b0831a4624208cb0f658222c2f160b23045d820ec55c12475859e878342c1a0b35103ac59d42f793fb5859e85d0c1a8617bc93dac20042cb60b5b044585e2c11960b8b0bd887ec41ba2273094dac274418d131b586548596c12b60b5b044587a2c2f1617cb049582e2c18d2360911f882e24179138b59d648286a516b1fd10bd84c2d62cb6095b05ad8222c3d16178b0465824ac17162860919ac5cf42cc61f531d1a85df43e261f670f19821ec15ce1ec2971aca5841575363584458232c3f613a358b9e824cc16a61f5305d985df42e2e24358f3d8239a706b098904144a0d61a2e0bb2981ac5e3c1a1208a916ea8b984120d27d58b8b82ecc1ace2a0499eac2d4c176523d58f3d85c5c17652dd5860085cf42eb20cd906224a7561802173d06498fd5410f61fbb1af28290419121fd90f2282f1c3f8e0a7b06bd8285c15f61e330ffe824827eab173d06e38305c3c661de904018791266ab1f5d1d8848d56181634609eaac21ec174e))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e7905b98984241770b6f0600824cc2eba0b690f838221c150e1687043d829ec1af6177b0f038351c3cce0a0704a38225c1a7a09b9101d82ca415920ddd05d982dcc14f208210f3c4e0ee2e7a0d0d0bc185c32407736db06004ff6e2bda16be97edcef6c6c0137db844e8876a4fb737c91af84ef6e1a2e0897043d85dec3c0e168705b4824243c7a08a894edc5acc1b460af890edc7ebc7c620b36976dc5d4416e136db8fe08288418f13adb849987c1c110e087b053d8349c3cce09270bea834f42fe60b14906dc24cc121208a90f038341c10f61e7b068b85c9c7e893d5b8482832ba5ab71fbb0b3d821ec3cf615fb064382dc411a20b68972dc24cc2cf639990f3d83774190e17171ba282da258b717d3049d8222c12d60ceb068285b1240b725711b1887eba5f370ca906d287f7c2c16165495cdc5e2c3e75339b940e8930c140a229b18a187e3c4a860c0094cdc781c1a0e1707043d879ec2ef61f67068b8359c122e306c914dc5b2414b20d6f104d4d26e10020ca90f85858ac613729b50f404826e3d5e092504d7823dc3f2e211a9d8dc37942d652b1b8b5387a9c134e087b0f3d835ec3ece0d1706b38785c60d9211b8b678d86a7c370d8904f282b126c3721cb054a87b941bca09e516f58f32c68352c1b8f66830fa68370c6f0f678aa2c3cde2feb100dc222c7fd708bb16bc4bfae195208cb0fd88214418d20d2b0bc587aec5af12deb92e589f2c53d60de119454a7ae175e2a8b0600831bc6e563de3040082cf472d61e810f858322c2d160b8b044582a2c3d16178b04658376c3e960abb05ad85ec42d661e3116658fed411c616230b5185ef272d70ca9059e85cf42f1222ab04818d6ac1116162b04b5833ac18d20d050bb48271416d21e930f818340c3e0e0c870471821ec3cf63a59060b8239c3dda177d0649828ca6b570ca906a58232c2f961fb106e4823a418d20d5106958eaae2f161ebb1955c348c2d6522ab86548bcac111608cb04e585f2c3f62082906e4823a444e52f2b9c9582cf26e570801059e87d1442563fcb0550878e42f6208cb04458e4ae2cb608bb1895cc9842f79212b840083004195216410520859ec3cf60c8705b485da418d2162b04458232c2f961fb10ba0837227f970b3d1e3985c0c58c527cb86008cfcc2e792bcb8400832a47c4208e90f4085e241b9125cb8600834bc2e3e3da305f74872e69960c6f0f378eb2a6d971fb10428895d275970baf11658b5d4599522cb8f668b32a79970de11665c7b3c651534cb863787b3c3cde2a8b05d78e12c2dc23971047087c2c1916168b04c58222c15161e8b06c5877ac1bb60bab057582aec2ed6235506828595458962c63047185b142ce637489625cdcf468970b3d0b8182ce270970c0113f98c42c1482164113898c62c451608510b3287ec4471708cb0b658222c1b1608bb0bf588d542ca9318b840082cf458c61e39055085ec4658208ca9545c7b34651721c30fd748a2e10020ca9059e89c4c2e063c730bc482a842f6208cb05658222c3d16162b0f95825ac19d6082b06348341410521f19043687b1262171fbb0b3d82dec10f61e7b0bbd8799c182e0c870b8b8339c60da0b690fd785da43d9a33e30f218fed44a7a1eed177a49fce1802173d1cf98cfce2eb208d9066c83604179e2aa306e74e7ce180226b30f218e3cc2c820a410b3d8dc8c4a7a1e7b1fda87b343dda0c8705b485da45de938f38400832a4167a28730b818f1cc2f120aa105b185ec411960ccb056585b2c11160a8b0f458362c11760dcb041585fac46aa082906e48595419d222738ef68782278e708010f4082ce419163873854582eaa50e70801138985b34199a1f631ed987a043e16088b0465877ac52653db3865485e2466ba088b06a58232c2f961deb06e48595419d223329359c2004180223930f6685b34199a37230520859044fa6209d06548352c119617cb0ef58a4cc2f120dc91a9988cce1aa209b104e88844a6a670ca9067485d8c2ca929338400832a43d020c8b0b458262c15161e8b06c587d2c15d6092b055d85dac46aa0d050b2a82b141b121e31063482ba4136127d3840082cf465a61e810f858322c2d16088b054587a2c3bd60cdb05d582aec167223550f9e859542ce61f229969c2004195217890f1c82a846ea6088b06a58232c2f9609b11fb6837226ea70ca9059e858ac3e56096b06758596c11760d050bde88d543d8a2c5304d88a94c15d208e90b2a8bdc41b912a538654831a43e320cf319304b14e19520ccb056585b2c15161e8b06c5827ac105617eb06e48595419d2162306b248e4e10020c01059e8cf8c6e460a410b2089c4c58c60aa10bc4878e42f6208cb0f658222c2f16096b06758596c1176083b068285ef446aa1ec50b118dd2411c5271386548f84c2f12335d04458232c2f961fb10bd88372413a208e91089cd37418d13e138400832a43d021f0b064585a2c1316088b054587a2c1b1608cb0ef582bac1576176b0fd888d541a0a1655056282ba44d3933e386008a78c7bc716410520859ec3cf60c8712904a78e10020ca91ab18838c1b1217890f40895843e16168b044587a2c11961deb055d87ec446aa0ae90b2a4838e1952335d04458232c139617cb0fd8820a41b920c1d0474878226ac70801059e8b18c1b420aa10f1c85ec411960acb044587a2c2cb61e1b0bde87bf418192c63840082cf43d021f0b064585a2c11160a8b0f458376c17560abb059c88d54190608e29ed1c58142faa20390693821ec3f761f070b638290416d21f0505ec8322418892aa38b0285f5440720b2716ea8291414f60a930ffd82d1c151209e9063c4bc8e2ed20b689b91c7eec2cf60b7b043d879ec2ef60d270f338305c2e2e0ce70bea8c1b4123e160504f74b88e10020b3d1de187ec43f221e811111c2e2c2f160b5b1ac04d08e1a4e17270453821ec3cf6177b0fb38345c2c2e176718364ef0e167a08cb04458788c5c613dc38b9e82dec4a7a177b05618330c19ce177c90e1c5d7416d21f07064385a1c10f61e7b0bbd8799c182e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8bb0b5985f8c3fa60d3b0545823ac2f0a1df10634827941b12085306e2484be12660d17064b8f7da6c5f17cb049d87f4c2fa60a850ba285f22785f162b0495834ac11161e8b0bc5824ec16d61ebb0fe985f4c160a17e3187b4af3e5cb60bdd1ccc48f3e6d0231291d074b73e12ba26109ae7c57c43dd21e4106144a73e167a092b069587a2c2f16095b0f5d8eb3e55e217bc9567c200419520b3d0be9824ec1a761f3b044582a2c2f161f0b0b158596c2eb608eb0515826143d0a08130ef885fc42f7a0c690f4082a8c131209830450820a25c9f0801065482cf415e60cf304c9859542f7a0c650409831a460ee17f10f408262410520b210f8c4de3e167a1fd30be98204c132617bc91c7c204c3f2617bc96c7c2e4c2fa5358f8654858ac19d63e1b06344c63e18ca0c6890c7c7a143be20c689747c2ecc1a2a17d49347c92441a4d3a8f8b15834ac1116178b06ed824ec3d762f4904714e23e15e61ef30be98c0c411c53f0f9d90834f25e1f259105b487854652220a69587cf43c1801330f8535822ec556d3d0f86b882dc41a623f049287cb46411c5390f8654824ec6a32088b0ef88bcf25c1f088b046585ec24c1f0b311f824e83e18020d71176d834c414813c0f8f0a85cc42faa382706b84e03e2c560d2b044585e2c12761ebb0fe985f4c17c6350895fbc59542fa60af3040a4f7de3fe60bb296fbc7c1c2d0e087b0bbd8799c112e21f79f0a824ca7def093b0fd987f4a6def0be51e5b49bde2e2e37449d7bc7eec10f60d27117bc5fa42fa93cf78fe985f4c11e63008927bc33ac117616c5187bc2e4c2d6520f784298bb9c1276088b0675822ec763616c499bbc30041266091d172d82904121208a90f038d8843eba087b06ee8a0d26cef0bfb06438b95274ef173105b44a9de1802167b0683829042e120d289a3bc5f8c6d6e3fb70fe94a1de2fba1ff2983bc7f4c170a3fb7869d82a2c11d537b786008258414c20bf895dbc7a2c2ce60beb0b2a4f6de18020d7105b8834c42e6229e494dbc30041ae20b71053087f04148136b78b9285f8c14ca0984955bc5acc656f0da31eb048ade15a20b709e5bc5f443f321f790535859ac11160a8b06a58232c1bb60cbb05d88b0842d660b230691835427a6f0c010416835c416e20b3105a882902626f0c010f94822a43c923b009b1bcc0dc11c62c211aeb824ec1116165b045d8d982686f0b3d06c982a8c6de209d2981bc5f6c56ae1e8b06c98df926faf0b3d1fcb8e55c2d660be30b118274c5baf1f030bde4d75e167a17d30fe9823cc3e061fb30b7e89d5a5daf0801049d82cec2e76088b0f458362c57cd3cd784008376c2fb6083b044587a2c2f161f0b0b158786c3d962de693abc5acc69c217bc95abc376c2fb6088b0f45822ec16763fd10b594e55e11760abb044587a2c1436168b19cb4d95e1bb617db044587a2c3e161e1b19cb4f15e1bb21784962bc2cf44dce17d30fe985e4c3fc617bd1fcbc596c16b6088b0bc58286c1716339798b08aa32472f31610f3a858325b2f0ab106cc4d65e19520b3d188b87afc11be0db70f4f85afc18be172506098bb9c12760d3b059d8222c15161e8b0b15822ec11d6081b04cd82fac18d222450604831942caa178506f285acc18ba0dad04fe8348c11693117859b87b34742e099f054f89b9c5dcd3a178b928ef9c702e2ee70be98297c3d26094906124e05e1276173b04458362c3e16165b048d89f9e62c2364c9df3c304c7dcd2be78f85858ac1596091b16f3c7a0462c222450b0685a842f6131e7849d8cdc416753ee7937387f4a5dcf0d25042985f4a4dcf093b0b9d8222c1b161f0b0b2d8246c62c224749273cbb842bf538e7976d85d443bf63e610f3c4fd9e18020d710afd821ec3f761e870520879241b313d67865c827e25acf0c0105d78ec9c4e4e2da70faa83394462226110f3d8bb6c1a0e1ea70473822a43e520a210fe08588415320d3d0f338259c10f60a7b0b2382d1c13721679107d8876a474f2b610b49897825b4f2ebb1cd38876a4b4f0bed06db4e69e62f60c011fdd826e44076327b1c3d821ec3ece2e7b053c831e4184220fa9653c8c443cf60d070f9482a64193220a7869e85f542ece177b045349c9e19aa277a9d93c7bb4193a089d0b8e8a49c6c020d17043d857ec61f5292791c38ad1c678e16250b4a8c09c2e4a0d250f4f82a7c7c620a151a0385f545db638278f93835ec2ff530278bcf8c9c43c4a2edb06af85fec142a0d7b11ca4cf1e7b8e2ec719384f71e1952160b14a38bb1c116e340706328871e59322a0906344bb1e5db615fb0efd82fec2ff6087b053d879ec1af6164705a38341c3e4e09b9101d89d1c12aa09291f1449d1e1a520c990bea4ad1e2d4a0bd90b848e51c3cf60d07175289802728f314704994a51e2d6237da98a3c791c2e8e17270b8b826e414f217d5068a82dcc1765224786548304c3fa6093b069d82cec11160a8b0f45858ac12d608eb05f5831a4448a0c65138348e1e19521fa50faa8795416ca0ce5158385ac47c623271152287a7c2c161725060987f4c12760d3b059d8222c15161e8b0b15825ac11d60beb0634889144e0f0c0913c485952560f09330b688d01c5db615fb0efd821ec14f6164705d387d9c1a2e0c9705a3826e41766083d157d858a46e513c078bb785c942d5d34078400832a464e20bb7045b8582c2e4a0c130fe9824ec1a76088b054587c2c2c56096b0675823ac3d020c69060483614160a1ee50429830e414920dc4957dcd3ec1a520d070f3d82fec61f534fb8b9e82264466227710bbe4c3ee5db637da907dc5cf42e1a383b05fe85df24ef71ed51b008345c3e2e087b06bd8781c1a8e09470454826e44075317b85a3829ec12ce3444973dc30042e7a17d90f108e0ec2ef9327b8f538269c3cf60d7b06b382c1c60f5387b8f038799c60f70b29103dc2a641a793fbb8600824cc2c8e0947043d835ec3c0e1e670f8b834f41532083d059482ecc14421fc105b9825e25d770933176d85d442bf61dfb043d829ec2c8e0d1705a3826e46c02) (ReplayFast.packedGroup 6 0xab90b418b0a416422a28b570c5f946f1e099305c98796c12b62489054587a2c6c12166b0fd5946046c8144e1869e9e38612ba3b10ac70c596c1176205ea470c32a4167a1fff049d82cec11161e8b0ba585eac14d6165b045d826ec153617db0bde85acc11c617e504c9827342e4609f3055c8cc645f0a0b190b185958610020ca90fb8833c41b0969618fe98fedc1b0971618fff8204c3fa6093b059d8222c3d1608bb054d85f6c2d662c210f1182732b4c30b673130835ec166252618bfd835c2c4c31e6705b3821ec1af617fb06b882dc43e6235e4b230c8fc47309446184008304c3fa6093b069d8222c15161f0b0bd5829ac12d608bb047582c14130a36b705c285c5410ca16b3050482ae41b4665a0b1d0c2cec3d1616ab05f597c82db430c010fa8833445bc955a19f688596acb432f850f40516861a2e1717044b821ec3cf6177b0afd859ec2d0e0d711e9b8b402dd4308b10499952841ae209dd0afd85fec10f60d7b05d38345c192e0b6705a68d80417660d3d0fb6824543fe554a18499822c41ae215fb043d87f9c1a2e0c9705698d80417660915143b57c8619521fff05d2826a42f52165917cd51c86195217a5058256c8619521fff0f6e828642e321654b190df4842c9143218bf185e12fa430ca9040c8c722da432b3f05d795482ea433285158755486b1821fd3049d834ec16761f3b044582a2c3d16178b0f8585d2c2c5617ab04b5833ac2cb608bb04dd823ac17d617db05158d6148f824021241082c1498421f973a1053086100a31beba10c200442de31bf183b85fc443f268218f9087a0290430801065487dc411e217c8a010c2654ef825f010efb822942bed77c185828d824130a7f40a3e0db3048b821e3939e087e5c6c1173c18fcb820043d0275c106548d464105215f117945d7061002094132e0c21242f9145c1859e85ef4e3820805042a9f802e38308010fcb8d824fc020c3911ac87b9443f216e10b2a825042f9216231b84833141b1216b315c48368c584216310bc6827cad9830801065487dc411e20cf10be483254788158c1b48095d02d18317cb05158222c2f166f410f9d8b63afe83095704528795ade830b3d0b2d822ec759d5741b92087e5c42de08f70f3782cf49a8236090b158222c127617d30b419b506172629cea6a0c2004167a7e410b4183314c2822d09061c8afe446b209410be458506167a16fd11ff5f9062fa6093b059d8222c3d1608bb05f5969041bca3008ad20c595418e63b7f0b595c90610020ca9059e8304c2fc608130f378c2fc9e02568128c08320c2d062ac915048e42411c617d3049d834ec1676173b18df8222c15161e8b06c5858e4117609bb056d82fac129616b30bf28595413e60c65043285a143e460c290be485b34159a08f1048c82f842c020c68a8c0c2004167a17bd0f2d82a2c175617390f908f0e2ad030801059e83254132a5f013c408222c127617d30b4185ef43cb6095b054587a2c1756092b0b9c834046c1178818400832a42c560dab1b048224419220d01198c824e2be0308012a80832a29e030801065482cf4467e16b306f282e4c2fa6093b0445833ac2d360d9b0b2d85ef43d0659012280954063ee20cf10f4251406125a084905b656406190a28beb480c201410aa08950f4a823dc3cde7a00bf00c200412761f3b044585e2c1b560a2b195f82ce2f4030801065482cf46dfe17e306f1821cc3f2e216f11ff85f4c12760d3b0f9d8222c1516178b0f85858ac12d60ceb0b2d85cac14560d050bde87b143c720d890f408a3bc18d123ff840082cf42d060cc50bde8596c3cb6088b054585f2c1756377e9b7fcd9fc42de0801059e8edfc2d6608bb065d8222c151617cb049d82eac2fa6168306628ddfe16721f2104144edfe172617d3049d8222c12d60ceb06828a2fa4aff0801065487a0417c208910548823341099367f983f85acc50fe0b930be987cec2f160a2b19df82d14150a17c8943fcf6fc1679307f859e832ec467e0a8b18df82eac2fa61683069c4cefe167a3cbf1edfcc6fc2fa6378f0b418796c70e60d3898dfc200412761f3b044585e2c1b560a2b049c8cafe3e421ea104144f2fe172617d3049d8222c19d628bf842487b12617f1f6b04758222c1516165b045d834ec40bd2b3f847b87e5c7c7d233f859e822ec1576088b0f45824ec12b61fd311c785f4a7c7f1e6f1b8f8827c175e2fdf1b04858ac12560d2b1e178222c3d16178b1a3b824ec12b61ebb102f4bf7e10020ca9059e87ffc6cbe1fd3049d834ec16761f3b044582a2c3d16178b0f85858ac3e56096b0b2d822ec11d60beb054d85f6c14560b051a3b8261460ee16b30f4a85c5418ca17f11727831a43d02098904148e5c447e208a1059087c642de616dd11b48238c6b0209cc9b2fc5f8c10263f9f05828c97e12d60b6b0bb58222c3d160d8b049d82aec1ab6205f9bc785aca7f3f0ca9059e88a7c2fa6093b0f9d8222c2f16162b0b2d822ec13760a2b0bde85acc15462acf0b8a831942d0a09f30634824642f91229f86c982cf42d660abb0f458256c4061289f869e8c27e51c21f06904fc251474de3477107b4dc7e61de216f05d78afbc3fa6093b069d87cec11160a8b0bc587c2c2c560ceb0b2d822ec6b1e172b05158d824583e171504b2893da583f0b3d140f87e4c1726312a940fc200458b609c506f285e242d661e8105398a3ba57df0801042985f4c58b6093b069d87cec2e2a0c9506f28222c1516178b0f85833ac1176358f0b95828ac138a16b30bc4821cc3d0228ef9ae78200261df0d0504b582dac2ed6088b0f458362c12760abb06ad87f4c2fa6296f0b5982e4c42dd296f86f18b9bc42df1eaf045285aba5cdf0b3d0fc982ebc2f793a6f86548f0bc6c122baf06428221418ca1fd30634824ec3e76088b0bc5825ac14560b0506c485f22575f2aaf14d782e4c6c5e0de50445833ac735f084906e24a6be10be0b0504b585dac11160d8b049d8356c6f1d2aaf985782c1412d60b6b044587a2c12760abb175487f4a615f0ca91b178222c19d6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17fb043d835ec3e0e0b67103d82da2b25309333ba49b324c852094f055f858fc2e164ec912c09a1c44fca1e7b05848341c2c2e2dcf0f94835c411320b690f83821ec3cce0d3d3614c25742f5a0bb30ef9828cac85357c90b858d804159e097f068b85c5c2e3a087b0f3d89f942bf61e070b3d8a6dc3e5157c9aee482b3c183e097f0b8e896044fca1e7b0ef4859ec1a0e6bf124c4577269d9225810f3d859ec1a0e51c90427857bc4fca1f2905848b73c536d51c9a0e49afc43f1d41c9ab64877a44fca0d5d05a753b26163a0c9d05a755b26b9920b4f058e8b73c60aa23cf06b885f542d320b691d6d8257464095cc9864e92622d993173d063e879f4115e0a2f0bc785c2c2e3a258113f2879ec16120d0716e78dc543e520d71044c82da2ee930c010b9e82cb49912594906c087e0418fa1e7d045785e3c2e160c9d12c089f943cf61de9040385a24594e3a9518a1565263f1e173d2524821f42cfa0abf0b85832744b02305513f2879ec2faa0d070f94832643bd2371505b452926b0920c1f0b85832744b02305513f2879ec2faa167b068387ca4536e0c9919c05612618025b891b008345c2e2e0897043d879ec2ef615fb0b3d85a1c1ae20b71176d823446a015b898bae92624193a6688b9c4c24ccb3622011333850e26126615fb0bfd821ec1af61f07068b87c9c5d1e0b68bcc4c30041ae22edb1b34526264b0227e51653879ec16d22d5b068387c1c3e527689843d857ec536d668984998cc4416e245a10afd85fec10f60d7b0f8387c9c16d217d53644c345471614c89866a87954fc1208af06c787f7c17fe0aff0aff820dc3e5e0acf060f82afc19ca08e512b8824cc15a20b710afd821ec3e0e0d1705b482ecc3fd2083d3c8491424193e37290f98879247ece164116b3514261af26d30bc84c2014da620c9eb484c96044fca26110f3d8bb6c100e1688bf04d8fc43c3a258134388af3c3cf6080706838319c14ce540931048253c1a5a7008b104c30044fca6bf10af482e043dde0b650b445502618020d8106e785e3c11ca0b650b4489f92e0130c0104999afc4109e0ce5047282ecc4c220d5306ee835c45db616ed053082902d7e327e50f94857a4ede229b6b1f8c3004cde20c9d12c08c154d0e227e50f3d857a4100e160706838585c3e5276f106b882dc411320a610fe082b245c2a1688bb78c24cc2ee62610b378c213c129e178f06728239412665cf106bc966c4e8e2457105d9573c61802173d049982b4416e215fb0efd82fec10f60a7b0f3d87eec3e0e164705d387d9c1a2e0c9705a38585c16d209b905d9820f46e521f3113b885df4466208a30520859e41ac208030f0182d342be60c32b2b8d154411c5457184589b4c42fba0d713938834f42bf608e50f8e821ec7c520ca705d38325c4ee228b0b338cf03c2faa224d0f93834c41af65260b938ca1542bf6087b0b2387d1c3d7208b10631877e2e8e31e671240948c2c8e30a7b063d511c6741e78718afd89904aea16871868b8225c10f6177b0afd8799c2d0e2a80afd8c200414ca17e30fe982f4c1686085305828dadc1b0a0cc106ec5cec6167a5ed131d8d96c4167943b185c98362417a617c9054287b12eb630b3d1bc7996c6168609430bde5e6c690420d76acd8c345c2e2e0897043d879ec2ef615fb0b3d85a1c7b6d6eb1865485954b56216b306f287f94160a218ead58c5f8c6d6e0bd306a282c12a5636651331885ecc14ca17e30fe9824ec1a761f3b044582a2c2f161f0b0b15823ac1036099b0515995841a466d3106278295c3c3e0bcf1b049e8c4b4c245a111f88d804123e21f70b118347414e65e31068f5b4c61802173d0499822c41ae215fb0bfd821ec1af61f4705d38345c192e1f271b0095342bc630801040485e141b5a0d41045a598c664be30bf3a185e8c61002351904148e43c2fe23554a918c799c16ce087b06bd87c1c2ff63db6a618caa243edd74318654824cceda20c4f052b87bdc3c3e0bcf22d09a7442d661f7305d98a56412760b3b0f9d8222c3d16178b0b1582fac145636093ce89d7442caa0c650634825741a3e08091a545d7461952171506f287f94ab2179d18609825741a3d69d1859e822ec1576088b0f45824ec12b65ed18fe985f4c10262030bb68c30042e7a09330458835c42bf617fb043d835ec3e0e1f4705d38345c192e1f271b0095d44a9a30bb33c68878d4b6a178d1849982ecc2fba09150631884bc2faa0bf913b892d44dd421fc50bf48dca2aea309330fae85dcc781e0b68ada8c5f7418c60d4ca5a8c30042e7a1f59046c82f3c11620d711273857e29aa31f5d05b45d54617f63677066882dc28aa30b3d2f2885acc11760abb044587a2c1276095b16eb85f4abca30b3d0551823cc2f7a55a10be9599465a1227db2428949443f1e08f732309c242a4a30801065482cf411220c9125c88222c12761fd3040989c64585217bd15c48ac6290a30a650bf187f4c12760d3b059d8222c15161e8b0b15825ac11d60beb32b087e5cfb221f8ea5c8c29ac117616b306d185f9415f17d9186548d8242caa1ee505f295646160a0c690ef883612f3230ca9059e824ec1a760b3b044582a2c3d16162b05358596c117609bb056d82fac2fb617bd0b598238c2fca09930fa6827cc3e46178d0b6e82194663216f90634859541b720a390fb48e402d123173905c9827cae1230b3d1cc2934443e7a081338b0892243fa60ba31b04824ec1676088b0f45822ec17d616b30bf28ca642caa29890632828c459314d118fff89c649fc21fd30be9963841826088b0f2582cac3bd60c9b0fcd8336c1bb608e32b088c564cbc15611840082cf43ffe1f4d0f918297410ca40110b59832ec15761ebb054587a2c2f16089b04ad834ac2f7a3609054188f6451de257f0ef885c842f9140118bf28264c2caa24891b0453f8612760d3b059d9238411160a8b0f45858ac11760adb05f585f6c6c1216b3047185f943e9a1655043287c8acbc30801059e8e614d5c216b3065d82aec2d760a8b0f458362c3e96166b04ad821ac2f7a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x172504468274c3f1e168d0b96835b43d120b3704169c6e496a233e4b642c7ecc14e60dacba42d15443e4627190b4a85ae410f15885840087fd4168209350f4087c341a420b210b9087c84bdf20d330bd987ecc16463ef704e982ae45dce1f150b9287a4c3ef217a30fc682374166e162d04b787b3c790a41052c82c227c12be081f05cf8305416ca6670a082c24cc17667605048a858542c3d76058600884bc3fe6087b054b857ec14f60b71063d8fc12a40b52f934029bfe410dd7c05859e8220c3e060aa30b0685acc12361fb306c585cec13a56805845d82aece00b088b0f458286c1bb6095b2ffcdd2e411c56ff9859e94fe42c1a0a1b048d913e411160d8b0b2d85cecd3f217bca9fcc2004167a55f904ba8220c89f266f91eba87832abf30b3d0bde8596c11160a1b15465a7e615461f030b5982f8c13a561f9865485ba411d20dacaf7cc5acc2de608f30bb65dbe6105a5a61069e59be63e164cf90b455ebe61a4609350ffa986e489f172f98b298357aa5f30b3d0b1187bf42dfa1e0d275c913e299f3088b0f458376c157650f8a27cc286c3c36088b0f45822ec2fb650f991aa8238ac1f30b23207cc58b4bf517f79840082cf42c1679790f9e915e49af208830f8185f4c1a76173b05458362c1036091b0ffa8348c16820cb4a6bcc238c2fb61e8b059d894228af32ac932b85e5e6167a59b93adc834cc711e3a8f373c905e62f7a455112878596adcf30801059e8bfa42dfa092304fe87f4c12760d3b059d85cec11160a8b0f458362c3e160bcb06d5825ac2d360d9b0475827ac17d617db048d88fc4125a08e3161087fd42de608f3045087a041672094106b692ee4c6421785162d52ee6195243b9162d83124631d43b9865482c142c920b85055483592eb730b3d0b598fbdc1116165b2dcc566e6167a08bb184482aeae3733681162887ca2c3730b3d044182a8c3fea38b50b5953ae61436091b04458362c1176173b0b59823cc13a54ab998048274ae5730b3d0b1185bf42d660d9304e9572e62f260982b65cc7e3c3e4a176eba5cc2cf43c1a3bf50b06512e610021e0d339c823046c6a165ab85cc5ef4154616b2b05cc5e443f6208cb05658222c3d16165b0f0d99ce610020b3d0f0685834698208c10bde87ec411061ecb134c8238aba7365590f70914e41116162b1122924e28a730a1b06ed8fbdc69826570a49cc2cf42cb66a390f068786c12361e8b06c585f6c2e7608e30be987f4c11e61f0337a05a8e610020b3d17f4823042f7a1fb1056587b2c3d16178b0f0d820ec2c1a088304715e0e610020ca9059e829641bc263591e6b8238c9db265d9044587c2c2bd6165b045d8d8343d020aa926ec87bf454d217bd0b0682a8c3c3616b3040a8aeda9bb3080112988328442e165d98400832a4119617cb050d963642f621fb10614858341a3216a10474895829db30b3d316c878342c1a1efd04418a9a4ceb22e23044587fac196962d9850d8786c1236088b0f458362c3e16360d0565830ac57961fb0ac6cc32a41a9608cb0be5877ac14361fb10614859543c1a1fb9047482a341aa16759840082cf43e16165b0f4085ef42f121efd10b858d6670321e0d050d8786c11161e8b1b0682b2c7c416559859e8bb5c79ae1fd3047187ecc2dfa4550a8acc24ec1676088b0f458596c117617db3b2cd9e6411c556598b9e824cc3f860c230afc569661802175517ed8d8041a2e0b170b8b821ec14f61e7b0f038281c118e167b0520921642e3a0b0904545216612fe1e3d0f948a6042e924c18bfccdde64bf33170b0bb75be662f7a0aa304715de66d7325799864e85dbacf330b3d04d185a8c62555b998b1185ef2d733173d04999c464103e17370f778373c139e0c1f05f785bbc3bde1fef057b8315c15de0a0504d2987a446221e7b0b3d8341c102e1f290454912641a7a1e6704b3821ec14f61f070f1382da4594e094906a48c4dc15ca1eb306b9828cc3c660b830b695126612660a9905b487c1c2d0e087b0bbd8589c1a4e0897120a8790c7c621f6f398c85fcc182a0bb304b9828cc19da5ce8b98cc24cc2faa177305728b854108a3d952e7453466ded20b690f8385a1c10f6177b0f338225cf8320d3cb88cc30042e7a5c190b1a878d4117e087d0b3e82afc134a23110f3d8341c3e52371505b482a6411320d3d1eaa8799af8336c29049957066b0326c1984d285dba98330ac91cab8d95c6f6e235506518238ab03361e90f6785dbc180271e91188879ec2cf6080706838205c3e5208a936f49bda43e120b6905208a6043e0e1749043d8799c1a7a17ad2e745b7a6180259e905b48c4dc594e16890fe09fba2b3d3259105b2941a4fdd171e98b9e9cda4126561e9860b98da449217ee98b9e824cc3caa0ce505b29e3a416d21f070b43821ec2ef61e67060b8225cf9d2736910fb5f3a62ffe21f6ae74c5cf412661e33051982e0c3dc61df30b695e3a62e7a093331b49eda4ded21e7b118885b8c3dc60a330bff5bda61802167b068387ca411521e4916605eda62ede173d0499995a4e6d316e30f71828cac6d31617048b879ec2ef60d670b83834f415321f28b2b4c30042e7a09331188879ec100e0d07052385f9c2c2e23a70f94822a43c920a9904a4822642d120d3d05108799c12ce087b053d8591c3e8e0d1705a382ecc2cf209b92c34828cc2c6678698bfe85a4ab0d3093304a9857cc19720bf8a834c30043f821e5d0b445fea63bd208a8afd4d92a43daa095523d4877fc134a08cea3d4deaa4115e0acf060f82afc2ffe16a53754976a4fb530a691254576a6cb52092912229e6246d523e28b2d4cda043cf6167b04038341cf9520c0106b88bb6c14821689053082ca2dd53171d1b40879ec2cf60d5d16e79e622f55309a50fc756aa62e7a093305d985f74425e1fa306318cb82f95315fb0bfd821ec1af61f0705b38fc3ac953173d049993ca4b25216e30f718333c2ffe170b064e8da04be530a330f3d8585a9e53173d04be835f43bfe08cf0b85832746d021e7b0b3d8341c3e5208a914db877a42bf6) (ReplayFast.packedGroup 6 0x17bd0b2d8256c5182088b0f45829fc18d60a1b0b8d8336c3f56666512108367cc5ca16b9055c8b1041b7227c10bdb511d6b0aa52d504a28294c2d6617b325da97ed4d76940758f3d859ec536d5fb58591903e4166d4fb5840082cf43e060a83227c87fd41682160cb5dac7ffc2cdd4bb5840083004167a42b50f838221c190e1687043d829ec3cf6177b0f0382a5c2cf65965044b822a4120617bd0b2d8256c11161e8b050d824ac3f2e2245315a87a041a4268150520878942e1216aeb15ad17543f5d42b58fcb82cf43ffe573506df8f8c4b16a1f030541913e4b6a958b5859e85ef42cb61e5b044582a2c14360ddb04ed96d5411c608750bd155cd610020b3d27ea934d411525e552dea8240c3d0217bd0b2d8222c3f5e0a1b11cb534d61802173d331a87ca43c0e09070b839795410f60a7b0bbd87ef43f760be7048b82904146676358f8485c242d2566358b2982cf42e7a17bd0b2d87eb411160ddb04718328ca06a0c99054c884bc10f60d2706f38305c2faa16330519821142f5a7868a81ac300416d20ac904848281cc8e20a40a7eac20041a421e812dea822a4f3aa1f28adeac2cf43c0e5e55043d8240c1a2e0c970bde934542cb61795044587ebc143645d598b0912e2f3ab0ca9059e8792416d21769068482c242ca617bd0b2d8256c11161e8b0ef5824ac448a0c6904f28e204133e3f970f4f54b5618020b3d212a8240c3e060a832cb28238c89f21e7b05fd8321cf4aa5e55045487ca4a6aa4f55052082d2418be095739aa53d562c82090905b48252418be09571e6b56d563ffe16d706df9cd5662c2160ca9aac30043ffe5555052082424e2aa0b6904a48797aaaab0c0105308792416920b69065b827a42ce17155848482da4462209490b16832dabcab173d0f0385c1c10f6177b0fb38245ce2c97a558b9e87eec16f6087b0bbd8305c19ce7164a12ac2cf42f7a165b0f2d8222c15160ddb0f1d8238c11e61e52ac2ac2cf4171666f90bc587c0c4d9960558fff9fb94ac2a1e7b064385c5c2d2e5715045487ca4952a16d739ca5ae5612924ee4a5cad3b9414817395840083004e52a5a9528ca9a65414821641048487a0416d266f9064c82a64fe2969958fff82d24952a1e5ea8cac2cf4fd2a16530bde5fa5610020c0105ad85e2c17161e810b20829043c922d80ad4ac7ffc1afe4a958fe69d852e52b0c010fff834841482090905b48252419320a993c4a835fc185a7614bc4ac2cf4fe2a08e306ed8222c2cb617bd0b2987abafe2b09330651823cc3fe63f610b5955c562e0e6b150bbd8330c122e1632b58ac5cf43c0e1707043d85dec3ece09170bbe82b0c2c654d158b2d8256c11161e8b0ef58376c125608e3065194852e22b0b3d045d82aec11161e8b06ed8256c5bae08e2bb0aca66c8ac956158b9e87eec16f6087b0bbd8305c19ce37ad0b1954856195209330b59889142f66167305d9859542dca09e50ff9831a4107a2f22b40ac2004167a09330bde8596c3cb6095b044582a2c3d1608cb0ef58376c113609db049582c6c157608e3112285acc2ce60d2306519cb942caa17b30f8685ec42dca1ee505d9822843fe617a3046e87e32c3cb1e2d12c050796145a22b6bf72c585cb2ca0cc30b1953b9612120b68bb72c32a414ca38810b098351413ca0d850604831a2e5cb0bd106e885e8ac5cb08013a72878343c820d410b469e392e9cb0801046085b041a6a78e58f918219410f168e58b1282694194a16a537b285dbcb0ca08530b2f5bd96167a1f0304718376c2fb6088b0f45822ec167672f90fc98264c3fa6165f175482a7abacb0d250b92877dc610215f6aab2c5e4c1b2675a4a2b2c22a43bd22310acb2c5cf411ce161738b2c5df42c6617fd0519505962eea0a40bf32c2774c4c95e65860082ad43e120d0d06b082902cccb0a930444828cc115209170bbd85c1ae4cb0bc50f8a82712c4cb289f04ee8fe142e920d4919bb82da2e8cb0de1052c82f22c8cb68712d30887daf0cb167505b656196eb4a0d333832521961b5e5064b832d05e4167950658fcb85ebccb494065859e87c2c2d160b8b044587a2c2f16093b055d82d6ce57217bcb5d2c2cf43e16168b337c8222c3d161f030551824ec15764ab8bad2d66e4eb7155a5855d85acacb4b3585040082cf43cba176f0b0594814e14a08bb065d82aec11160a8b0f458286c3d360ddb061d824ec1736168b04ad8238c928a0801059e87cf4c64a08830f8187fd413a60b410fd98344c3e5a1e810b9082db2e14b0b3d39a287cf4e64a0b3d359287c0c154616b30fd98274c1276088b0f8592c92d64b66f92592cc584166d7325b19287b3cc84963258400832a4167a172522bc8fbdc6f927f790b39834cc3f660b2304458ad5c3fa6162b04b5833ac11c60d3b0b9d8220c19061f0305458362c135608eb048d87fd416821e8106ec85c846d6e43210582830241b8a09e506345909610020b3d2ee2913143f260d2522bc8fbdc6f9217d33fbc834cc1116173b15ab825ac19d60d8b047183414123608830641827143fea172105a087a02bb8b080117b087a8c89f208e306ed82f6c2fb6088b054587a2c2f560a6b0bad82b6c14760b3b356282c8c2d6609930b3a87fd413060b4134105ab16167a0ab9366287ecc1a261f23198787a0cf5f16cc5859e8274c3fa616830f8a823e2898b7f45055185acc2f660b2304169641412de6d3105575fd1689f266f904718376c1116175b0b3a820043fea0b410f4087c84b9717345840082cf4ac8a44f9337c8238c1bb60bdb0bed8222c15161e8b0b2d8266c167649458bde87bf42dfa1ff504e98228418da1e8104a0826b410dd5645840082cf41946086f382282cd42c4616fd0b5993ae411e61ff504e98228412760d3b044582a2c3e16099b0f40825043f3a0dacb822c2004167a17bd0b2d8796c12b60b5b044582a2c3d16178b06358286c2e361e9b066d824ec2cd6089b05cd8276c3f560b1b05c588fc462c258850f7a822843d021e4104a083504d90a16b322a889c64e90a09a3047985bcc1a4a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b5d244e859dad6bb0a053e968bb5ae6bb651d0b6798e74100a0c05050287a54175e1faf2b769b974176e15ef068f820b4488a44713698545763fa617d339d885f8cbcbb0d93158c5b976b2da565ca72ec5c843e420dc4ab2ec8c443cf6167b04038341c11521f2904f89b174e8ba0997062b94e7414ad6c5db2969da24166d745d840082cf42d12164135ce8304c3fa6093b069d85cec11160a8b06c587c2c135608eb048d87a042f0a0dd90efe879d43fe96b9d847782cdc143e539da2389a422c73b0801059e93c74adda5e9d041a830d43c7e0b3f061f87fd41436091b04458362c1176173b0fe9898142fa55e9da44e8d614fb5a48650b5f85d5c6c6e091f05e68b7dc46222f0f05b4879ec3caa1fe91a288201c1a0e1ec70513980b41152789d989b87c14f55a1688a44ec58b4462271b913f28cb4480e97f1d8bde859d463096f1d869196ab29e3b0d5705af8377c11be50ed056f8b15c156e082d11889c6e44fca1e7b04f8859ec1a0e5fad14db8daa4ca59651d85ca85c941a4a16cf288e85a7cfc3a1f9ea88ed78741b3e165f3f0ed387461015e1d85d7958749c3b1e7b05e688c42ac3b56ed28329dab28c3b1e2d30f289f94e3721e7b0b3d8341c536e6bf10afd8b29c49216c1dad7693076aaca17d2ba0ec22a4bfda1f28b20ec7f3446221e7b0b3d8341c3d4e08e7040b822a4cfda1f28bff6c57b4606d5fed860087c2414820d6105d683432cfdb0c013f328b7dc16d2602d054c832643c920d3d05208799c12ce1fc10b108eb4410f60a7b107d8343415a60da706c682d74189a212eb0f6c5acc17260dd2bf76c34943d5d5eed8b0585dbadddb3161145a53bb63e260bb2bb76c28b416e156edbd76831fc13da097ebd76c2fb47fb55aed86c7857b42c1d4aed8f0387ca2e5db09b50bbe54bb6f1da0dd3049d82cec11161e8b045d9fdb42fb616b30b798238af1db0b93388a85acad1db0bff0f3f820743f7d50ed8fef82b7c103a08debfb6c2cf42cb608bb04dd85ef42d660aa304f99b1b414a60d5eb5b6c2cf419d608bb04dd837142d660c8304f9575b644460b3cb6b6c27943d894d6d8f159d5b615161f4aaab6c27b4176d656d8607827b42c1d796dbf56965b6105a0b36b4b6c7c4c3c89496d847b82abc175e09af10ed505b643c2173cbf36c32a42c560c1b06cd822ec13760c690b598279415ba09f30bb68268c1ae9526d8b4599be43d1609a32ad2571b62eba6bb4b636c2cf42cb608bb04dd8e7242f79446d8fe985f4c1026592cb436c24ec1676088b0f45858ac17d622450b2a57eb619520da50bd282b7c2d3e0c1334b051eb619521e9d06ce829fc1b3e0c130fe9887443d5943ad859a895a2fb5b0cd70487829fc2f6e2c570f5f556b6710216b2b2d6c24cc3e0e1687043d85dec3cce0897069e85f745c2141ad8bf49fab6f95a17d535569fea29d5b1fcd0fd75dab61a4a172536868c2043d3d7aad8b208d65ab55b45792c325aab612661e071b10821ec2fe60d171ba25f2b62e4e1e7b06839fea2995b0c010bf488c44c3d21e7b04038341c815a08a92e96826049a321688a056c30042e7a09330b3d8341c2fce16172cb28290411520a330fde835ccec69732d8471913e4cdf23cd73e96cc58442995d2d84548211414660c17043d994b63f761f07189b82da2b25b1e9334729c45412de0ca9059e87ffcf71a1755066a82dbcff9a169d0f4e826741b3a0cd70b17835fc6202170b068b85c5c112e0aff043d879ec2ef608530f0385a1c2cbe602d044e85c743d7e698d053f580b61152474d0f945ff36b0aa0a6f060085cf43ffe5dcd0fac83364125e170b1b00822bc162e0853053d85f3c184e0824aee6c2cf4f69a6bb50b858d8041a2e1717044b821ec3cf6177b0f038351c2cf61687045487ca413e2474d3ba68357c106e0a530b2985acc2f7a165b04ad8222c3d161f6b0ef5824ac14461fb30b3982c8c183e48cd0bcf96336626e0d0905b4523363c4a178506c282b641a8a09790b2a82b44448a0976bba6c214c2f2663f52c3251d36d72a2980bda6c7ffcec9a166f059e85c2c6c02089d0b8e824f4106e0c7f04bf925342f7a42551fcb8294c12ee60f90b595253610020b3d0f8193ed411c61e811e6b83484790a0976bb26c7b4c10a617930fff961942cde3601044e824f41a2e0b170b8b821ec14f61e7b0afd8309c2cf61eaf1e0387e5c809a0a25153b93e343e72205b05575013618020b4904a48ef6c14814f8d86008289454ee166106b882cdaf71b0b6f3f46829bc931a0ca9059e87ffc3d3a099d06ce8335c1afe089d0b8e832743d7e0a7f3e869a63651822030a4c6c7ffc2cde089d064e921943f5d7e8d853787b3cf6ea6bb5065482cf4c1ea17bd0b2d8796c16b6088b054585e2c14361e9b06ed82e6c171608e30651823ccea1a7d0d04299b434de1a1e9d04ce8367419ae1ebf1ea08797414fd6f0d8499921942d6658650bd982c8c2e4a09ef0f4f82d9461021e7b0b9385c5c75497d0d857f9219418fd6d0d862f8597c90c9750d8499950343e521e070683821ec3cf61f070b638209c1a2e0c970b93943d4941a16b30bd982ecc3d5e620d0b0a82da4107a7f14a506c597cc41a0c2d11885883612661f5d05d985854184a17d50bb285c12a81b6ef527fa8214c15fe16b30bd9830b45bee1de905b4832641532212f1470834f29feb4255063785accb0ca17b3059185c94d3ea7df50643879ecc7eb1eaf18408f01afbeb0c013afa8252416924b94bafac2a7c19de0d09061682d94594e0b68b4fac59ec3cf60c87207a82a7c1a120c2d1a2882da2ddeb08a90f038341c10f61e7b0fdd87c1c1a2e1727287a90954d1ea0c010b599619416461eaf1e03832bc12920b4905b282da441b60a40b47ac597c129236a505b4543d610a6176eb07ac5e4c2edd40f584998321c2e4e171705d9825242c2a0b690af485f52f6eb0ca9059e87ffc3da66055223a87a74133a0d9d05ce8335c1afe17330f5f979d412061f0305419795411c61f2906ed87a2411160d9b04b6579d6167a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5282acd1d300c462169a384058582c1b2a1f95062a8295446aa08bb055d87aec11161e8b0bc58232c2f960b2b0b45834ac3f5e0baf365158a8e1ab242a39ee19d5f2f947083105d182132d9470daf05b7825bc2f5e176f047b833dc10ae0a6f0f6787c748c467123250182cdc16b265830f5282a94134a16af0f5787e3cd1860801065487d846d021e7b0b3d87a9c11ce40fd0437820242f92172106c487a0418d21e41042e87ba2e2475e231cb887e3c1ab209a525115788e10020ca90bd887ec43f220c51184d5188e13aa0ad532119888c7cd94a238fb08e5c4c5fa1f8eb111c32a43f9a3dc33abe87e3c72e231211bf4830a2c8474a03059b9e08e56364fbd2e3e879ece0470c872a615408e3c5a6582b011c7eec2cf60b7b043d879ec2ef61e67060b85c5c19ce1fcd183656f0e2c321e30b5e1cdb442f954bc38654834ec6a320a8b0674827ac1ac95dc3b7419b70e3f76167b043d879ec3cce0c872d415e70e3c0e168726615a70e167a171d053f8a304fe3961c384149bd0c18517ec3859e8286c3c36091b044587a2c1b16165b0bed85cec2f7a2ec904715cb0e15561deb2f9058b0e140a0de1217e5f30ef1c276f8ae61cea643c996cc38f119bc729987171d2ec15d30e500a15faaa61c359cb50564c38ba39e00c11ca08d10f3c5a30e10520c293861c200419521df10bf888722fe875743041457d0e2ef61686b7a1c200419521f89186455d0e10020ca9061482fc47c9a21c8b5a1c5a843d014b43bca1889142c567005049550d0e14aa2355045d82aec11161e8b046585a2c62c217b0bca1d310c2f615943a4a19a50e2c46526ca4a1c8fc4bc857143850d913e4111641438b2d822eccf315e438400878342c1a1f351f2a5590e1a46168b2eb699be43d160aa32ad25290e3c460d23385c5490eb8da753cb121c31d47481424385689810af8875c6d24ee5710e1a4675fd0b595310e11960acb0f658222c3d16178b0b2d8786c10765ff8b821c2b44a08715fb3021c22c412e14043859e9f01489f208e30b0685f6c15062fe4b3c1c2cf43e4a73830bde87c0c15467e82b9c1c2cf43e7a16fd0bd1823cc1ba55d83b6fe822a2db0709a534be5360eb8da641cbac1c79ec2cf66e82b2c1d3ef456367c7d1b405660e180217172cd8879ec2c22081113345060ec1fa0d3cbf41c5acc3f660dd2b741c30043fc20a11052055a0e11c60923123051a0e179a4c7d314156a0e105a6a83869e85f743fba5283a60182da2c50709dd069e8799c1ace087b0f3d8345c2c2e64838b19878cc2e7a093306a985d4cf37970838b9e824cc112617133f81c5df412a60bb2b781c7e24fd794f0386548596c12b6088b0f45877ac1256360912ac52c0e136e1e2d051f54c0e16b639cd2181c5e2cfa070b8b11f85740e13e675031c34826eaea0708010654827cc1b760bbb0bdd82a2c3d16178b0645878ac1ad616eb0655831a41b121f1906e283724d5fa0aa1068285fc43d014a03859b878b43f5d52039246953f410120c28be01cb06c3d6d5c03ba0187b34166d4c03937b824cae8071ea72e3e87ebac807088506825100e3bd227e4bc01c321c198e0b690f0a85cc43bf150038f11947f2c0077ffd069285dbafffb7eed06af57ff6b19a08a8b7fec7f743e623f851b108792411520c010416834f473320b670520835ec3f8217fb0f38577f6105a45a0b6fedbda416120b68bafec7b2c7786178b0551820ec11c559fda9be879ec1a0e161735be547f6167a162b04958222c3d160ddb04ad9be62edfb08010fd882ec416421e30bd7ec21941b095afd852c83722d5fb0de50f6252bf618260dd2b97ec341c3d4e5b7cb17ec7f34d2f942fd86bb933f4a9fa6cfd8fca919f299fb0bc90bca87f22a9fb17cb0415830ac11161e8b06c58596c2fb6091b2ffc583f6e0fa0932a07ec5cf4877a4f7d397685c329efb0c011c1d90ef41b6a0b0d3dbec7dd414815b7da53e9d072d6fb08a9058493462e6fb43bd0f1954df612660c8706b385c5c1a7a095d06ae981f2eafb4a7d34be555f63ffe0b6d04b6833cc3db9597d8bc99e192d2fb299b158d971f411521f290f3d8321c1ace0d3d0ef482a6416d1567d8bbe82ed41481467d852a88d54117638693cd8529f6c4fa0c00b93ec34f42eba3a04b13ec30443c220a40be3ec79ecb8fb08e70b0b91ef298fb09330fb38239c10f61e7b0f338321c2e2e0d3d383ec5d7416ba607d9af082da280fb76890f835fef6877a0b0cafdec5df4176a4164a7dec30047b8657bd840885844148147bd8b9e90ef4fdca1e33058685c34148616030bbe50ef66f5a173cbedec2cf42fa61fd30bc98e092eb7b173d049987d4c16a679bd8bbe82c4c176569bd840499702937b1f8f049287abaa37b2ed13932586f62bda1fed05a75faf63fe21e80af5ec296472e20828a75ec78b460a976bd8bb7879bc11ee0c6f0fcb85b3c135e086f0fc798ec4143a1f25052c82d6c71da178b05c58e5c2a97b61e91188879ec2cf6080706838205c11521f29268c9c8f4180209332656934f41a92313704a482a642d120d3d0fe08259c14f61e27369e87acc1ae6416d0b695b4f6cad20ae4a69ed96b416d1753db20e937742e9a23110f3d859ec100e0d070f638289c11521f293eee8582ca7ba6a3d37b482da43e0e087b0693996b42fa96a3da3ee988f4e47b17d5165389a3ac47b6bf12b76920f4105e0bbf061f87efc181e175732d682da4c05a1fe93c4e520f63d9a0c770b3b87adc132e0a37049b996b416d2602d189b87c14622d47dd850294f7497ba6bf1059b52f762faa3055059b54f763caa0c9912c882da2fbbb0c7f0f669227412ed4ddda4ee85dbaebbb0ca906ed82f6c11160a8b0b1585cac7fc949dd8b0590b74e9b951dd85f687efac3bb0d9b06b65077610020b3d041a830d416be1e3f059f830fc3fea44f9050d8246c11160d8b045d85cec79ed42dd85e68b7dc46220b690f3d9bda2e9bb0b3d047b9cd741b7a0bbd067182b8c19660ab305eb87efc3cfe68ed04e9824ec2e76088b06c587c2c1236) (ReplayFast.packedGroup 6 0x618b85d7825bc1ade1f97047b879bc14de50e33c299214c98fa1e7b21de8341c3d4e1e5d33858c79c2ede160b2a459322e780e1f2539855522e8916410b04375122e91165fd305db9a22e2bda6e0aa445c24148116084f2a8582d3a81170c010f9488b443ea20a4106b0826341a19670b8bb78582c469a790b31858f01ce6177eed184087e3ac6175a73268588914ba1761733685d802c3f1d4d0b85db9d42e57ba550b8af682c8c12465aacbc85c7c94b4e63609059b9c42efc16086ea885c35c43cc20a40a085c2874dc157e0b850e9582cdc171fd32705c2f8c3fc65aacab05c24ec1676680b044587a2c3fe20bf10f8582b2c693639710bd85f02eaaca17d3049d87cecd016088b0bc587c2c14566f432f5e5a02e127635193805c222c3e163970b005d5bcc16de0a6f04b79e14c3cf60d070f94832942d4a1eaf0b579238c19520c13375993acc2bda2ee7049d834ec16765159044582a2c3d16174b05a58206c1336085b056582facfce61fb10554827941aa238811dc655bce16de0aaf0537825bca1c6785337b9879ec15aa1ed504aa832942d4a0a29067d87a9c11ce5c130f5785abc91c60c0106099bacc11c64eb30651832bc6f6e4b62b7b9dcdcc2c0a0caf04b79e14c3cf60d070f5396df4d566086eb9b9c25bc90a64d833c298d8043cf60d070f538239c11525e6504379ffb4a56608e306578328c8c65517386d7985ce3f1e417385b7921cafce70ca9059e831a4edfa0b9130fc87bf411694673869e82a6476795a73859e858ac3c56092b06958222c15161e8b0bc58336c1bb6093b04ed8256c3d7608e32b0999e64a36548739122825bca0e70b8d059e82abc14de785324299438c3cf60cfb0b7d8341c3d4e08e70f2e821bcd5660caf24598232c19960acb0f658222c15161e8b0bc58596c3db60adb059d820ec11c651b3b9c187c8c2f7a1fb30f818374add67436327b153ace11c60b23049194bb4f1da1ef31b6492bf2d56752b31b008b7dcf96552b3844b85dec2d0e7cb38af69ad8cb6c630370b5787abc11c60b23049188cfcbca216b2a459c5814fe66463306519ffb411c57f338400830042e7a1ed504aa87d54b8262df72a9982ec43da20b2132898590414821775068685ad45f62177d04318dedaaa6708010600836443c8265130690829043d6a2e7b3819824841a8e175d0514821ec16d21e870fee8b65a8c670c0126c187ca42eaa0cd51b008345c162e087b053d8351c118e37b7052087ad42da27032a219dfb8c90264fe304458376cac2570338b9e8e0ec41f6177d0401825e2bfa70d793bc9879bc2ede160b3cc99d64c448a76d30fb087f3410ae5dd2a9e9c79ecc7a70d670b8b9f74e6c0221f6aee9c5cf412667ed322e982df4136672d2a2e9c30042e7a41d3051a858d43ebe0d3f0b9f91e4a83a7096f39695fb4e18020c410547830b4e5a576d3865485ec462420dd1063494f8c7c4263b1142c5cb4e3ec20cf705b7829bc3d9e080106009614c67420daf28719214cf0a61e7b04038341c3d4e16e7065787e3ce2a60ad50f6a87d54194a16a529a982ec43c821e81069082904734e20baa9a9c200418020ca90be88374418d21e810f2e8b7dc2ed216410b4482da414821e4905945c54e180216630f94822a4bcca086f31298290453020d613f76834342bda16b5181b85b0c584209033ad25894e121217090b578f01c88a62df705b4857b43fd22246a229c37544e4d78538b8b94e4ab0a71e4306d79214e95c650e31b008345c2e2e087b0f3d85a9c11ce7162bbc9d424c3cde6392b3c9c35648f270d0d0b5387a9c10f61e7b068b94e4e6c024062b1c9c5dbcf32622450b059e64cd326759384658a8c41116165b31d85e64e1256609313b05a64e10020ca9394982ec42fa20dd106349944c2cca09413d498f534ad061f9d3aee5ea4ec762165b044582cace12572938400832a43d62179104289944c18d21f2105f29224cc7621e5b0545859ac3cc616f8a449c5ee46ded70938fce87ba2a127358520495824e65e263b0a049d3c4c6d9627b52b718a8c29e270c5911228f9d412561e8b04ad95b8ab6270b3d046582b2c5462088b0f458346c3e3608db0f869f28c1606092304615944e10021e811c0185f82b2271fbb0b3d821ec3cf61e6706438b48282270ba70bd3821ec14f61e67058b887daac27781316bc5984e403608caa309c5cf411ce16173f7290ef43ea63bad0f195884e1ab21f8ea109c5d74c3d17c13b011929f2b8271f470463821ec14f61e67044382c5c83057813859e8238c15463cc0a409c2aec3d761e8b0bc585a2c1a565be2aff1c7ec4b7c617b0a7f1c256c16b61e8b0bc5824ac17165be38400832a410a21791184d54f8e10020ca904ad82d6c3d16178b049582e2cabc70c691f1087a028bc7165b04ad82d6c11161e8b0bc585f2c12560b8b34615fb8e3f6217b1042885e44693576e39fda87ebaadc70baf237159b8e6a120bd2a371d8ec42edd7ae386438359ce4f96ae38f53971f295c70c2d263e9018ca1c61e7b0f539c58ab9c7093306858782c176574e38400830a4105270c306508b83c2c5568e384328595291c71e5d04375c38e66720dc8a871c59ec73321e7b064385c5cc1f96f63843082fe29ec70ddb0bed8222c3d1608bb059d987b2b6c70ca530165ad8e2d4a5ffca5b1c29043d6a2e7b0b688248286c70ddb05ed85f6c3fb6088b054587a2c1b16162b047582cec2fd676e506e95c58e1802173d0b8682c342d6a1eb53dbe85df29cc7167b1ccc879ecccc71fdd0643935448b455a63a53e859ec73321e7b0bee87f74f34542638b649f18e18021f1104c085c4298c7162b1d478222c7ded64638f928587477d17863a53e830b42cf61e7b20315c18e195216e9047485ab280c70c8706b385c5c83056fa39c709d6f29f471e2d3c115de8e197e1f433dd159e8e3c5a4403230e5ee8e9b067c42add1c7c943e8641dca5d1d5ef4180173a38654858ac3c56088b05458232c2f961f4b0bd896f0c105165a3844587d6a8b4727d504995e68e190e))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7e7b859e85cf43fe21735061485f2c1856088b06c5822c42cb6091b04b8828342bf61fb5043d87c1c174e1f67068b859d42f7a1f7d0bbe8218cd0f760fd05a6521ee10020c013bdd981ee79da17cb044587c2c3d020d211b425deee18020bc11e7682004167a173d0be5830ac11160d8b0f858596c12361e810458825c42bf61dfb043d829ec3e0e0ca705d387d9c1a2e0c9705a3879d4141a0b350bde8240c2efa08a304bc85d74c1fa1e551a588f8a29577175d05ae82da417661e1513b88a2c47c516cbb85fd879ec2cce64650fd682a7289770d172cd8821ec986168bb8466829d42c1970bb8f40942ee3e16168b044587a2c2f96092b2b7553cee16e20d7105989b682ce771e1d1e9051cee10020ca9052a88d5411760abb0f5d8222c3d16178b0be585a2c1a560c2933ed820a2ca771e81229dc79d4aafa08ad05065a4ee2eb21f59046c82f3c1b9e0ad1371d9a76c3e0d6e3ba121857ec3bf6087b053d87d1c168e0c790f2a8239474ee09f8a91dc20041952603b0fe9824ec3e763519044585e2c3fe20bf10f85858ac14561e8106348d8247069603b8400832a43fc627491be48b06454122dc933edc7fc48fb70bf110e45ef6e119a4bdb37055af6ede860828a5edc2334a2b173dbb2ed824ec3e763519044585e2c3e16162b05159bd0c4b9165db8fe985f4c2f26358913a45a76e10f65042a4eddab6c8bc61fd31bc785f8c2d6658e1376dc2aec3d76088b0f4585e2c2f96168b06959a30ad5b7093b0f9d8e43c1116178b0bcc87c2c14567a30b66dc21bc3f5e0d1d29be5536e97461faeb26ddf30c126544db86ae8ec82f1b70ca9059e82ae43e464b9119878be143e7a2389058c9a242deb73a450fc753d6e1002360904049b484f46217c906a088e0ad6b70af532cd9457412760d3b059d8222c15161e8b04b5833ac18360d9b045d85cac135608eb05f582a6c3ffe0c8d3c299438c11ee1e7b068387a9cd8b60b3704e69a96c15aa7f1ab52ddeeac97167521065782abc17460b2304919e642d8b70801065483334448a571b2db187abc10a64d9b23cd85acc1bca686d0632831a418920add0bb683714d6da0da106ba51e6e10020ca905328e20413ca0c690604831743dd243210fa08588c1bb14d9b84329a1b4ab370de516bc5966ef0a650e30b57879ecd5360d0706ea9d12aa3376e9b12c085abc3cf6167b354d5ba6e1baa16af264d8781c1a0e087b0f3d87c1ca9856a9b8b529360c6c020d17044b821ec2ef61e070b439ad8a993716a5045487ca41a12652d043d857ec2d4e1e672f8d879ec2cf629b73f8dc375481155f1b864385c5cd6c63601233955c6e2d0e2df70bbd8225c6c015b1b8fcb9c46c2bda731b8fff9b82c1276173b04458362c3e16091b328d82f342e1d651b85e687ffc1b9a17cd06df9ad7410ed711b8fff859bc10020ca9059e979ac3ec24d6b2c0d823c415e20b012d769b0741276173b28ac9ffb4aaca088b06c58238c18360d9b0b2d8246c16da364d0441835d2b0375ceb0af69b82c98c6093b059d85cec3e7631e730158222c3d160d8b0bc58596c2fb6091b05158238ce97266eb2cf582444141e1f57051f830bc19be09bf0bdf821fca1c66e82acf5d47acadd6179705bb987aaa3d756eb06a7587ae129e178f0b278233c199e1f4f3b75d438c974556eb9b048f3b2cdd708570b1b879dc136e0d370b5b87edc14ee0db72871929f482d55ceb8af6832a4dc164e0b2631824ec1a760b3b0b9d9456463ce602b11228222c15161e8b06c587c2c2e96081b04cd8216c15960beb048d85ec43f626b5d3f3982aa41a32349b2eb5c59542ce63b8ca6b5c2e6416b20d5930de9b82c3e7631e7301585e2c145679b13f35905aef2161e36bf35d582c3f1d5e6b86008215c8f5617710b7887bc42cd21e6905478263caa1615ed0b7b9b82c98c631e704fb85814f0d60b5906ac858dcf8160b76bc35d8f4c3cf60d07059482ddcf81616370458835c42bf617fb043d835ec1a2e0b673ee951eaedf1653aabdd5c7b546c0227e50f949da241a2d53ab860085cf4b5560a350b1a878d4101e1f5f069f85cfc117e1e1f2a85857b43dde4c630b0295aac136e0b590568822c451521fdd2e6155aae58ae7c0b051f99e4c129d5aab8f67978ac13aa08f7215585ac4ea1542aba69582bd42bda0ca937059382c98c6093b069d82ceca2b2602b044582a2c3d16174b0b2d822ec1036099b042d82b2c2fb6561315ee88914fce67e0b0554945cc2f621fb11a4d83464771a16733436534aeadda75cb37058581412760b3b044587a2c2cb608bb0bed9584c57ba2c5704f7578aef8560b9905ac83564c37a6e0b0f9d980ac2f160a2b3cd8908aae4570933064385e747241422bbc8587e3af8570daf05b79cd2ca0560d0f0fdb857b458ae4c633661826fc448a7c0b2e85540aebe9647cab015c2cf412760b3b044587a2c2cb608bb0bed9290c11c547cb86469e14ca1c61e7b068387a9c11ce45cb2b769b82c11ee0b371c0b87ebaeb97091f0f7b8b15c3e6d45cb857a9a92c90a617550f6a8d804162e0a7b0463857b4dc165159055782cf42e7a15ed3ff695594dc1608e3049d82cec1946088b0f459892c1b360c5b05f585df43efa08f72d5696194bca2790b0b398220cb642176d0f4487ca43f1d5f4b8647829dc2bda4c63162b88914f81617bf04679b30c82e66d0ab9a5c30042e7a093323259e92c2f861fc304118308c3e3e550b0bf79930c3cf6167b04588e83c2bf6087b0fa382e9cacb21df904a68795416c238e705205192e2f3a0932bd25d77f46c026464b525c323411ee478b2a255492e15aa618ab125c30042e7a1f831d6882fe419620a40ba25cb7dcd6c5544b8537826bcd0961e5d3fc5821bad0970b372fe9969cc448a517306d79b42aff1716b127c59be2e63ce688aa7c5cb5741b5e50e33a9082aba8f170a6f06d787974c716086ea5c5c2b44120a518b3b7658e2e143a558b04d782cdc82164c631b049582aab1716b104d79042c63ce0aaf16ae96984b30621f6a8c5df6a465a1) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1deb0fa582eac2cd60aeb06dd824ac3f560abb0bb582d6c119a360911aa9ad5c18d2163105f89155ad6af0b3d05c482f942f92165532019055c12460ac5051c85ef2eaaf0daf067b85ebcd4ad4557a4ab85c542fca22a90b595255e2caa166504b282ae453b54157865482cf412c616731b8482be42d6632b7058c827cc2d061738b52bc29bc3f5e23f10f8585a2c11161e8b0be5824ac6c126457374b821bac8af1ecf0b9e824cc8f2e1fc30411829f49e7615fb043d8329c174e57970598828f41a995797867a828f42c994797aefe93cec2bf61dfb0bfd821ec14f60d7b0fdd8301c3e0e08470b2387d1c104e0ca705d387d9c192e08fb05a38789c3e4e7e9705b797a5afd2f6697043757a5ebece0c00b74bc7a94154a16af34de87abacd2f4a97354b9919cb52f175d18b45aa5e142a2520a54bc32a43d5e08490be482fc418d21fe912905b25e12660daf0bce85cf41266721704be835f43f860823061182a3c14fa17bf0b3f942ecd3ce55e721f391cec48ea0acd358b9ba9ca82d6b17840082cf4a22e0d21050087e243cea0a0d059a85ef4b22e1ed1045882e842c721f1eac8bdf85c8c2e1f1f3ff38d842a22f08010f4085904aa4d7e178600834848c2e1f5106688290462527802a30bd885c12e20cf50afd821ec194d7217a2339505c982d621784b8857ec10f60ba7051e87932982f0b6f0bd798f9aa82f086f239d82004a1761e810fc48b5747ab61faf0b919579cffcf77e70445858ac6c125946bbf3c352c2f960a1b267e820a4add60bf104ca824ac2ca27ee6b1f3c33dcbdcd43e7850d8246c11160d8b0b15830acadd555e7927694c0acbcf08cd38a19a2eaf3cf0bb30b218c382d3cf0c4b05258222c151617cb0f1595baafdcf1e8b155657b9e3d9e4ee6b773cda1418014ee7864687ebc1802086f239d9951c9e765dfd0afd877ec2ff6087b053d835ec3f760c0704238591c3e8e0827065382e9c3ece0c97047d82d1c3c4e1f27393392d9cbecf0a4136d09ad9c116247670f0a8a2a28ecf6467046487f7455616b6784dc94d9a96cf080106909c2eaa6cf0c010b9e824cc13021f5123339999c2faa64670bae823243e621fdd05ae82ecc16a627710bbe85ed476622331049082b943f0a08b904125999e142a28a8a333c3324c8ce1e550bae82d7487117267840082554154a50bb0f4083484db420cc91f14829a4515164678bae8f8a288cf164121d387ebab0cf0dd51b009d30c12e170678f8e9fef2a0cf0c9905b45819e2d86090ca033c7fc46a3247a7059e87f4c3fc62c190bde59e9e5e0a176ea3d3c596c12b6088b0f4585f2c12562418a9d3c5ef450620c9aa1d3c2bd4e34e0a5511aa822ec15761ebb044587a2c2f1617cb0b45834acc38571a7bb5383234dd4e48e2a0d3c35343c9a08f505315ba9e8a8e2d5ca753c33443ce176a7aa9385d542e16090b058583234e54e73db041f5ca9e1802093322539e29c2d221e9106b48375c3fae09713a6182eca894f73db055f5e29eca4e48a739ed85bfa914f50a739ed82e3aa14f73db0600824cc115e17ff21a382ecc1a2e0b170b8b8225c10f60a7b0f3d85dec2bf609870b3d85a1c14820b310fd0825c419a221a4aa93c25bc8a4d6527b9ed877fa8a4f0c01361385a443d22099104b4835a43fae09710afd85fec10f60d7b05d38345c16ce0c8d35139cf6c186d6a278646824cc43ee0b1d046b9151c2cae5b511c585b09ea84e0c8d30a39238aa84f0cf7049985e741b5e0c010b9e83234938e16350f1a822fcdf8e1e5d0b1f5bf1e167a1ff10b9a9141c18521e1f0be5830ac1162088b06c58596c12360a0d0b3a85ef412462b113ae3c25c42bf6087b0f8382e9c1a2e60fd0f265271e18027ec70fc087974928e0a2ebf63c2dbc918e7ac72fa399b1cae8e48e2b363de51c10dd46c796fb8b482f58f0c01049993cecbbfa75510afd879ec10f6167b0f8387d1c1482175d05ae82da417660d1506318dedc7c5148c7afa382abc8a8e086eb063c35c416e20931114457d1e165a48e2b7a3c7ae416d21e1504fc55d1e165a3e4d0566948ec157e083f045785ffcca8e6cbb279d50d1e1266170b048582c2c115e17ff22d082ecaca8f79470bb75151ec28e4506bca3c5c2c970d594786549b21ca90d49478ff885cd4b48e6147842c8d8242c56092b044587a2c2f960a1b0f4d87e6c2d164e86ad23c30a48a0e17cb06158222c1b16165b048d8283418020b3d0b9e859d42f7a1f7d049196e1c1482167b05bd879ec2ef61e47067385d74f70e081f0fb787ae42efa08633c015ee1e15a236e0adc3c3004d276173ca5c3c7b3c100256870bcc821646c12162b0f15824ac11160a8b0f4585f2c14361e9b0fcd82e6c14b6168b274387a04d1762fd10f64914ea9d0f1ff11e9687f22ad0f0801065482dbcd7f645072a438f3b42f96088b0f858596c3d021f893643c9ab415520b2311785521e10020ca9059e8e3b4a1761e810fc4879d4105217cb0fe5830ac11160a8b06c5858ac2f560a6b05a585cac12360ab90f2882834166a17bd1230858e45f0a330f0b39829cc17ca385506345141e10020ca9059e828043fe217350614892642f961fcb0415830ac11160a8b0f458362c2e96162b0bd5829ac2cb6084b05a5827ac13360beb048d82834b7f60ab923fd85ef4bff60c6904a882f943d8216550afe85b641aca1e7306d657fee19520aa90b1892e4418ba0a1306d651fee167a0883114256feeb3f60b3cb5fdc2cf4155e5d7b06579a7ec3fe21735061485f2c1856088b06c58596c12360a0d2cfdc59d4798169fb860090dec13021f5105e08370479da0801059e85cf42f96082b06158222c3d160d8b0f858596c17d6091b0f40822c412e215fb0efd821ec14f608470b2387d1c3ece0d1705e387ae43cea0a0d059a85ef41206177d2bbd82554154a3d66abbdc24cc96f616550b72877e418c638b0a5bdc7e9410ca16af06498791286f70801303d83002baf70ad13f3d9deec79da0801060085f2c11161f0b0f40822c41a4209710520892042bf5) (ReplayFast.packedGroup 6 0x7bef8b9494f4c1a0d6bef85ae828f417661e4d067a85f743f460d4caef7c30042e7a7d6f0ffc82014180a08553777858d43c6a1f5f069f85cfc117e1e1f1588822c4eb8d6eef8f679192c12de5f6f37b7836bc18020c6f047b82abc135e0b6f065782b44895e64ef0b20828443f1e487b2471593bee086087b0fdd9ba0c14820d3104b885fec1af60b673a5b91b1abedf1f6137b7d01bc16de0daf225d93cec6c0246c70afd821ec3e0e0ca705d38325c604a50f6beb7c29bccadd5d6f86008598c3ea20c7120d382902cadf09af3cb7515be3ea26ee6bcb7ddcbc1016175506ea85c2c12160b0b253787d841b5e5a6eb737c345c112e3c85043d85dec2bf616873063569beaf5e096f34d7529be126649af25d785ddc2fee080f064787a3c17660d170b8b821ec3cf615fb0b3d93cecdd060d773deb879742c1d406f8f3382d9c10f60d7b0fdd85fece75d57af868b8225c10f6177b0afd85a1c42d14baf86d794ebae75f5a0f060054ebe2f5e1ecf3cd7936bc2ede73db0fc7536be12666e830b3d82dbc12de23d4bcd7c25bcbbfa69af85b78d802935f090f0b1787b7c127e177f047f8c40415fe0d17058b85c5c112e087b053d879ec2ef615fb04c3859ec2d0e5dfd3c579ba0c3fba174f05b49c8dc19a244af84589619af15f0c012efe9ba0c2e9e72370458825c43ea20cd1052082da43f420d98bb97c31bcf25e1f612297836bc1802173d2f17825bc865d532f8bc585a8c4d99432f847b87b3c16de6b4f056a9f0bc3f1e1e5d376b514bef56e648ebc97da33c11ee642f06d795e641802173d2c89958bcbc5f16350f1a85cfc117e42ceab17c7b3cb69e0ad53917928bc12de7c2ea517dc7a42ffd722f860b821ec3f766e8321095f0bea1c6571b11689ba0c19a26ffd05b4590be1b5e46cf2867940bc3cba1f8f239d821baa05f5dcf21e787e3a805f0c010499829c416ba175d307e82ecc7c5227710fd0965941aa60b5306645cf3ec4ee0932a9e7c2eccc79f1f7316bc50f3ecfae1e5d2a0b5773e12de0c013f6785cbc1b021f813c2995c6c8d8e1e7b05b3827ec1af617fb0588885a2fd9f6b4f0fc787974ca8e086ebb67cca1416e156cf84009f33c167946cf860085cf42c6a1e350b9f822fc129e7ab72167c5d74a99d7ccf84669c50ccbce5943312185832a99f571b208982da43e621fdd0f265a33e2c1627db37a79833aa19f7ab70fc75833e3cba08f70437948ec3f1d6f4f8b64836bc12de1e5d3aa79a93c2f5e434eada7dba0cd69f4f3b3b7c85d742bf61fdd124850d3e3d9e4d4f2ea7dba0c16de50e2a6a7c2dbcc8c9754f847b82004167a2d5d1ead821bce21e093b0b9d8222c1b16165b0bad8246c124617bd123085e4c2cea09830506858e47ae96a4f8f6782dbc3f1e17af274793cecbbfa15fb0efd85fec10f60a7b06bd87c1c2c8e0ca705d387d9c192e08fb05a38789c3e4e30250b9e824cc147a0b5d0bae9a4dc17660b6904dc834547c5227711fb3824a42c52177d0fa89d23c2fa9758f8499828f416ba6cb70bd387e9c14f60d7b044382c5c170e26f0a0c7c300412e21f513e5b829029d1f6e830f1487eec2cf6087b0f3d857ec190e17171812824cc12e20cd105b49b22453496c8f86c7832741aed748f91988989415c9648f8fb087e5c7fba41b72f769423c12de450ea847c200419520b3d0fb8823c415e2086905d48363c1aee171d0b079ef6ce21e093b069d8222c15160d9b062d8596c1336597d2abe85ef43dea2584a287c7b3c16de17af06d7833dcfc1d710f8fe985f4cfb7a0be32f2e5f83e2ede7ff70fc785c7410de4a0f05379e7dc12463d5aad07c35c44c1e0b70a507c29bc167a79f716ae8f56c3f1e45b72e3b824ec63ce088b04fa8596c2eb617bd123085e4c13060db9051c9118467c97ff78400832a4167a1e9d04ce836741b52174f0b8e829fc875a69c304fa857d4630a17bd0b2d8222c13961e9b0b5682ab412820c130b045e7de171a5dfd0fc785c74c1ee0c8d279d857ec10f61f07065382e9c192e3025287b821bc3fc61fd3049d834ec1676088b054587a2c2e960dab0bd5829ac117609bb056d85f6c2c4616b30bf28368c124678daa87bda4dc155d60f78b8e93cec2bf6087b0f8387a1c194e0ba7064b8c094acee63770445824ec8b6e6937068f58dde167a0d9b062d8596c117617bd3b3b824cc3ffe0d330bd982ecc2fba175d05b487fa41a2a0d990bc9859d43dba1e890bb65d9de84ee0932ab3bc24cc10de45b72e3b824ec111617ab045d82ae4c4ef0b23213bc5acc3ee638b0ae3bc32a4167a45b7049d834ec167631e7044582a2c3d1615f50b15836ac2f560a6b0b2d822ec1376099b05f585ef448c243b705f285f943dca0c690b598cf9418126c84a1dbc32a47f523319047c8be1418320a3920ab859528b6f0b3d0be987f4c18260be315f287e4c17262756a0dbc293ce5861fdf0b8e8222c2c160adf0b2d98e84fb797ab78b64826bc2d9e1e6f0fcb998daa56f0a710f9882cc467357cb786309b2dab96f1f6534b65b2de147a1e8d0f265d2de116244b7043d954da896f0c010afd825c43ea20cd105689bb9c18c20861359b82c5c3e2e0897053d835ec2ef608c704a385a1cde8d6b378499828f416ba1e8d05d987934122a0c63043382fe42ef60ac6aa9bc7c1c194e0ba7068b8325cd26f0933051e92aeae26f09330458828f416ba175d05d982da41a2a277114588dca2cc6f0d6f3ceb928dc3f5d5a3785158ae6cfb794a378637988dae46f3985058f548de191a73dab11bdbf5c15c209e1047b82ebc10021e810f8585a2c1716088b0f4585e2c12760abb05ad88d542ede0b3d1be48bbc2dfaf0c8d047b82ebc8fae176eb3ebc5904874d47d78b059cf6af7af0801065482cf42d021f7104788363cd9fa4cfd0be5828ac7212088b0bc58596c8baf1f3b1ad85e75e3da60b1d0f0e823dc18de0baf364b87d84eaae1faf376bc32a447e20ae104f087c2c1916168b04c582e2c5aba3d5b04378323411160a8b0f458362c2f16285906a585f2c1656))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xec4111aaab105c882cc40f620dbb6c1175ac419f18b31062f5e78537a20c79ece805b441b7d191b1ba883170d77c082c33c8831ecd2a7e9e0e4a4060c0906146e107c40268e2ec20c5ac50c021ecf5420c23dc1ade17af7dc082b543f5e1e2d502078106d8321f8ed020f5604c3ca1e7b0b3d87a9dae01df8197738214ca379ef818600bde042e79cf818400835045805f78185ba97ef36f030c010b9e9c19c877a0b750bba959f42e19fb81e700b4e043ff208050fd7878b4a0460aaf61c0bb6049745d381e300a8e0327031e7b3c2978e06a0461faed1c0f76043f5dc38186bca16030703f00144008c27c9985dd818f16831bd6b01ed818b3d879ecb3462311048a8ebdb6b0395816ac0db70c9745958184d7b6603cb03537d0f3d859ece5f9858184589b4c4f0e20d70ecc0c24cc2ede1e6f0b05a52043fa6093b059d8222c3d16162b045d826ec17d60a9b7940895b49d7a68713b7c823742fba1fdd05d985ecc2ee61f5d0b5985f5416d20d930b7287c1c13e6087b06d1857ec50aa0aaef940c7ffca1c6785325c5879ec195e0d070f53b5c045aba7f1b18f387e3c139a360905918248c2d66a501169865206167a1fff04f1a640498fa50e3242987974f0a64b8b0437879ec195e4e0b0ff18304c100e0d070be387a9c2d5e4c9b0fc7b5c0411aa2d5d5d808bc145a1209cd7e8094e9bae030c013b6785d74131a1f5119689442c1a19bb01859e823545aba2f051684a9405fa0224890bde8d8242cb6095b044587a2c15762eb8fe80c20042e7a0903150485df46c1208030f22827c42f921721160185904ec3da501865485c542cca0bb91382828c4438d99018499895b49d7a68713b7c9936c11ba17dd043782ecce21e1fe305f185dcc127645510bea8222c2dca6c6ce700f18043f5e1e2d0bb785c943e4a1f8f37ad9466b8c034fa30fd76180615ea0d6f75006e8062c5a7852ed00c20a4d7861ec4f500c79bd9401aa01aee1a00039403a80135da62806808652f92c326c806dc167f78e900c7ca4b8da5066f100c77ac17d6088b0f4587c2c2c56082b34616700612665ce30bea8239419ca0b6905d9830f418c60d990ff982fe46f6e1fc52c346e0062cf62d5b0f3d829a46ceda80185ac820b4b7fd8801a270824cbe0030d17044b821ec2ef61e670b439136c1a798001864e971b4e37227e512c0952f43cf60c990b3d901f416d15bff864693fbc2c4a0b950bca87c542d2a1f97067b836bc12de0b6f3d7f85c2c12160b0b0bd78300412660a6f05d985c5c3cf6167b3b7f85a443d225866bb7fddfbc8dfe6cb8b37fc7c943f1d46ff8f679ba0af5ff0a6f2bbf8215ca1fe1725069285ebcc9fe1ecf3c7f9e14c3cf616af2a7fcc204fdd964ff8f679753cf1ff33e53741878a42cf61e7b2fbf543fe3d9e176f064e9d57cf85d5f7fa7478355414e2175d14d255dfeb6fe1f8eb3bfd6984d69e673b2b0f56dfe3e4a0925059293d7c1aaa08d50f028f56c5aba16af0637823dc3d9e09af0bd787abc2ede085705c694adcf1be78bf233f9a9fc47e2168b0f4582aecf8fe63cf2d3f519fe16a67c7f2d3fd76fc12656a7fa13f821bc163a0a932f949e14a84ff4c7f3e3fc7f748f7e0a3d2363531fe180263bf140e91efc8d8e175d05b487c1c110e1687043d829ec2ef615fb061385e9c112e1e71365b8358444c947bf8f3382d9c10f60d7b0f8385feca77f4ea705b458efe12661fe930df976fe71620d17058b85c5c10f60a7b0f3d857ec2f4e09e70b3d879c43d1a5d6eb0dfc7dcc164616b3045d8222c2f960a1b0400832a4167a0b23049185acc15761ebb0f4585e2c2d16095b069585ef418d2167505f88283466ea4cfcbc5fc300412661f61316f82c7410de5d3f0f3d8321c2e2e175d14d282da43d121fa10ff49bb9c2c821f9d05ae82ecc3ee6699f1ff550cfe12660b531c58574fe180209330b318581c148e17c7051382a9c11ce16170bae9177c3fd21fdd311f820cc16a61f5305ae82ecc162e0a7b04c385e9c13ce0d99053187e8472da0b4cb11fc30042e7a4adf3773859041b820bc10f22972dc1926177d0481824ccffbe0bb3058b829ec130e57debfefc7e8c3fe61e970bbd85e1cafbf0d990f448248c10020b3d0bde8c2743cb60b5b044582a2c2f1617cb050d82e6c14b60b8b329d82f228bbf0c010b9e824cc16d208870b43829ec2ef617a7044b9ab7c95be6ee704648370417820a252e5b9e79c11716adf85a989aa295bf0c010fd082184144962dfbc2995c6c822646c70f3d8799c2c0e087b068b8325c805d78df8b9e87874f5c608d304ee91a0c82261e7b2cb28360c2f060b4ca7afde57c10ae571b236382d9c1af617fb10b49d57c3d9e1eaf1290828543e621fdd17c8915bc12e1755f860085cf42c6a1e3521675e57e18de17af28af87b3c135e4a5ea8afc3004126616910f48826442f020c3704b8878742bf6087b065382e9c1a2e6beea52fc23dcb8be1eaf0bb787d843c3a561eae2fc30043d5e16af0bb782c743c3a086f2b0f9d2dc9d3e1e890fd09bb9c2c821f5106e082f04f73e0b17354f829ec3e620a0704645ee7e1266551f2e5b82ecc3ee6175d1b70879ec2c0e08c90ff487cc412e2438905b2832bc3f3a6e9f34cfc222c1a9617cb05e482fc416461651132a85acadd3f08bb39e753a7e18024c9f0fa88334410e26ee706309d63ad53f0d17058b85c5c10f60a7b0f3d857ec2f4e167b20c75327e1802711f3c8f825c42f421f31377382f04813e08970bbd85a1c4a41409f84999547cba3e5cb705d985f7416a6175d1b7082da43cf6088705238289c14f60a25054b8d74411715d1f8499879542c2a4eed0f225547e2f8e1e7b0bae8db82f23f15fb043d87c1cd52e6466b88fc30041b826ee70598825c43bf60a7b0ffd9d87e2eba0a88ab0fc300412664f3b2bd7857ec3bf617fb043d829ec1af61fbb060387c1c108e164704138329c174e1f67064b823ec168e1e270f939c4dcd6ce0a412d4b9919c2c2a38b0a7f7c7e5ccfdd77ef86ea95ebc6c0167ef842b833dcbbdd) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1625056a825541ade21317af085d354a421e7b0b3d827ec148e1ea70473bd8443f1d8e11bb72b5f83ec231e6f047b82cdc14b21ecd710887d8472e2e6410b4587a2c157609af5170831bc4fb6176f0fd787b3c877a4ae2f108c31bc135eec110b0588d542edeec410f5285abbd8238de10bb782a943d4aa9210f5787ebc3d9e16af2e0990ef5d88245e3710092b8c91c60809061485f2c3f960849285d9a79c11160a8b0b15826ac11d6099b4bf0bdf841bca16b31ff587eccedca8e20fbf0ce2058582d7e1852985acb2fc30ca37df082abc1b461ee52ad67ef8610020c0145f087a042c820d1106589bd8b17c30c01059e85cf41a420a410f5a824343f6a0b750bbe832e43efa0bf90bde87b4419060ba0c6f0c9f6dfdc1f5e19ac2ad786135ee5e0eaf0c77ace0168360f2f0c23dc166e1f8f052cacb854dc283610637aa8857ec2088b0f85858ac2cb608bb79b09584c5ac2da216f70bfb8693b6fce110b777b862ede1ea50b579a30c3f9648e30545abf042c261e13056d87c8b4dc31f611cb88378418de0bcd13ed87b3c2f5e176f0fd7a2b8695c64c7d21de6cb87c5c23971171aa8b83c5c30c6f787068b8618de2354e170c2f35aac182e1a72e82003f9c308010654be384185208290bc4836243d0215f10634858ac1116093b0be987f4c3f266d40fc70c28ac2f161f3b0be9aee843fa5a8e185929d38ce74668c2f870c8d547592aa20e870c7c2c1716088b0bc58286c1bb60b5b2ffc6fd86ac86f76104458232cbc46cf6186959400c7555f7618b15822edd441d76185c599be4d286532ed3b0c89142c56092b06958222c3d16178b06ed8256c3d767658c5b0c366416d1f3618bed820ec3d16178b041587b2deac1c361a0a18238b06c31deb05f585fac11161e8b06c587c2c105616cb7ab0c20a50ac20c28eab0c7b3c135e0c6f4cb06958611ce161739be6158610021fb10bd885d0466719961847ba2583d2c31ecd31616a5863e4a2d090be462587c8c20b950bca87e553cc21f8ef0b0c5c9c1ace0d3d04999668c462217f3117b679863e4a09250592ab1841ade17af059b85dbc3cdeba610b5787ebc3d5e87a123096e98610020ca90f6692d0c7c624c432a7e892343f620aa91f10823a4ad9e7465065087a043c62756d0645671863cf616177a306b1863ec20b3706f0b5e83e8c31e330b198324c3e263a34f230c35bc3cdeffa10fc76118610021ecd21a187ec43c1a160d5430c2304d685c861860085cf4148217750bd0824342d6a177d04219a1eb00c322452f117fe87f7421f61059b8378472e2168b0f4582aec46aa27db6bd0e9e85cc8287a10f5369e862edef441529061e863cf6a520fdd0c84c5b741bba18fc99a303b7430801059eb9485e9420a0158d0825dc2c1627db20338b4258b4236090b15824ac1a56088b0f4585e2c1876093b04ad87aec3fa61fb30b599d6c42dfa0d12e2d0c2cf41852082937a1858ac11160c3b049d87f4c3f6616fd14346c68614b2bea10bb76468619520c6905c88f88413620ccd0f186fa8610020ca90b058bc145a1249db0614820a42e8215f17e508222c2c560c690b0c826c419960acb0b6582a2c3d160d8b04f5828ec167617eb0fe99f4843f660d6504918a1a3f9430ca90465aa88413620ccd0b0c878c49ada0c68fa50c2cdc14b2a4a12f7699e9d2141a4a184008596c12b60b5b23d38222c3d16178b046585f2c12560b8b0414bfc843d0190a18400a4c843d029f21168485dbbfe430ca904c4be48418d19f218614820a4131217890bb79276dc642872104458232c1396f9210f0461c861952162b0af5831a419d2f921056585b2c3d160d8b059d85fac57ed932193ed85dbbc6430b3d5e90828ac7212178b22eb6f48619520b3d0614820a417e209890634858ac111630994a90ca8242f79e521c29082cdb4a430c8706b39aa0b0a430a5950907e48610020ca90474857c4667209b0d490c3004170208413c29879ec13f61ea70688b99034243ccc10bd7af0847c621faf263e9e14c877a1e7b0b0bb55031c430801059e8258d8582171506f285e142d6609fd364285b041bb1da21bc1c953f4fe85ea21ae219788b5443080106548232c2f961fb10bd8830a4105208e90ba0832842c322560de10c2abd8b82842111aa822edd882088b0b578232d4b821fb10bd882d9490260caec210f0f05c40245e37620b910520421faed410c5f2c1056088b0f45858ac15965e22c810c323498fa785321de879ec2c2e95c10f198278c91c6afc1865482024185217cb0fe5820ac11160a8b0f4585d2c2c560b4b040d8266c10b60acb0bed87ec42f6208e333cc9f9cc15520d192eb583543878316af52e082d942eca0caf1188879ec11ce16174ae087ebcf07254fd1e7665706877a87410f19697062eba2f0ee2e0c5cf412661ecd0fd7931f4b826785321de8d08c8d8e2df70f3d9238c3cce0a470b0b9fb948e76087b0f1987a4c3d0e0d17064b9d6f43d5e0849041485f2c1056088b0f45858ac11760beb556085abd35830c930f899fc0b5583acc106578258d858216e50beaa700411ca0ab105b470b06195216551c40831942d660c69056e9740b5983559b5c2073307ac82bd41263e9e14c3cf609fb0b0b85ebc155e7c630b0290ef4fdca0caf0f1987a4c13c648e3239d91b1c3cce087b068b9d6f43d5e0849041485f2c3f96088b0545858ac12d60ceb045d823ad4e82b8413ae88b5e34e830d05357e8b5e30e83173d71a0acd042d5e4613064982a4c2efa090304918d873668345e3762088d54ac25e34186ed820ec1116178b0f659fb8b7a830d791f1885ebc98fa78530f3d8585c92da43bd6aa0dfb943c661e937ca069506199a0831151885ec3f28348e3239d91b1c3cce087b068b9d6f43d5e1ee50424b6804105217cb04158222c3d16096b067582fac1a0a0dc50b2a8e20414720c3906329f9b3ac83fc415620ae903cc830c010b9e828d42c6a0d0d051f6e906f0a61e7b0f5385ebcb8fa0aaf0fd7858143d9a248d0657821443f62661306059310bf883) (ReplayFast.packedGroup 6 0xfe7185f6b3ec37ce317b1377682f44a7c5ee71fce88c58533a1ce71a8ee82ffb1ce316b14300a59c50ce1d67185f685dbb2ce3da7105f6822bcbb860acec338ee9c417da08aedd38c25bd84e1da7185f6877fb34e3161d75007a9c6132e0db72ab6b3ec314e30c01053087924a77dd271ee689590c62c1e2718f1b8587412edc271ee3887e3b04e3092b1122be44378e3170b5238771c7e8e20ad504169c08c3cf6c4712b767d1c6bbfa64db2b76751c6a48680012cfe955b348e3c0712b76711c61a0e8380c238ec1c4bf32176f6c38c7f354a424e630f3d87a9c11ceb780f838c77b42c1db0718f2e857b410dd9071d7a8be74472e2c9d0e038c7b546c020d170b8b8225c10f61e7b0bbd9e70b9f6383d1040587b541baa36010b858345c162e1717044b821ec14f61e7b0bbd87bec2bf61e070b5382b9c2f4e167b0b43af2c42e9af2b10b58828143d9af1b17320823dc2ede1e6f0f679322c1aded9b104d7831bc4fb639710fd787e3c3cba8d10ecd8c31bc135e27db5d589330d1a221faef8d8c7d8536221ecf0400832a51d621f71047887ea410d2088f0b478363d1d229cb106bb63ac62ede1e6f06b7831bd4d624263659869ac694fa66ff04d789f6d75631f8f052c9238dd5630801203387a054942e320f958e8ac4136e86014d8864ac63f5e8601109868ac63d9eb731059ba1804a9b5bcb186b7823ddd9619cb1852caa583d9630c6f42586b2c63e4a0a593231be2c566a22fe904718222cfd86165b3a5c612c63cded8b0fc58c7c9472e2f360ec58e82c4100a0a050bd7ac2c43f5eea0110986c2c615ea1ecf6b9892e8c4261a0b1d398b7cc4136e86012581a6c43be631ecf5b98b3cc497460b36e798fdcc5d4020b36fb98d536c1b6db731aefe82cdbae634a03059b8f6dc155da7318b58826bd3862be314898a74c5e6621ecf4598b2cc77a220d4ec598d29f43f1df331a621b4385d2a2224559a8a5944111644f90b2d822edb1a2176ece98c29642ede1f25178289f6c5a12d5e1551097af493b6f3617e70830a41116872161b08238c2cb61edb045d9f484ac2667830b3992f0b22630c010b9e858d43c6ab63105e6a6c437c630c010b9eb58c4146a16350f1aae744147eb63185e6b3743ac6382310f67a18c415ea5fd34818618c7bfa23e31262192d0da1c2e9511122acd443f6296510445910cc89f2165b045db6345b7a18231852c85dbc3e4a1e5d3885670c63ec28bd144188e5c43e160c8b0b4582e2ccdf22f617ce88222c15161e8b0bc5824ec13b60abb05ad99e0c2edd8831f3e8b7f44bfa61ecf4818c7e3cc05a4cc305e685dbc10de7eed29d577f46185e0d4f063f980b4d6c64cc3062f87a7c2d7e1e252d8d79f4615ea3e3118b0ae34500a21ecf6de8c2b3c193e0bcd3fcc829a4b4b18bd1860085cf4146a1635055fae744147ec3d1dc688c58307a3d841448885b241adee9910bd787b3db3a1cdd1cc689310c9686d0e10f68ba544129a22450651913e52ca1f9d1ebb082cf373a30c2d23c976746179ad0d0cce8e1b455ea2a76164e8c2004167aa5410bd882f443fa253e34b688222c1bb608e333cc85a8c19761ebb0bde82a2c2f1669430fa5834ad79a196d1840087c2c2e96162b5e6861b4610020a0b052a88d54a4daa541045d832ec3d76088b054585e2c11961f4b069585ec417a21fd15e68e46843d01dcd1ab21b934414aa2355045d87aec1116178b0465834acbc45e4d1dfb0b3d844489c4d18f5587dac78adf8d185d1833e371a36ba520327634716a20b3ccc68c295446aa08bb055d8222c3d16168b59a8743464262f2510fb08d614166e80d1c9a8858942f2a1f95047bb5d4514a1af51846587b2c1116178b041db0d83aea30b3d6870acd441116165b045d826bc18de4c434ea8a594489f2176f45a8df014a5f217bcd9a8c232c14369650c9a8c23dc18de09af5328af544134add50dea8e7545baa3e59145286754685461faf25a18f8c49886d0e10f6882abcb82678530f3d8291dd2a222450fd8b4544b7c6b510f4a8c58ac1256088b0f458286c12b6364ce8a8e59441436088b3f7191b1cae360caf0f3385d9c10f6177b0f438345c192e08a74e00879554b8196518f06a94442c19a651852a88d5411760abb044587a2c11960a1b0b45a118514a350e35e887c94788a21625056a826942d4a1e6f059baf1442c16e040de28c31bc11ee176f0b57826bd4b224c632236889143f5e31e73015941ccc015c451cdc8831bc135ec7910f37a5e45ef2269a33015ae245c0a2e5810bb79b82c10dde051a60e831fb40a354bd0f2a8bc3b00a31f0b0b4582e2c11161e8b0bc58376c15760b5b2b097de463f5e524b36c19360b2f23b8915290879ed2a21c7919ac2bce4411eed39149c0a544337231fbb1d9e8e66410f60a9925767ce4611eed59169c8d67f4166e36313c29879ec1a0e086f2b8d8fe5c6cae395711aa9584d6a225c6d6900952f3ab23524362c8b96462edea5918b05974e38b232d5d04bb8c79c2c16b2013402a2803d323174d5290879ec2cf60d070f5385b9c42620b370f66826bdbd2217770b17b6243bd23b6914748b6244127e4a7d0f5f63a46101e4a7d06076da47cc82aa910b12aea45b1220c0f2eb29b60c2eddba918f5f95c6cdb065b6330016aa461952a49104ce836743d7e571b36c187974b6c66b63057f829fc2cbe0d9f0b058304c8f5a1fd304f88214c12760b29044587a24c3b9a491847bb6243892309651a98612463fca0add0f8c6e246eafa1faeec48e4c442c4a09a5065285a9536221ecf1ac2b81042d5e1eaf0fd78582c467e4a7d0f2e821bc18261fd3049d834ec1676088b054587a2c2c560ceb060d8366c2e5609ab047582facd8b59b11860085cf42cc60a350b1a821f42cfa6067051f64c462f5e1ecf1ac2bf44485461faefe88f74457a234a7d0fd7774472a225eed0bb787ebdcb028d1184378e03cd6b5b511865785814155d95118bb7953fc780da511840087ec550c217b0fc88c2b2c125616db0fd885ec4bc465be30f916244785c2)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3fb505ad90c0c8bc5a829e3a4878c39053162b04958222c3d160a1b0b458256c4fcda0298b649d1946f1a8b48ffe4ef22417e25302efe4c2495339247a6f7e4c2c94d185afc98f698582c3e8616cf059e87ffc18de93c9067182b8c11660ab305eb85a3c197a0b3304ffacf242ceece7143006cf26140a1ecd43a464f266b0afdc90fff859bc14dea9c8fee4c5b243e4a161d7ce4b9724140a1ecd052c837843f2e54fd3cd8a4c23cb930a3704cb82add7392a148fce4c5ac5a611b9c98502b4c24166d99c9841487fc443b9a9c98fd79884c1b5ebec90502825bc16de88c9067bbd324132e085742b86fb278d920b9706bb8333c2f2e0a4f046782dddfce21eed6ba4878dccdfe9e88e364c300410aeb4c90bb885bc43de20d970ffb82a3c131e92c90f66bd3242c6d92c9ee6482fb5ae9216374f4482f342c4a7beeee64c7bb42e3ad7490f07858dc4dce8f48fa64c2fb55001b4c985b787e5c135e08f70bd7aa32417dad74904b7b3ec42e3ad371059b6a3263d9aff494464c7bb5ae920b36d864c796c12b60a8b0f45836ec15763c890b597fd27be920b2f7f3877d27de920bed60b87bd279f6225a74ba4a39c31e933f9739968d0dc6fadd7498b58aa0032e9336015e389d60c2e2dc7498650837230e93e34904e9824ec16762ed7044587a2c3dc2c570c5a4c200419521f710478ba584146de3498f2e9a3b34693161d2dd170d263ffebd490b85859bb7a931fff0b3785abc3d5e1faf0f8e87b3c8c261e7b0643833dc3f9abef0d2a4c5abc8c261eaec2a4c77ac17d6088b0f4587c2c1056a9499cb8adc23929308490f728fdc42f91b149cce8be74472e191498f9185bf47719a149c0a4b89c54d11814985f6a7a23fc93243521de6f9262d9a0a597178679266c121fed0b158222c12761fd30be98364c2f2629cef324c7fb472e25ebd23d3be4847399ba4986d7ba923b4931f634b78669262c168048f524f892410160bd50b8597e6500920a6f4924c790c90a5e249e12485b55d891c249e224829bc90a61ed30b058790d0091ec49b915ae1243cf61ed30b05a01242cf61ea704738790ce2c5c449afcc829bd15c2176edc24dc8ac3cf66ae30bb77a126143a63b10b2d82d6c1116178b0be582e2c72e20c290ff8a928300930a6f05d785b3c18de09af0bd7abe27af1216250f92836bc3d9ee888ebc4c35bc1b5ec788f3c4c20043fdaae88e3c4f4e243ff20a05067ba2624a1c678530f3d87a9c3d9e213164c4ae623a7130cf75ac464e2610020ca92033830a48fb60828fec4c2cf42c56092b044587a2c1276095b0fe987f8d2a41b5898fcbafc2417320b590f3782cdc11ee998950c46e626dcde36016b8066627e31248e2f4c4c3564a1c64a7ce4c4c2d64edd5898985ac82cdbe3130a1d48c489f6c72e19189850e89f6dd561a189842b9884d7e1181898ba69cc6bfd130ca9055482745be119e898f66a9643dd13089d0fc76ba265a1227db2f5e8e5c43f12bea10f4065a270c0209b6f344e1804146da6898f1b87c944fb623f1291b6ea2617460b23554485acbd5131f210b9c6aa261b2617e5447862a26167a17bd04619968c2cb592898bc582e2c62c29370e144c21bc183a1f8efe44c281447a1bc89ce4482d6bb913082d1098672262f167d0323d36b2263f5ecc898f2ebbdc3191346c72b8d9044c3cce0b69043d87f743c2a1e870b238345c192e39b106cc7a2263f1e0d5958448215c19ee5a62d844c215c19ee9b911e039322cd5361e7b06eaa94837e13b07167d877c261aa209b0cf84c596c16b6088b0bc585f2c1716b709840082964bd7a6f03061469c26a6fa1e7b0b3d87a9c11ce4ba3207e66c2708e2cfb0f584c7c2c1716088b0bc5824ec16b67dbce984c7d0d34e193098b0587d0da1c20c8d565860c2610020aa11a256f4261ade9d08ee84e718503e19d098400832a45aeaae09054a836543f2a23554b7890d0c471608bb065d82aec3d761fb1044582a2c3d16178b06a585f2c3e96095b06958fed533a29e090554823a43c620ca12d7e678261002e3f106546b827fde28e08e704c2e2cbfc58e098bd787b3d8fe21eed45788790c3e863fb50b2d8256c16b6088b0f4585e2c119617cb5510824ac171617b10fd8aa3842c4a092506c896f8c12de093306d782abc14de176f0b5787abd6a220caf060a85c2c16cafff10bea858f472421f07044385a1c10f60a7b0bbd8305c152e0897219f830cc3e260bb3063187fcbffe30d27059385c9c10f60a7b0f3d8591c3ece0d1705a38585c867e0c330f8996aa38fe3fdf10b1285b543daa096f06d7af7c43d4a0a6f0b57a4fc47f6a17ed5af064fc62fda45e2f1f8c31a41aa216190ba096bf3fbe3edf15ef8cccc42ede161d45787b7c62e16096f06d7829bd83e21e7b0b0ba97c5cbe317ed4578697c63c863fb50f19858cc2cb60b5b044585e2c2f960b8b0bf6aa88551c209250b5787abc19262334e0f8c321da5e181f1b9159e14bfde3d4f148386fbc61b5e096f05378e485c2c1aef18499827542f3a0daf04b7b61c43f5d96f1854a836543f2a235511c582aec3d761e8b0bc585a2c1a5639712ff162bc6a9fad0e15470ae983a5e30d6739158b483c5e356431cb8afd8385e30a9506ca87e5446aa238b055d87aec3d16178b0b45834ac72e25e22ea78cfed416b6224149b8693c61802173d051a858d41a7e173f5ce8828fbd1e315ed64786a3c62fca2d78e478c304de1e188f1866e827cbe1e35fb133716c3c6167a0afd067e85e13c1e309330bce87975e6e21ed30b85abdc53ee3cfb177b8c27b410ddaf719fda8596c12b60b5b044587a2c2f1608cb049582e2c448a31610fd885ec49fc6b511065782f34835a7118f9b8cccc4addacfb0e9b8f0f44a40993718b2d8256c11161e8b0465824ac448abe70eeb8c200419521fff0fb8823c415e216a905d48583ccada557d0b7a8f8b38ae31f0b4138615c7ace2cfb0fcb8c363c12eed971e9388fed42cb6095b05ad8222c3d16178b0465824ac171631614030705c750020a76c0b8ea0042d6d) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16c944c482cdc2d9e0baf047b879bd8c020c6f0f2e821bd851283d10f218fed42cb6095b05ad8222c3d16178b0be5824ac1716360911f8bbf25bf9216af6e8487abb30b3e39965cc8215c2d9e0baf0fc7a4165f2321faec82cc2cdc10ae1f8f0f2e8300445a25d4f5d008ca14a1c6722f063887d443cf60a41068387ca514e21e4977b885a1c8f7e83d10bbd834f43c860897120a72e6610ae8918c5ccc200419520c6f189083744abc5e39986ac82d643c6dc399ffe48fed307339319059baf66618de0a590fe682ebdad3281f10f3d8239cfdcaa5610f49b0c6413c648e30f57877b41092473b1fae97af50a9217cb0fe58222c1516162b045d826ac11d6099b5f4c82d8d32c1be9986378e4842d0e177b044bb49a42d5e08095660a3883ad330ca90637bbc6416aa09d51c909c8ac110e16870f3d829ec2ef6167b04fd8291c3d4e08e73f72a9584118e089721deb34643d2609e36934ab46410de16af0f57877b535d208097620821248e763f5d4f8497af4d3ce85495510b74657bd21fcb04158222c15161e8b0ba5858ad2fc2081b04cd82b2d85821ee5068c9f9cbde33b9190637a07c498fa1e7b3f72a95843d261e5d5a20821bc3d5e1ded04248fd74bd7aaa2104158222c3d160acb3f71be5056a2193198f16a8c63c633f9190fc768c6616b24fbce18cdd6f5688208972fa18e483ba330ccd7734b9463da330d8936b66b46611cee918e68cc5b547242a5613f7285a1c700a7082f28cc31bd54420c290445b69a3f23309a531516e46771521ed306b7a2463d233a5613ade9fb9392330c6f5e84624662d9e0baf588cf5064100a0c05050282154172a17af04d7af867dc3221310f67b8e03dc331e6f109887e5c3d9e08f7730c87e3cbb868228f30cc84c418de082d70b0879ec2c2e1ecf0557832bc2fdacfb15c148790c7f6a16af0b19878cc2cb60c9305b282a4c3e26088b1d1a9ce2410de17cb0f5787d85bf91b4198bf6ad6a3a83309af0bd787b3dc4d2a3e90ba6b85843cf6167b0b0387a9c11ce08170b0bb40643f5db0198fb09d00ba0330c010b9e824cceafa5c7d52b09fb94877a8ca95a2091b1c8226571b0f338259c10f60a7b0f438345c1b4ec86104c0827042f820cc9048682dd42da6177d05f9877cc56c20d8d052685d7516c1a3e9f1c087ebc3f2e08f76ef46f7a64ba25afceef4fb7a5a2d2bae8f6f4c31bdb5d2bae90f37a67a4166e0a597cf4ac5245ec20bcd1cb8b73a3f3d31e437174bb9a5ded199e9859b82cf418de0a596178af9242e468ee950b48e5c41916168b054587a2c2cd61fab055d8788c1572e169454463ba6167a0c6f04658222c2f560ab90f11a2a242e060d2319876eba744521f8eed74c79bdd5d19ae98637a13a3d5d38ae9797482964166d8ae9e974bcba7b0e27c130fc774ba6166ea2e97174c7d85b0e1a2e98637bb3a562920bcd6e68b73a7c2c2fe4977b47b3a618de1e437c7487f35c2c21e7b0473a9584fdcacca90437a13a63bdaf268fc74fbda418dee0e9046582b2c11161e8b0f85858ac10569f6930e1643a63bdab708f074c31bc2f621fd105e8a5b441116aa214fb4c77b491c5ef69840087ffc18de0bcd70b08f70c56361e7b04738205cb8faa5613f72ad1048d8e41132b8d91a0c91c61e930f578799c1092087b0ef68345de1c2aa21285d820a5a4d2c861044587f2c105616af0b2087ad41b360c5b045d82a2c3d161e81048682d2c15961fb505baab3042eda16d37f4487dcc3db9d169849282c958691e1698b81bb6a342d30c6f0fd885ec462421f910628837444ac1ee69859e831bd4a8208310bd88232cb626088b0bd5829ac1572f8d10b81823f51511da69841587a2c159617b10fe882f452da1f269a85daa0855291d2698b9ea6b041265e269857aa56a43cba1e6f0fcb823ddc8d21f614fb88790c7f6a0b5b0bc582e2c62c2c3a9059b791a7df5284690416aa80308d30c6f4fd48fed4179a0b3777b88596dc2c22d7564148222c3cf60aaf11228232c154e5c130bd887b442eba8c88cfd4f32259f61efa9fbd4831bc3f1e0bcd56d47dea618debca967d88790c7f6a086f0fc78596c12b60b5b044587a2c2f1617cb049582e2c6c12efc96fe485abc3d5e162d6e8470ea6b2dae16134389dbe43cf61617120a7b6a6656e32aad6d4c2cdc14b2f8295e847d6a740520a36dad4c31bcd7b647a6cad4c5d343d9a0acd0466b85843cf6167b04738585d39521f970f37831bd2552cfb10f218350c2e863fb50f19858cc2cb61e5b04ad82d6c11160a8b0f4585e2c2f961e9b0fcd82e6c14b6092b05c5b32a5bae29aa935a79700b35530c6f059b9ba0c3f1e36091b0ebbf25ba1216aec954c77d5f952d471374187975d4e1fca98f2eaf2a613da17ed05a7672a62fea0bf50fcbb3ec39953f0013841632a62e7a64830ba98345c2efa087b0b018799c121a08ed069e6e2a7d6521ecf04d7b22a42edda8a98f2e9daf39153160b0b67835bc3cde80a96054642a610020c814a1485d5b81530baf4494602a7be5217af5d94884c3be5317af5d9487e5c11ee0b37439482ebdf6520a590637830b55f12c729f4249238b0e531f257d94de18c3f1dbb298f1692e8c6252e160f594c7b3c2d9eee295f14a0ca4175e8929041b825dc4ae2f47167d860ca618de16b10502ba4a4197e083706c7857fc17fe1fdf063f87b35f2e22d7505e68327d325216c9052c837857a119929cd1482b3bd253160b4894bc4a5125394290fd77c4a63e7e7c0351a4830fb225381293e018793cef460c3ec094e50a584520d4edf14c7f54147e9429055f7b8a615ea1f975314738a6166e4a0330f2879ec2cf696298f538239da881a629d27882ebd36121e4325716e8a6185aba48ed14c77c589a19a2985b787b3c2f5ed22929218790c95c6c228e914f88a4179aa050f114c2f348359a2298fe698a8b845325712921608a62f5e0caf33d187ebd2852176f5a148795411cadc892a5e6d0a6f2da596d24c4650a615eaafc8f214c2815dce23fb5494482d6bf0530a056cb86e0a70c02) (ReplayFast.packedGroup 6 0x8e05067ba6413720b0d59064e9efbb320b0801065487ffc18deae050fb8823c42fee0d0f0b878323c3d1ee6896ba4af9e54052cfb106ac835db5c0b6bb505b7b07e31c0b08010fff822041b2e16d70bebb0be34c0b1f97047b87b3d640a0b6f04b7833dc2f5e1fff0bb7ba9e42cddf2058bd7a9ee3640b1fff06df828fc2f7e09bf0507821fdc5f1fc058f698582d28526bb56602821fd83f1cc0585b785ebc18dec7b9068e836bc10de9e4973c4a0624166e0b5974027601618de3ceccc02c7c742edde8058fff831bc2c161f25168489f6c10defd891b04a4e243ec297f916ae8f56caa16710f049d82cec11161e8b045d826ec1536c9f8cbfcc31bce21e093b059d8222c3d16096b045d826ec1536a0d90f57977f46c02e9f96cfcbf7e4155e0c15333887d94da61fdf9849987ffc18de31e70646827341746ba895544832bc2d660b6520f285ecc2ff60bb306bd858544729d9f9863794ac42d5de9f9863793d6c42ddc9f9dd448b5e4139a0d33063785acc1b461e232470707e785f20a3f0bdf8337c137e0c2f0babb8be4140a0db705acb3ec4105aa0f8cb7cc202418261fd3049d834ec3e76088b054585e2c12d608eb0515836142f0a17c9239085e259f01e2f9e3dc82f3541f1c2f9ca14b5d2569f2e97940b8834dc132ec1710fdb82f344262b0f8da7cc28143f2e1ecf547c87d7c1a7e173f05e6a83e5a1f2cfb106ac8253b51f3096f06d7829bc179ab0f9d07ca43e3a1f316c94b3c643e79f6216d5695c683e610020ca9063787bb5b2f20d5705fb8377c135217a90f998237dae929429055b87f7c140a1ecd058e8327415be0a4f06468fe5c6cae0a5906f0891d41436161b0f0d8246c11160a8b0f458362c3e160d9b062d858ec1336085b056d82b2c1856fc89487487e54124a358d0f4087fc4c172c978ecbcea5e4140a92b0f4bce5a24147da979f0bc87ebb92f30801059e831bc3f6208c13642a4523c2f394291ac2b5d257cf21f97473c6f9e610020ca9063787dc411e2f5a93647639e62ede0c9d1fee82cdd2cf30a59732c799e70cf21e5d04f685b7b0cf3176f0b8585fb43f1e09a5456c7a9e63e3aa7b8d53cc7c7410ae8a79c93ca92e43efe0cff53dc649e63ffe09df05ef85f7d30f1827985b7ac1e4135eec78ee3ce9c25e0e20d76f63cc7ffd48f2166f042b836bc19ee0baf0b6787e5d8971a479842ba11e388f31ed3495c611e63f2e6bb55c3cc33dd90f298798bfb87f3c2ebea7b8e43cc5b3c175e08f77ddc6c1e63f9a6bb4e83cc31bc152a0d950fca88d54471608bb065d82aec3d76088b054587a2c2f160d4b0be587d2c2d160d2b58ec69ee614dec7b986d793ab5f773ebb90b6487ebd177282b8f5dcc7ebd7492e9890fc762ee61b5e1e6f06b7829bd4972ceb9059b829653b720c2d695c87c95d2719db98637858942daa0c2d5d2487d85d272176f055287a943d5e16af0f2e87b9410de080950dc877b4dd2e854967d8bb1042f960d630445858adefc1a1b98637821243bdabde95510b25242fa2088b06328da639d7316b105ac878b54d721ed56ac0a49253611a6b9e95c87c95c5721f6125d1859ec3cf61fed0b8bb3ec46c0263b15f9c9b36ba573176f495cc5c2d9eb1e2b9df848790d7bb2ce28c15ced2e42c4a0b950f9285ebc1ade0a6f06d785dbc2e168cd8da5cc5ebda9730d6f06d7a62e57451a4b98b05ab76389730a0544c4a6c243c864a032429662e63ec2df390b5882d643c5a4ba316ae82abc14de167b1ccc9660c3cf6360133316fce618de34ecef9cf5ce43ff20dd5056a8b57414de1e6f749ca2ce3ae730c6f0f37884c4166e0a6f052cbcce417aa16d5459c87b4c185ac7294d2462ce77b32176ef99cfa4e42edeadd90b85ac46412aa0aa50f5287abc2d5e1fcd06379e14c98fa50e30f3d827ec148e1ea70f2e821bd727208490ef6b08e5d821b9398424877b58472b5e0f49cc31bc3da6160b0616aa2a58f11b139c89c87fb42edd9139863785dbcc762165b0f2d8256c1ab60b5b044582a2c3d160d8b0bc585f2c15d6092b0bb582e2c6c1208490400832a418de08290be4825043d021f21511c8279418d21df106828214ce4c9a239cfec8ea73847308010654831bc101217c90be587f2c1056088b054587a2c2c561f2b06d5833ac1176172b04758206c13360beb4708aff642e2a0de504f2a2f642d660c690691831742c26c49106d6823041169bfd98654831bde7b19fd98654831bcc762165b0f2d8256c11160a8b0f4585f2c3bd6093b0575824ac157616551c40831942d6643b1063462f661012b0f0f9ecc5954710239af063285acd06128491063460f6705c2344b1cd76f7661baa70232731879ed2c51add986378202c152a0d950fca8295446aa238b045d82aec3d76088b0f4585e2c1a9617cb0b458256c1a56d1d90bb76c767f1b291d8e8ecc25bdc3b191d99cb8a7b63c3b30b6f5e6cafb65b5b181d985ac8f7751231bed9c36ca7da59f619ed98400832a418deb1496178a5bc43f6217b14f04a2e64155208e9541461b662daa17af05e6b3d63b5b3fcd93109b81051232b2d9456cc5ebcb2dada58d96cc31bc3d9a31611f1890d0c3f6248135a887f367c08290d8de6cc7d8c7f6a17af3b71bd365c0828cd98fe6b3d63e9b3f8d9250182cddb4b20b595384821bc3bda6e96fc6cc200419520c6f6d24b0bc472e21fb10bd8a782411d23e213871643669d5a17af67ac6836610020c6f0424aa5843fe208090f40834143e42df80e7acee9642d62085744aca24643f2e09af0b67a356411eedb59718c87ebbb6b30af50f66879bc175e0c6f16baad4443f1e1e5d707887d85dee280d164149db8c448a165b05ad8222c2f1608cb6704635662d920a5952ac823dc3cde0baf732c695663f5e08f70f37b65643ec2aef0ecace1e84d5c683990592824954a91895985cc835647242722b0b43879ec2ef6089704d785b3c3f2e0baf047b879bc3f1ee6590fd7ac064e806ad1924deaf663ccb30c6f057a87b35f0520de1648c6e96610aeda5984d787e5d30b2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xedc5fae287e24171216316e827d71610020ca90637933f43fe20bf10f40831a418621e7560e27671610020c6f04e487e24636a1e810b9a82944101ac49105368244c1359c1c5c2488794c16da08ad05b1820333d8b08f70bd787ebc175eea796d8297bb5df0a176ecb62c30043ffe0c6f042bb7d15718a17710b7887bc42cd21e6906cb87ddc3e1e0a8f04c7858dda98a0a0f5a82a50a43d9ae42905e682e3d698a0b77052c83785a0f2e5f0da62c26957209d4c5857a830b5098ae0c54d2482e3b098b1f1d5fa282e3b718b16cf04b79aed411eea0c50fcba431415ea0b6f5644b07e3218b0b6f7902783163da6a604d062c7bb43f2eff44c062c582ddf09ff45d282afd162c168c44efa2c5ac418dee14504058582c152a0d950fca8295446aa238b045d82aec3d76088b0f4585e2c1a9617cb0b458256c1a560cf74ea285b3d0c021eed35da85dbc3f2e08f706d7829bda3b19d45b5da82d642d9e1f970b9ea951412fa0c8f0bdfaa9e43bfda545eca2be515300ab204fca2e29e4117ef204eca2c5fdc101e0d0f0f478363c181e1f1d0f16b7e15b8f2a840f0a2c7ffd5c8a1771068785c3c191eee454b228303bdc8b94297a226b91619ee09330fffa99141b66e6450f7f659163c5aca44f322c20b59489a6458537b29143f2e1fff7a22a50a5188a1e2f0f16820bb948bf2450b67bb113e48b08010fff8220416ae16d704eba51143da6942977c2a42a5bf0a0b96f622c23dd188a096f7a22631163da6e044fa22e411411ee1ecf4a22daed42f5e0b6f0fcb82ebd508a16cf60fca83e5ccf2b044d422c2bd5608a1f2f0f8eae1e3608bf2050f76a9413208b082d35da78116175e942904b787ebc19eeef856d8277e16113a0911413c7be162d921f250537879bc2d9e1fff0b3787e5c16de0c6f790287bb5210a095b0f45824ac6c128b8544c4b0e13170b0c6f0f76a42142cb60b5b044585e2d3e09c3858499831bc1b5e1faf0bd782cdc9406c7b90f7683475ca0a908504378250c1686b1390b2d8796c12b60d5b5f9c87abc11160a8b0f458362c3ec217cb0fb5877ac3d36093b05d5859ac12561fab055d85dad290a36097242885bc2d5e9a8505578b574182a59831b00999c416ca1f6529e7832bb350b0c6f7a4282ae4656e16b305f182f4df90a4f0305f8831742f92166d0f567f2162e2a09650fbc8ac8418620b89160187fc42f91f485ea4285c554109d485f04285953290bea89040079217fe0a47210400832a418de9fd90b8a8379413ca6eb10b59831a41a8217e30591b68a3210b63b172827821618dea8f0d042c31bc3cca271959827fc1610120c133d7eb3c133e0b08cb0be582e2dcc91cf0586378596c12b60d5b044587a2c1b161eab0fb5824ec1576176b747876c1610ae0cf705b7825bc175e6bb50bd7af413660b0ca90637859542cca1e65063485acc15bab0c8de82fba254f71dd05859e85ef43cb60a8b05d5859ac2e7216f8da82c31bc3d9e3e315902794163e4afc04d282e981415ea) (ReplayFast.packedGroup 4 0xc9d044eaaa94177e087f12b8b07e3554b94290bb772a963f2e096f053787b3c19ee1fff0b37af29410ae0b6f1098a8493794b16b105ac8215c1b5e0baf05b7a84943ff20805060282154172a17af06b7ba2943f5e82796fc2b8294deb5e8a5ca14ac2942ede09a55f92b8103614b94290bb785c2d7c31e0a585d7a0c942c4a1ecf067bafc9610aed72504b79aed5ee4af125050287edbee4b0b6f1098af893ae4b16b105379aed412de17af759282bd416dec1250402b52e3d64b1faf4a14879bc2ede1ea505b7831bd824a08550b5785fb570518325ec9282014180a1ecf04b7829bc3ffe166f067b8215df24a94290bb785c2c1b5e213105b7a0763f24b1faf05b7a0ae3b24b1ecf04b782dbc19ee6bb5042ba8493e24b1fff056b82c3c16fe0cff5092c29bd824b16cf06b787e5d7c4b1e6f06d7a7b1415ea08f7631282ebd2852e0410bd785dbc3f1e0c9d7012718962d920baf7d12c31bd2d8a94291fda85d0c1a86165b0f2d8256c16b6088b054587a2c2f161f8b0be582cac3d560a1b0f4d830ec14961f4b045582eac17361e3b049582e2c6c1223f10bd785dbc2e16b4190b1287c54164a09250f5785fb5404a086f058eb8096179ac478d012eff143d9a0b3705acb8f137f8b08010654831bdf78a4cfd7ae287fc417e20d390f40831a43cea080d05d0822b45f19fbc58400831bc13921f896ce28c6d43d0209d90b9a87b04101a0a6d383178f162e9a0d630466b11e5db8a2d5d05579d2dccefd)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x86f61ccb07e338cbb4655092821fc199e1f1d406285ffb68cb1ff9040283014140a0855062a822543d2a0b950fd787c741a3a21310f3782dbc2ede0caf05579280c3f1e086f05ac9660c6c0285a57b52831bd70023a0f0afd85fec10f60d7b0f8387c9d674a63b10f2d8e3b59e0a0a8b0b5782eac15d60b650bea830558d4a1eaed9d2c32a418de710f1c07824ec3e76088b0bc5825ac19d60a2b6c02a5be42d5e0d0505b285f54781e0c1505b487abc2ed2e6a4c2d2c200418de81a538878e03dd6126d21069d87cec1516178b04d5828adb00a4f5b06a087b63034b0c6f31d88796c71dacf050545885bc17560aeb63527da963ec2bf396c0298ec4b46de6a586348214dda31c6a58429a0f630d4b) (ReplayFast.packedGroup 1 0xb67823dc135ecaa50f7687b3c10ae0cf7053785ebc12de0d6f0fff859bc175e1f9706d7a1a9538ca0af5555282c743f1e1e6f413282dbc172afa24c132c31bc16de))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 20 ||| neg 32 ||| neg 43 ||| neg 54 ||| neg 56 ||| neg 61 ||| neg 77 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 110 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 20 ||| neg 32 ||| neg 43 ||| neg 54 ||| neg 56 ||| neg 61 ||| neg 77 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 110) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 20 ||| neg 32 ||| neg 43 ||| neg 54 ||| neg 56 ||| neg 61 ||| neg 77 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 110)) (b20 : f 20 = false) (b32 : f 32 = true) (b43 : f 43 = true) (b54 : f 54 = true) (b56 : f 56 = true) (b61 : f 61 = true) (b77 : f 77 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b102 : f 102 = true) (b103 : f 103 = true) (b110 : f 110 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [40, 65, 87, 109, 113, 123, 155, 168, 193, 205, 207, 221] := by
    by_contra hno
    have : (pos 20 ||| neg 32 ||| neg 43 ||| neg 54 ||| neg 56 ||| neg 61 ||| neg 77 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 110).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 40 : Nat) ||| 2 ^ 65 ||| 2 ^ 87 ||| 2 ^ 109 ||| 2 ^ 113 ||| 2 ^ 123 ||| 2 ^ 155 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 205 ||| 2 ^ 207 ||| 2 ^ 221).testBit k = false
      have h40 : (2 ^ 40 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h109 : (2 ^ 109 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h123 : (2 ^ 123 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h205 : (2 ^ 205 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h221 : (2 ^ 221 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h40, h65, h87, h109, h113, h123, h155, h168, h193, h205, h207, h221]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 40/2=20 by decide, show 40%2=0 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 109/2=54 by decide, show 109%2=1 by decide] at ek; simp [b54] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 205/2=102 by decide, show 205%2=1 by decide] at ek; simp [b102] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 221/2=110 by decide, show 221%2=1 by decide] at ek; simp [b110] at ek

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
theorem Packed33Bank.L0Proof : Packed33Bank.R1.H1 := by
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
  have b20 : CertH5.Sinz.extAssign p w 20 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, true, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b54 : CertH5.Sinz.extAssign p w 54 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (54 : Nat) = CertH5.slot 53 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (53, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 53 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  have b102 : CertH5.Sinz.extAssign p w 102 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b110 : CertH5.Sinz.extAssign p w 110 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (110 : Nat) = CertH5.slot 45 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (45, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 45 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b20 b32 b43 b54 b56 b61 b77 b84 b96 b102 b103 b110


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x1e5c0e5d032e8697029761c5c045d042e801707e7707ce07fe86e741738073b06ce03fe86ff02ff780ff077f41bfa059c099d806707a741d380d3b86a702a74053a05fc1c9d83270127433f813fbe1f1c1b1d058e807f07bf60efc031d0e8e814702477037e008e878741c3835fb030e0d0e828702bf7808707074083a02fc081d800707fb41fd80fdb86fb073f417da0cfc03ed877b037b40bd833dbf04f6027e807b411f801fb0f76077681bb435d815db833b07df409da08ec00ed87db03db40ed836dbc06d83ada0d6d02b604b6c02d83cda066c1a6dc14d804da1c6d06360236c10d800da1fac0fadf07be03d686eb41758075b0ed606d6816b41358035b87ab03ab4055a1cac0cad81df012b436f816fbc1158015a1f2d01be0796c0e58365a032c1d2dc1a580a5a1d7d04960096c3c581c5a0d7c062dfc3458045a1c2d06160216c1058005a0fcd0de605e6e1dcc0dcd02e6827307b361acc057d04be0566f01660e66805f40998119b00660fa681d300d370ea606a6805343c981c9b03260d26829303137c08983cfa084d00260fc6c1f180f1a1b8d05c601c6e1d8c0d8d04c6806307a360e8c1a8d05460e46f064602468223401181e1b073e033e86c302c3701860d3e829f43a181a1b02860086878303837e060c1a0d05068083009f61c0c1c7d02068203000370ffa07fa81fd437e817eb01fa0efa837d017d7867d027d418fa01f41ef583bd01bd408f810fb801f02bd439ea0cf404f587ef023d401e83eebe0f7407750dba83ef01ef61bbc037505de01dee1dbc0dbd02de826f075d601bc1ebd02ba075ef04ba00ba81af43578157b015e073a819d069d70e5e013a832f4097838eb063a023a821d001d7f87ed03ed4376a0bb403b5816d026d43d6a0eb41ab5c1568056a0cb5025a045ac3e681e6a08bc1d35e0d340535049a804d078d60e3406350d1a051ae02341c35061a810d020d600340fd5005e0deaf82f500f543baa1f3c0f3d817506b5415aa02d41cd5c19a809aa08d5006a0faac1ea816aa03541d55e0d54055504aa8055079560e5406550d2a052ae02540c55022a8215001561f940f9503ca0dcafc17283b2a0d9504ca00cac3d281d2a06950d4a054ae02940495004a87c503c560714073d0d8a058af018a0e8a8145412283c2b070a030a8685008570e0a060a810541028002b0ff207f286f902f97c07c83bca0de502f200f2c1dc80dca1ae40ae5c05c839ca0ce502720472c01c83eca1b640b65e03641d6506b281590259601641e6507320332e0a640265063281190219600641fa507d203d2fe1ba403a50ed28369026960ea406a50d5282a907297065202528229401483e4b0792039286c902c9780c9074941a4a052409258049078943678167b838901894344a0a2402258709030940848104be00241fc507e281f106f1603c41dc506e281710271700e20f6283b143588158b01620e62833100cf7823107d141e8a07441b4582d1035140a88128b8051079141c8a06441a45874f034f41488388bf02220422801143f081f0b03c2029e82e1407083b0b836101614130a01841e85824f03a140d08350bc1508050a1c8506420242c1e080e0a1b040b05c06083a0a0d0502820482c0278020a1e040e05f03020502878f41808080b0402000287fe03fe703fc0dfc82fe407f03bf306fc02fc867e038f7807e07be41df206f81af982be00be439f019f3813e023e41ef207781b7982de00de43af01af3fe0578097900bc879e039e606781a79031e829e068f70e3c063c811e410f000f30fdc07dc81ee06ee782ee00ee43b720db801b983ae01ae435700573872e032e4097200b81f3983ce00ce43a70147be05380939009c878e018e61a380a39011c870e030e7021c041c808f400703fb307ec03ec86f602f6780f6077641bb21c3c05d9830f007641db00db386b602b6405b21cd80cd981360236401b03eb3f021e07ac82d6406b00ab304ac00ac879641cb00cb386960296404b21c5804598216001643f301f33c0f3037320b99041e02ccc133003321e980e99c0d3035320a99001e014cc3fb83e320f180719f0d8c07ee81f74163006330e8c028c86f74123002338786038640c321a180a19870603064103017bbc00303fd20fe901f40ef4c13d003d21ee80ee9c0dd035d20ae9017401eec39d019d204e808e9fc01d03bba0ddd02ee03b4c13b816d2096900b400eee1edc0e690d34829a009a61c680c6902340fd4f07d406d4826a403503d530754035486aa03b7701540e54832a40950115300540f9481b706b77c0e5036520b2902940494c02503c520e290314056ee1a280a290114870a00b760c28042904140014f0fe407e481f243790179301e40ee48172027270f64076481b243590159301640e64833201327e08c800c90fa483d201d261b480b4901a487520352702a404a4805243c901c9303240d2482920092787120312408920848004987e203e240f10371382e200e243b120d8805898262006243d101d13e06881a89054480a2072260c88048904440044e1f080f09038486c202c2603081d0906840284f048400848782439b80c130d04050480820702706040204820241fe00fe30df805f8877c037c7f817c067c403e21ef00ef181bc06bc415e202f01cf1c19e009e208f100780fb8c1ee00ee21b700b71e03701d7106b8825c005c61e700cdd0738026ee1a700a710138871c031c6087000710fd807d8f81ec02ec407621db005b1826c006c43d620eb006b1c3560156202b10e580658c0960116200b01f31e07301b310598834c014c609300e3103180d18e0a3002310e18830c010c6083000310fe807e8fc0fa037a203d10ee806e8c0ba013a201d10f680768e06d01ad1056880b4073460cd004d100680fa8f07a803a886d4416a006a30ea8046e83540254700a807288194434a018a302280428801407e47c372017221d9106c802c8c132003221e900e91c0d2001ba1c9106480248c112001221f100f11e1b100b1102888244004461e100e1103080508e1f5c02110e08830401046081000110ff007f0fe0be003e10ef083780178609e001e1077081b806b87057001708738419c009c3047007b081d806d8782d800d843ac20d6005618258005841eb80ebb83980698414c202601c6183180218436b800c3e1fa00b5d07d081e806e860ba003a10ed083680168704d000d087a841d400d430d50055080a80728780d70757401420f20072186c8034840a4012438048078841c421c200c218108035740ab80f83f0de005e080f043b801b8302e004e08070412b83d8383b001b0435820ac002c187300330401803e83c0e8036820b4101a00ea0c1a800a8201401e41c1c800c821a4105200120c3880188204401f81f07c003c082e0407001b0304c000c087a003a070340054080a043900190302400440802007c0781c002c0406021d000d018240004043c001c0381800280404021c00015d83000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x35c9840087e743e02088106818a4c45de13ec984478f3225d930dc906cd8216c1ae616f3069582e2c54913cc98400837243f3a3e4905408384412220b970be482b7452623cb1047582bac16920d73047982c2c1136179b05498254c3e4608a30b784f9261b9e2e49840087e7413020d0318e84a9261c5217a5068a489262ec60c929e24c5e0c1d192c498f8582c6c16920b7106b88368a60930b490f9485cc27f13080116b0826026f131f9d062e829741cba095d06ae8d8244fa231d106a482c2410021fe704c04862616f217849f44c396c2eb6095b0fad82f1c16ce2fc09944c7ffc16fe098d0b9f4b2263f3a0e3d04c18a3c271130dc91598838a261130939069c85d0c11a12f0984e685d326e130b0b044d8d2c415252b0985a188e84461320e104a94f426159608eb11d085ce24a130d73060d4e4261136099b06b985bcc1d160a8b14044d82610020dc9074087ec410e20c29051485ddc11ee2fb09204cb0c47c622809991882d2260130801066087d0416922a910b9849fc6127a1f9c9df8c5cc43e520e2899f8c324c1cfa089b06b9827aa6be30ca305498f244129929f186ad82d6c1c7521f18f68831027de3175b06204bbc616120d489b78c20043f3a1f35065082b741a9208eb1678c35cc3e1534f18fb885dc41b4538f18b90834e251e30a93046c8226c1ae6174a97b8c2ca410aa23e1065d4edc61146095295b8c256c17b5337184848392246e30e0907144f5c63eb6175a96b8c32ec17760b291cb8c22741ba20be898b8c372416720d3905b4823426ce31f9d064982a4c18fa0b63059c83b2c2ee60b9b1be8491c612e61f7306b9823cc1136179b10184bec6526209489bd8c254c16c60d329dd8c25a41a292bb184c0828241c5123b186b98366a7b630c1b070d835cc11e60d9b054d8254c16c60c929f58c39a42e712eb184c08242412e20e289d58c324c106609529958c26941af209f89e58c7e94168638b09a58c328c154616f09c58c7e742e720acb0765835cc2ee6089b06758ab427663176306994acc63f3a0e8b06c58f4c61ae608f3044d82bac55a1393184ec8236252633e3113e84c4c62ec609529098c238c19253e318f8582a2c1ae616f306cd8266c4061323186e4820642fd20e289618c3a2c17160d730b798226c10b62031864982a4c16c637d184698254a4fa31f9d0f858a6443f3a0a8b0b79838f413360a9292e8c20041ac21f6104c04c7463f3a09730579835cc2de6089b0f758ab4615260e3d056e48b462e4609529e68c23cc15d52cd186b9823cc11d60d9b070d8b98261a33c510be74834610020e6105b0826026ea30a190546823841a920a7511a8c322c19e609aa96a8c38fc2dfe0a5705ff85d3c19be09ff057b836fc1a6e2f9105774e94615ba0ca305494c9461ae6097304c04f1463ffa1f2e9628c7bb41d5134518546823846d223291053a4c14610f217569028c5ee410f208d697c8c2a344f213791847582b724f233f211b508b68467230c0b0685835cc2de608eb06cd8346c5cc12991856e8c6461ae608ea90c8cac4415353e91847182b725d231f2305494da46143208e1054682cc25523229104454ca461d56229184798382a79233891064d4b2461ae6089a9a48c226c49230d7304154e2462ee6096a9448c217419fa1f7d0ffa4fc463eb6173a9788c21741afa097d07594ec46113a0be89588c23cc1c3533119c2082ca246230b29065d836ec12b616db05e387d9c2f3a21118f8e85d4a7c230b93075d8281c3f8e0b67059485e741bd20c9d042a8d0462fa617529208c2e4c17b6083b04ad8336c19760967041382ca42ea60c9d0bce4cf8616ca175291f0c256c100d3de1864e85d4a5bc3085d04938319c187a29e18749835f41b2521e184ad85dea7dc3080106e4826041c521f210ff482cc265c3080106e4828441c2209309a70c32441c5124e1861e85b6410720abd0bec4838615d608f30bcd4bd8617260cbb05dd8259c6cc12b6184ad82f1a66c31f1d0461838327ac31f530ba94b5863f3a0d031b50495863f3a0d031f904a58610ba173d065e8364a7cc31fa5069c4b9866f8230609b30c2ca42ea63a6184c485d9417d1326184008d0041b913c61847987dca58c3080104b08ad0248c30b5b0f7d4e18612b60e5b06204c1863f3a27a1058188e846f430a8304a949e863f3a082306818ce861766095291d0c7e741606212096d0c20041b9238a104c08294412c20b311110830641c5136a18fce825cc3ee60af306b9823cc2de60c1b0bcd87bac6a4138a186e485d845842222107144fc863f3a0e8b06c582e2c1ae608f30b798306c15d6085b1a90cdf0412a60bb305418208c42430943056e4f886195a16fe9710c22741651362186e4830bc3d9e0e289510c24641a320b289110c7fa412a20b309610c3064162217309210c34ec2e76095b0fad8259c3f8e2fc1960085e726f830db305a18208a77830801067587bac2ee616f305b582bcc448209809ce0c7e742ec21711146089d0415ba08eb06b98302c19960c1b049885cc4122a0be50411838e4740128c18fce832ac1ae608eb17a0c260c15b937418bf8831024e8317610f6a829d25683176104c04cd0611d60ceb0f75835cc2ee616f30655839ac16d60af317204f9061ae60d6a9720c2004448209810b6a8353412820a749120c20042e6a082d0710831d2488308d9069c4e10612b60cba9420c2b74608309810f7585bcc15e52f818571822126f030c0105208363475021f5b0bad85cec18820ec904e485e8415120db110c0c2f6c12b60cbb1b40c2ea416512681874182b7275030b6716008920265030c010bad85cec18820d890764492063fb60ebb0fe38c20617620db10bce827a42f520b289380c399416513b0184ad8396a56030c2506228345246030c010bad85cec1d9209c906c48a40617e20c409880c5ee412712101875d8f8061b622e0186e882ca26c030b2905688310274031fb905ec4a8061ada0e5f0fbf833fc5803300105c94d00613020e290fb9823cc1b1530018439829cc2ea5) (ReplayFast.packedGroup 6 0x1ff905cc8398a40ab30d113c885f3a5f2b0dc904e28337c2f660d1495cac5bcc13353395869d85cec1176095b0fad85b6c144e09670fe38399c6c493e9584008372412e60e8b1d4accc1413012a9585d28254a652b0887064382a1c12b61f5b066d8289c12ce1fc705338d8927e2b0e0906d285c126e2b16f3042d8ec561b060952958acde8415b9331584008372458421f2904c083424189139158fce836f412b1311586058242c1ae60cf306cd85cac75f20d14950ac32343f9d32158bb982d2a442b08010fce8d7942e621f1104c08a05615e616f30f7589a027fcb080705038241c12b61f5b0b6d8289c12ce0c6706138d8926bcb1f9d0605835cc1d06379098f2c217415b628650b6d8280c18060d27061e4ab961802085d05c987c64153216f704b689fe416520cbb055d836ec12b60b5b0b6d834ec2df60bc7071d87d9c1d9208050bce85e243f46257898b2c38841301216584008260415c2366584b9835cc1be53a658745838a254cb17990ffc4c9961cb6175b04ad87d6c1a760ebb1b408272250cb0e5b0bad8fa2412b61f5b0fd382d9c69713ba584b687bda574b0a79073c822ba474b08010684838241302326104b982064524931a599e285d5a434b0801067585bac3dd61773067985bcc18560bcb05798260412f20d090b824e2963f3a16cf0f9b8223c165e092f06178373c105e0a45169282b72464b0b4905b8890925a4b3025040c8949611d630251492c35cc16e235189092c39e473313e2586678b89618f239989b12c217414da179d1a5c8c89618060a03061e4f09618c60c3c9612c5f3c684b088d0fe7490961a920b4904848b3e2604b0dc9047582bac1ae608f30f858362c71892bc58f7582b72678b0a79066748f1611d60aeb06b9823cc1836179b1be0891a2638b1f710b6a88be27d8b1f9d1382829d418ea093d1b824ab1610aa080707038256c19b62b39041d82ec2718b0e291918824241a9120c58bb4820b27e8b173504c04bd1610020a75063a8c2142daa33458b9a8c102468b080106e482864608a0d73060582c2c3e160cab1b4885cc414ea0c750f9087d04130232610579839a42de60a490f758c2142de1304586e487e7412e60e8b04758366c1c523af91b428382c1a1608f30b7983aac1a360a75063a8208c7d0b093d0bde82b726d0b080106e48da442e620c510734826043e821741053a88d44149128858b6a82602610b1f9d053a831d415aa3705859a82b724e0b1f9d0bfe837f415b933058628838a2460b0dc9047582bac3dd60d73047985bcc3e160d8b0579838a4646225d1048482922540b0c4f06ef8ac243edd3c0591d8832aa580b3c610bcd4d01610ba0b930ff18204c600b1753061e82d9c3eb609269bfcc259c2ea527f98b7b827c4139231f9123082cea7bf3096d05368203a6bf30b670ba987f1c7bd129f9853685f3a63f30c01042e87c6415321ff89b7cc5e742fda21109d7cc36cc67412af985048260265f3231105c948be614ea235105a44b3e616121f711930493e61a6a09809c7cc2ca413a20db0987ccea0412ea1f5b06434bde617a20db09bbcc201c1c0e090704ad8336c2db60cbb041d8309c61012579858e85d4a72f3096d1a3c8a6e413860d3b0f9d822ec4842095b066d85b6c12ce172707338eee268f309c3065d836ec12b616db05e382c9c3f4e1f670bce8eee6120634b895dcc39b412ea088705438256c19b60cbb0f9d8a6e613920ec904f88b1627d732ab9042a8b7a4130a1fa307494aae617261f250bfc85d4c3fc60e929a5cc2e4c1b26099304e985ccc2ea520b9854d8324a7e7309c91f888ea026e7316cf0fa285cbc6a712b3986008396c19763d398620826441651353984e7830044bb20d8106c4890e43da20acf075882f6c3fb6095b0fad832ec2e7608c904f88df6248731ed11acc89f641b620bdb04ad832ec6fb3270116b849f663e2a0e7916b88256c13b61f909eecc3aec3f763b1105944976671b20ace9cecc2ec417b6083b04ad8336c19760bbb04b38381c580234d90594839941d1239709a6cc2e4c3f5232589c6cc34bc68b22f59106cc39e44b313f59865182b725eb30c0105c982ec417b61fdb041d8256c3eb60cdb072d832ec12ce173b07038310458020bf1046483a2416521725192cc215412ca3c598bf685d4a58b30e8905944d1661802359916cc831041ab6175b164c82d6c3eb61f150f9885eec1d760b2907448ec425b330d9112cc4d666172225998fe78e6662f0608ce94ccc20442f9d31998736831b4167d3e99864685d5a5d330dc9060c87fa41c513a99842f834fc2fae0a8d16d04f266113a179c964cc396c2eb6095b0fad82f6c42013099921083b22413308011c7885ce25e330d030fce4dc66131a179e938cc30bc68313b198bad8fa243eb6089d1e8cc3aec5a330bed05944d4663e160b48928cc7eb42faa0974948cc238c19261fcd1f208226a5c330dad045a834b4118e0cc704ad82d6c178e0d6717e04d0667dd21fe7191883a2c17160d730b798226c10b60c93054987e741a0623e984698c4c27bd31f1d0bce4b7a617260e6504b282ca42ea60dbb10f4c5b6c3ecd3ee9840087e7445d20d010f80835743eba3ec89174c93a43f3a0d030ff38bda249d308010fce82c041102095d0bae8f3225ed308011498835241692386904b88de245852094312388260411420ca105908cfc416c62a6906b982b2c78d20b389534c226c152608d316244f1a62e960d9b046c891a6170609529c34ca2a459123da90f69827647262174b06b9828ac11360d25057c82a4a7b530dc90fce8bb244e520d73074585d2c159608eb062d838a411b20add11d085e941cd20d6905c187ce412a60c7d06994a2a67a522ec91394835cc4f920a831a1449ca61a56089b068a82a4c3f4a37d09e94c20043f3a1ed31a14835cc1636089b054982be41c7a0da3158487dc4585224711b388f0a6164209809614cd7245c91342986e487e741d160d9b13e4838a412a60c5d07348f2c24f930dc9074582b2c11d60e2911d085e947d61)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x32ed06494810e125e2e7d18be8373c7d06323107458362c1716239d06b9823cc2de6382d044d82bac10b631fc9f41c20041b921f9d0fff8bff41526089b064d82a6c13360d730bb9823cc2de6097307458212c139608eb06cd87f2c1656086b070d82a2c1af2382d0f7c8b73412a60de50472820942ee23fed07148260414120d491068897441a420a210474838cc1c3a33f1041189a041d192ffd845182a8c43fa0d7915fec272c1b960bcb06b9823cc19e6089b0bcd85bac63fb2eed04a9487f61b921f9d19be8324c1136099b06b985bcc1d1608eb06cd8316c15160add04a98290c763a08e5041282be41a660e2906b48392266fb17630fce8254c2f3608f305758fa4272fb179d14becad841975317d850289f74705a372c973eca4f4607a0dcf1d5e82a4c11360c9b04cd835cc2ee616f304b983a2c105608eb06cd8f3b43f160a8b19188f6f411ca092518564f6f63f3a39bd067187d8c562939bd84008ad54190a0ba506848254c130216d31c9e4eaf610020ae306498ad5411360c9b04cd823942dca0ba506b985dcc2de6097304158366c79da1f8b05458321412a60d09066982604727b2c9d04004a4f612f209cb06e582f2c1ae608f306798226c2f3616eb05498324c707a09530fb18c0f2707b17231fee8c0f62d9e174505674ff763f3a0ce306e782b724fbb0dc911ce8c8c475ba08f90fbc8209415260e29044d8266c1ae616f304e582a2c1af20e0907244eb7676ba38dd0fb18be74174a0d730415893762e120a849c6ec247c1af209cb05e5835cc19e6089b0b758bbb276bb295d06bc8272c1b960d7304798226c2f363b7105494a5761b922f9d06b9820ac1b360953045182a4c193617730fe582fe41ae20e2906d28382415c60a84982ec2e4c12ce08e719564be763e16089b05498324c19f20d05072448e761d160d8b05c5835cc11e616f3044d8372c10b60a930649835e411462f2c9d4eca3542e3a3e88994ec92047ae237ac9e4ec37b448212c9d84b883aa41c820b489c4ec7e741b160b8b047985bcc15d6085b138ec8b4415b93b1d8400837243f3a0c93044d8326c13360d730bb985bcc12e60e8b0475827ac3f960a8b0f7c85be415460d710bb882b741c5209810521828241cfa0d2106a44ffb610020dc90fce828cc18660b63068a82b74104a0aa307148b7342ee20981050483524144208e89776c7e7415260c93055182d8c15b932ed85518338c15b93ced86e483a2c10563f1507144e3b617260a0705b388ab410a93f6d857d82fec16f20b8493b6c20941c513b6d8b7c835c41c51336d8ba985d9410a93d6d99888201a5adb0e8b05c5835cc2de60c1b044d8216c756208229736c28cc12660c9310c88208a54db2e210bce4c9b615960d9b1fa64f1b64a1208229636c37241136390906b9835c474c9306d86b98302c16613fad847e83b0a5f5b0ac30ba94deb618020db1141a85b44188133ad86b28274410aa33b506d84d6b61d160b8b06b985bcc1136085b1f56c2a4c19261f23189849ab61a2a0c93051983192655b0eb30ba948ab6194a17529e56c20c47bb12cad844d8234c152524ad85b38f162715b1fa9042a4a2b6106637d09856c20ac1b361f051796c7d8c12a5372d85718c5d411360d7304158366c552a1f049696c3004172617ad146a831043de209c9069d890842fda095b058e8dfe2545b1fdb075d8e3e2445b0c010bad85cec18820bf104644e0b6114628cd12e682a4a405b0e350fda832ac1d560d7304798366c1c36095306a18208a5b9b0a9306fc89736193617730fe54a736180208610bd0836e27d9b08f30f6982cac1a2926cd8600836c4176216d104e88f4e2799b0c0106d882ec42f420bc106204a3361a8a08a3061287be27e9b095317a6c2d0c7cc1374d8600836341b620bb10f688264418813d4d8428834c25a9b0c010764827241512290094a6c2e4c15d217650764834ec12b609671d26c37b42ea52a4d870d8e63411e61763105c4b136177a0adc9a26c200411360a9b074d835cc11e60cf31bba4be3610020c1b070d8346c1ae608f30b79825cc1d160eab06858cdd2731b0c1b070d835cc11e60d9b054d8ba4412a5268d86cc82fe2751b1f9d1f3a8324c152608e3065182b7411d61eeb06b985bcc19560af316308bd126e1b0dc90fce8cfd42e7e179f05eb82fbc167e0b1f06a283a8c62ea089b064d82a6c1ae61773047983a2c1b361fcb0455825ac16560e29174c833c4104a0d1505fc82e9412a61eed0fa6834f41b0609d499fac5d5c151a2ef50ff785bbc7cea31749cfac21741d12178506c282bf41c252ef586a28bdd459ea3175064987c7c1ac60e890bc24b3d611360e9b06b9833cc12e608eb04d58b1847d892f7587518a5d26eeb097307458382c1356337584c08b1845d320c750f9082cc24aeb089b166882a6a52eb3e7505494c5d61c8a0ae306494f9d611360e9b06b9833cc12e608eb04d58b18461093c7590f082f6a58eb29611a3ac258c5bc12475865682f5a70eb3e110fad85cec1d9216e9057485e7410aa0c270b6d8241a676b0e07066d820ea7b6b0ae9042a4b6d61b920ea305498226c19360a9b06b985dcc11e60e8b04e587f2c16560e29174c8209419e232b1068a492d63e5e0d4505674a2d616b609c70ff6482d610ba0b751d9a85cf4187927358b7485e72766b085d04ba82df416e92335981a830027a6b1f2d059f4b4d648e231d09a9ac259c3ece095b0b6d834ec1b760b290f788267413912635842e82e4c13860d530bd485f6410723435855e8210a486b17cf17c885d5a506b0d9105d84c0d617821fc10bec4ff5617260cbb055d8256c16b6080705e387fec10aa179d055987d924bab0b930f78827241a76173b04ad87d6c12ce0a07192c4eb561cf208ce956ac396c2eb6095b0fad82f6c1d760bb105c882ca251ab0b930bad8fa243eb60b1d075d82d9c78b20b2895aac324c11360d7304e5820ac12f21f0492aac300464ca0c4105f8827241a760b3b04ad82d6c19760cfb0f7d83a9c16521779060282fb42fda) (ReplayFast.packedGroup 6 0x3ddb9f5982cda5bb7096705b387d9c12b61f5b0b6d82f6c2eb60dbb13664db6e1b920d15166d8254c174a086506bc8edb259b708a314668224c1c0a0d78946dcebac72b61f5306c185dbc6eb70c01042e82e4c17a20db105ed8256c1d0e178704b38f86a72b72bfd14a18996a62b708011c848352458da1771157c4996e1b920b93138d837dc142e0cb706b783a3c73e62c9b04a987f4c2ea62249044d82a6c13360d73047985bcc1d160b2b05458c8c44536269b068a820941c520ded0fb7823c466e1269b86e482394174a086513d548a6e1d460ded0fb74b26e3f3a0d9b0bcd835cc11e6089b05758fc6e15260c9305518fa424e370c01042e82e4c17a20db105ed8256c19760e870bc38259c5802321b1f0dc5d4c4c3617551a0d4986e172617530fba8d06a64370b930bf685f4c675a0b289a0dc7c7415860a0c9c0dc300410ba0899064c83a3c17a20db11e3a83ae277d717ed05944afae3f3a21eb04a98366c2f360d7304798226c15d62c4d0649487ae3f3a0a43041982b7457e60c929d75ca4c45a6a2d6b127587bdc3e6e3ff319d5493ae10020dc90fce8384412222c6b06b98226c15260aa315848d9c415ba3cb111844b5ae184a08a305498226c19360a9b06b985dcc11e60e8b04e587f2c16563f0b0ff38c1ac3ded2c6b85658366c12a60b430fd285ce260d70dc9191883454134a17a513d5c35e41c520d7104fc4ceae3f3a27191455831741546330b159882a4c2e863231044d82a6c1ae608f306cd82cac12a61fa5164483454716208250fa88e22251571fff15848a72c15260c9313c583a8c1ae60df30bc5834ac3f56176b05f58306c1046212b1e248fd2a425708010fce87ffc161a1f8304f687f145b96095305cd85e6c10b61773047985bcc2f560aeb05c582b746462087d17648e4f468460d710710839225b971fa505b1834545662323094e5c226c19360a9b15c5835cc2ee608f307458366c2fd60b2b070d8c8c412a608230fd282c341a2a1fc50fc14fd2e10021f9d138c8e92c12a60b9b0bcd87e6c2ee608f306798202c1d960aeb046582b7411b20c7d1b388288462e13a4b8fd28bbb416c61f63067582bac5662177304798c8c41d961f4b1c89891025f17179d1bc5c37b44221278b84758366c63f92b8b86e487e743ffe089b054d835cc11e61ff30ba582b2c11d60d9b062d821ac1c360add04a98208c3f4a0b63074685e0c1a6608d91e84882642ed208d09f85c20041b921fb10638827e276170a9312e6827e266171fff055182a4c11360a9b06b9823cc1b36086b070d8254c6f820e8307464982e104e3c0b066d87b444417083b06d84f02e178e082704ad8336c10760db105d88374456713ff392e889c625fe70df106f68cbe24fe7095b076387fb257e72c9104754cfce18023f391d4087d6c65020bc11cec4e7ce12ce0b670fb38256c3eb616db05ed85d6c1b760db11ba68b80245e70dc90fff837143f920829070c8be5251e70dc905e2835e241e70dc90fff8247414d21f69068a4edce66e60c8895b9c228c17f1337386e4831a477613d739d218373c63a60a93044d8326c1536099b06b985dcc11e616f304b987fcc1d16174b04e5820ac11d60d9b062d87f2c16560e1b05458bc6471663ab31f59835e47b661fe716d94f6ce2f7228c296d9c2004607a28c316e685dc45ed221b38490826027d67080106e487ec410e20e489d59c2f9459663ee3075b85d14156d2cb386bc8c8c43df221d29c59c8f4c72660c59179987f9c64612f338ff38200413022d3306e48e4241a92097111b84b4ce100209411299c5c241c9139338fce82b745c6617b9050a8858a5c6708010ff38c8c442c61f991724826945ed20b61068a825041c920a831c9882c141c1209531e5882d0c6f8208d10b7a834ca47a7080106e487ec410e20c71072485b945f0131d396b18eb4a43a709170ba28385a5da71f9d04758366c4e393ad3922987f9c607a1f37049787e746ea632310745835cc11360c93063e87d8c71393753840087e7442a60c7d05828a54c52621f9911748b92412820e4894a9c7e741c7a32a290a9c324c11360a9b06b9823cc1b360b2b1e2982e946fa13c53868a82b4c4c4609529229c20041b921f9d07518228c1546092f14a18db8c742639130fde831f47b622c311f188208c1926089b064d82a6c1d3628c306b985dcc11e60cf3042c8366c18b617eb059582fcc12a61fa5068a834cc104a1fc5057c87e0c16920e4906468223410e20d690570838041c513913840087e7415ba0ceb0bb982d2c1ab209211ae44e84e10021f9d0b7282f947dc623e306b98226c19260c7d056e833ac15d61773047982d2c1b160d590b808c8c247c7080106e483a2c1a9632310708824442e023d09052c4fb8e10023b6306e44db8e10020dc90fce8c90c12a60ba50fb18324c11360d730415831ac1ad608eb056e829f47ac633631db1c7ec418e216f899b1c5e342e120a2c9eb1c23e472852d638bdc8285415ca0de50f9b824bc44c5216384008226c13360d730b798352c15162b4304ac4898e10020dc90fce8bc8c11461723066987f9c607a32a306498226c1936099b06b985dcc2de6097307458272c105608eb0fc582a2c12f20add0442831641c1209811c9e838a2654708010fce831f4160a0add0475833ac1ae617730f8582d2c5c452f2397e18c0f410021f9d13118254c1b360b9b06b985dcc3e16089b05a58324c18fa0b051711c256412420d489311c7d8c1926089b06b98272c105609791ca14d08e10020dc904c082b841c220d110b86827d25f8729c304a98e70c3ec60c9304cd85bcc15162ac30482833e41c9139c3916187e7253871f9d05cd8c90c2ee628c305a58324c18fa0e589561c7e74468622c394618324c5dda0c7d06758c8541cb128c384008226c13360d730b798352c15160a5915a1c248411420d4891a1c7d8c1926089b06b9820ac7287170904424a50e2f961fcb06b985dcc11d60d9b064d8c7f274871f370ff38810a64871f9d06cd85e6c1ae608f3044d82bac1526))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb6504598a7326b5f085d05c985c0c11060eb898d7c300410ba0b93184787fc42fe2262f1c0782ca419760abb075d836ec12b60b5b0fad85b6c1a761f870bad87d9c1d9234cf05b28323c188217a1063083a741bda17530b8187c0c1219212f8fce85e6c11e60aeb1340498be1802085d186782ca419760abb075d826ec1b76095b05ad87d6c19b616db069d8201c3ef6175b04bd87d9c1d9208551a678873c11320c99055c82fd4197121cf86008217417260c4114e6821842f421703065c82b64194a2fac9a67cb5441d1e17b319408d93a619f3c4f16a883a3c2f6639b70fad87eec5c9e0ec9069d8256c19f609fb06d382de44c9e0c9d0b8e8e7d46c9d2e4f87448d93e691e096e9327c30041d920be9069d85f4470c13c4f95478e6dc3eb608fb06c38211c16ce0ae71b3b8300410ba0b93044e837b4491e1f750ba983a2415120ce904c482b0c1882090d07598356c19fa091305ad82e9a551f1f4f0bd98923c1d12098f1a47cb3d462e9248f876485cec3eb63cac9847c300410ba09c9069d82cec2e76095b05ad87d6c1cb60cbb05dd85dec1d0e178705238231c144e0da704b38239c2e8e0a0705948e03c601e0899064c83a3c10620cb89c07ca5341aca08ee9807c3004172608550be983a746cee17530fba8f5dc5aa217b3197b8262474c20df50be8834b418820d6305098290412de344d07228324a65ef0c01042e8213459ea317504b783a247bb20bf50be883acc18820d63060985c4c187a0b23041a82b327aef085d04188f2b415862f610486836e41d120eb30b7e8244a6cef085d05c985c0c110608ef0418826e278ef0e730f974b1de15ba0a430411491de3f3a0d4307218ac5260ef0a83056e481de736e0b29065d836ec12b616db05e387d9c2f3a22e705c94b6de1d8a1f2e9adbc7e9c6d6e33109cdbc30042eb6173b076482724151237409b5bc319c1cce1f5b0b6d87f1c1176179d0b7483b22696f0c01042e82e4c7c221f5b051d85cec14f609a706338b1d41d9209c9054485ba41d120ce9040485e743f820bc70be38256c16b60e7b0bbd8259c16f617530fec85b64506e0e9304c987cf412c5283785c982f8c16661f5906dc4bf5e1a260e929bebc35ec16f6095b05ad832ec16760c0705948f6d41d9125d785d48272273af249706ca85c54192a26d706ff83b141a1d26d785c98e65c3e9e1f0f0537824fc2ffe1f4506628ce5c54ae0b9105d882f6c2fb6083b04ad82d6c19b60e7b074385e1c144e0da704b382dec104e36f90bd687dd4153a17ed14cb8a24412252a579a2b87d245932350715b88b5c268af24810fad85d6c1476173b154b8fe5e18020db1141a83104101217a106644ce5e18da24810fad85d6c17da3c9d1a834e65e1d8a1ef694cbc2174172617530f8e8c17411860ac312704ea5e3eea080c954bc2f6c1076095b066d832ec104e2a6c924bc217417263d17180b8248c1a46170f0bff839cc12da2481074987d6c18cd3d17842e85f743fba0dff0687839cc12da24810fad85d6c2e760ec904e48f33417520bdb041d8256c19b60cbb041389cd41651301785c98b49c454e24e70ffb824fc17be0e731ed38ea047a763f390fad837c42e760c671e4e83b241b620ce90594832ec12b60bc70bce88b9e1bda0ccd0ba985ccc1d2524e79ab3839cc58021f0f06bf8259c16ce0c6d04ad87d6c7e720bdb069d85d6c5acf3ccd07644d59e64ce1f0f0537835fc18da3a811f9c87d6c1752175b0b9d895ec520d32679ed38ea043eb6175b0b9d8de9c13ee0baf1f9c83b241be23c9d1e664de9e774e257b0f7b4ee9e6b4e0ba91f9c82fb4141d3da78436825b4141d35a799538283c10da3c9d1bbc8ca741b6208550f7482ca47faa0ded16f44ca9e12da29069153c217413ba0bdd0fa78293c2dee0e7306368ea047e721f5b06f885cec793a34790764836c47a4f0ce905944b49e1802085d06268f01c604e0b810fc08277417ba1f4f0b7b839cc12da3a811f9c87d6c17520a3b04048e1d472f22ae49813cbf1c3ded202784da8330c18192fc7842e8db1c3dba0ddd049f839cc12da3a811bbc8fce43eb608550b9d83b2415d20ba91a3c82ca26d8f3f470537839cc12da3a811bbc8fce43eb608550bad85cec1d923ccd0574886027e8f0c011f238b00412ce0b670fb38256c3eb616db05ed85d6c1b760db105d88a0d4172236009f23cfe1c17220bb105ed85f6c12b60b5b073d8259c16f608a70bf682e4c4b0e17530b6c898d27f0f0c0111438c61c1b6228351ec3821545d7608069ec3c7ba4165227f3065d4961e17262ddb19f08c2ea630f0b9305ed820ec12b60cdb065d8259c1c0e336d059448a1e10ba0b9304e18354c5932350705ed8256c19760e870bc38329c16521f7519d6822741ba20a0d1fd6820326a0f0c0106d88a0d443e129079d408fce470ea1f5b05948ab542e760cbb07648c81e12b60bdb1e664f01e152a2ffb1edd829ba480f3a811f9c890443eb62835051d820225ff7217b05d68ea047a763a9d0fad828ec2e76094705638cbec43f61ff70fc68a3ea43f70c011f9c895ec1b52178104d782c94101132fb860082e04151e16f7045282c9410123f38947dc30041726257b04fb83294114a1753120885f8c163a0db1141a824b42f420c4092bdcfce41d920da915dd8f33242f70c0111dd825b4750237791e9d8fce43eb60da9051d824ec2e760c6707648aeec1b620bb1067485e84178217891f5c8202257770b930be989042477709f71eddc3294114a1fed07638271c12b60b5b065d85f6c7c012ebb84ad8396c197636009d5dc7fc418da3f38995dc366c2f360d730479832ac3ee625d1063a4a2ee57d60822985dcceb410aa2ac5070385b4419b6220a9d9dc258c1d252b3b9bd68ccee17b63841190d4f4ee12ce1f6704ad85b6c17b60bc706dd8c2024277080f0fd68283a5c77080106128228c1526089305fe82b8c1af228cd04fc823041b31383b8fce8fc6c607733db0fce480ee3ec60e0904498392419f208849dedc7e745dda33db85fe827f415b9) (ReplayFast.packedGroup 6 0x67e1840087e7415ba08eb0f75835cc2de60cab073582bcc4ba22c61377085ed41a42098104a09fb8457d62b090722835143dee175706c68e06c6e717ee1846985b4c3e996ee18fda87d543f9d76e1867782a7c18de0c1f053282c9461756ae1a13094b84a9c2082ea970c366c2f3642e186b9823cc19560c1b05759d3864e7e0822aa70c7e74fec20c750655826acae420d730679823ac1d365361056e5fd8610021f9d3db087cd42f7a572126b08a21414e97b618fce82b7411d60d7306558bd12a6c30a4305de8254c3e461712aeb0c36344c16179ca6b0c25cca5421f72aab0c360c3eaa1fb52bc095c82b2c309e3074f5a586189a38bf399087e74d9424ea10bd99098415ba5461047582bac1ae608f3060d82c6c1136179b0411986841b0617d6a130c7e741506093d071e829d4ce025720aa30c20041b921f9d056e823ac19d60aeb06b985dcc11e6178b06558306c1636089b06258362c2f360a75063a8208cc34208d306c185b4c3da62cad0b898e0fc102a0ce50fa0833041d520e2905e685f3410d20d8d047482144d00161a184a98afac10660d4506d185c4a9d431f9d06ff85ffc1a6e78212e5082b74dc4208eb057594a861ae608f3060d85e6c96415ca18741829fad9431f9d279082f0c14860bbd0bde831d4195609ab06b9833cc1b360e9b04a98234c1b061713053f53c86ae420b35063a55c8619560eab06b9823cc1b360e1b2590cebe410457321aaa0960843e9e0dff0bff834dcf2423af90bcd823cc3ee67220a290c390413017921bc1087e749c420c5d37108208c18360d7304b9897447afd6e21958488dfa9c431f9d053f83a0c2f060add0f7585bcc15e625d122105c8864ba21f0f0636908861b1a7c2192408fce43eb60df10bad85cec793a2d66a210c363473ad782186c1829fab04308010fce85eccbb820c5d3ee09cf042f7a0bbd06498326c1d3617730679822ac13561fb506c182d041ba973c184118386c11e60a9b10985f7067b6228baaee0c7e74da8253410bc98b9b45ada49c13ce0c2b7457d63c6d04755270610021f9d13f8838f413060d3d05498226c19360a9b074d835cc2ee608f30679825cc2e160d4b04e5831ac1ad61fcb071582cac1c3609ab12e885e34104637c10fda838cc10660d2104c08256412820c2d3ba08edcc17f22b54bba0c3724f6822b55044489db2f6830dc906bc832241bf20bc9069254d063f3a09531656835cc11d63076b6a0c7e741b363d310bcd55506182a0ce504f28dcfc69fe0d450722905042ead514192408fc441d914141840087e7498820b41049e885fc19560aab0755835cc2ee608f304758366c11560e1b056e8375410460d83121f53106ab020e8306c19ae04af020823060d8286c1c360d730bb9823cc1b36171b054d8254c1b460b630b8955e063f3a17bd052187ed4780a0952b5c0c7e74425e0add04a9823ac1ae60c1b058d8226c10460da32980556063f3a37ff20c08390c405a0e35054187ed415ba319106555060610021f9d06c698c0418ba0a83071e8260cce022b7f05009120412a60b9b0fcd85dcc19e6080b05a583b2c103608cb06ac950043e8544818419838cc2e261ef7044d831b41ae624810635835ac3eb6178d0b9d830b418120ec8b380c32ac13560d7306798366c1d3609532980c20cc2e2563018fce9c4043f6a0cab04d5835cc19e608eb06cd83a6c15ba0bbd05218df442e257101840087e741a4217bd056e823ac19d60aeb06b985dcc11e60ccb065582fac5b7e080b05a583b2c10361f4b0720835041ab2600111e29500611b2093918448214410d2680186d882f6c12b60cbb168c5800619b21f4305ec85e4c3f0537ff8fce8208c18360a1b070d835cc2ee608f304758366c2e360eab054d87ed455fe0add043e85c4c11a60da2957fc7e7415060e3d04a985d8c2e2534ff8fa7837fc2ffe0d370f87831b41b1a33f31d5d83a7c188a0a1e95bfc85fc7afe0d3691bfca5fc15dd3d7f853f85e0c1b1a249692bfc390c1a8624be94bfc36341bda375a90bfc20043f3a0d4516df835cc12e60c6b06b5823ac13d609810bc6834841c4209210fda8eefc127a1f9d056e89efe11c60e7c9ddfc7e74477e0bbd051648efe3f3a093d056e4b6fe10021f9d06f987cac18360b1b044d8338410460d210fda824f41baa0d8306d185c4c10660bbd125fc84bc12a538bf85188be445dde333f1bef87bdc6e7f0b450f9749cfe3f3a0a751f42831d2667f0dc90bd983054122a3af90f878366c2f36085b195d823841ae608f30b798bfbc18161f0b0fb982e2c60923ee09a1fc2b74487f0a4304a94e0fe3f3a0a75063a837542f7a29910f954df7e4abe1f0f16f785d846bbe0d7307458ba6463bd35df86558306c595a2741145d4c77e3f3a08eb146f829d41d5609ab0479833cc1c360e9b04118324c1526083305de8bb4a51bf08010fce89fc43e820add0b988382c1a1608f30b7983aac1a360c750bde8208a4abf080106e487e74143208e117f78be341046329f16cf835cc12e6092b04758366c608a098105e48ce7c127a36f1056e831d414860eab04a9831947d99339f84008d1441642375096cfc20041b920c0b0f85832ac723e0b310b9882d2418ea0b690f9087ca464c1329f8fce8bc7c14ea0c75049e85ef46de22c1f110a835cc3e560dd4978fc32ac1d5609ab06b9823cc19e6097318228382c191633150b984e47e1b9217f3060587c2c1a560cab0b9882d241a2a0a7506ec87ca419ea0e90960fc20043f3a097304758260415ba0d09049e8dd425fdf3009053a832ac1d560d7304798c1141c162c2096f7c7e74689a2f8d05498208c11a60e3d15f54fbbe48ee08229777c217418da0bed11b7820f42ffe0cef0bd98c3bc16520d65124783a2466dd30ef865d83aec12b61f5b069d827242fe2328119b7cd23c153d236f98d78323c52de39b70fad87f1c7931296f860082e4c16523265065d82aec1d760dbb04ad82d6c3eb616db069d82f1c3ef61f670764827242f3a17f106f683104699e08610bd08d6bc2ea6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb4f07398b0043e9e0d67057182d6c131e0dfb05c2598a6a0526c0907398b00412ce0b670fb38256c3eb616db069d836ec13920ec93814960a4af120e9ea214cb53413e20b28ac14c2b8c11c67d8922185c0a6f6e23280a814c7ffca7920e2f0739839b418da0dbf06bf91f24af124af0a3e4c7e74177a087d2b9087ed43eaa0a7ea9e4c2c4c15c608e30fff910c41c5e2c01073682e7412ce0d6705b38256c16b61f5b05ed837ec2eb616cf125a87f9cf5921f8511169cb2416b2205506675eb2618020d8907448d4d4188172c9860087e14445a1fa106d885d5ab993172f2da4828bcee920dc90fce87ffc16da176d0fb68265c16fe0e6d0636825b42e7e0e7f2aa493d2666823e90bba4c7ffc1c5e0e6d04b6902242f9d5b4985178323cfe126c090fce9522415ba08eb06b98306c104608332ca4555262dfe408906df51526163e089f34e85652617265f890764834ec2e76095b0fad832ec19f609fb04b38239c140e74893e248254c3ea617530b679a12412ca0b29064e9f1c2f893089f342482ca41cca17bf0bc2821542f060b79059285ebad0930b930bf685d4c12ca1785042a85c9416f15f89acc499e2415c616ff2bc4d6dc414fd6789a578830bc12a644310fa98360ccb126d89075d87d6cfb1316cf1180892d2db130c010b8f83a241b127370b2c4c5d6c3eb664890b8f5662613920d3b0b9d8256c3eb60e5b065d8259c140e748925789722418020953221882e0c2d9e24b5046783a241b120b2505948975418815c89844f83a2469b20b28ba44c2b8c3e5d5489847187cbac9130b93075d8281c16ce175307448259416520da9042a50226176a69d0bf84c37243f3a1fff05899a3c484120b6d0bb687db411da099705bf87e4c2e7e590904de82ef410fa51f1041183b2418360c0906b9835ac105959098fce82b7411d60aeb19a0835cc11e60e7f0665832ac17560beb0fa5998c47782081f2b588336411b237810f6c8e704106d4209aa7895024b6e21fceb604c7ffc1c5d4c098bf882fc412c55409860087e7495e209bd05de821f49a6208232b9087d6c3fb60ebb05038371cede251f104e483b24ebe253f1062083624163e091726f854fc614821ef1059483a24163e091717c6537c658c20c74baf8c300484e20c010bd082a241b120b29056b826a4156151f1842e834ec1176095b0b6d8289c1cce6530bb78c21741cb60adb04ad85b6c3f4e0d27329852bc63f3a0add0475833ac1ae61773060d87c6c1046083306f1553c63f3a0af326b085bcc177a2bc4b478c7ffcc36255b10fad83aec140e0dc705b382b9ca8e209c907649c9c41b2e5370bdb8c3a249d615b718f718ec52d6e30c0105c497ac2e6e34eb1062054dc610020c0129389a9c4c2e249710620829043de2098105949358415d216e93e38525c63ffe0d8939388327ac2e31f9d2f388278c15b95e718400830043dd616f305798260414820c4105448da02d4e31fff05bf9c9c6131a75b0a938c300418424271b43883102f8e30b930621820cc1d663d6104a9551c611764fb10b6d8300c1cce0992b438c2e4c13920ec90bf887bc416520ae9042a9bec62fa61feca7d8c21741a7608bb04ad85b6c144e0e67061e8280c132573b18fce8366c2f360d7304798306c15d62c4d04115d6c6672a5d30aad8c21741cb60adb04ad85b6c3f4e0d2719128264aa3630b8d1d40586c618ce4d3106018264abd630c4104c493ac63de20b28bb58c7c4415e956b1840092ac414ea0e4106a082bd485614ab1840087d0415820cd52158c7e0c3f8a0bd8ae58c20042ec20c75053a87bd43e820930a258c21141d8a1f450662902c43e5e443105718227a81631f9d05de8208c18360e1b06b9823cc1b360a9b2cb08338c16c60a93044f8edc42ddd6331847185d8cc3a17d3185c483102ba6309c905d48f8429a63085d04938319cca630c3d04c987cf41d255931842e822d41a3a097506ba85e74117a0bc7061e8256c144d4e31855a83102ec630d1d2118558c618c20c40b318c298c3fe20e9304e48399c2db608bab918c3a1419ca0c84b118c256c1a7542319cbe8347461320b8904c48b4b41651543184708286414914431b0e885e4c93a15831abe8987444492089b054d835cc11e60d6b070d8208c1c660833061655f463f3a0c5d3ee08360c11a616d305498326c15360e9b0bb9823cc19e608ab04b58386c13560b4d0411837542f7a1fb4b4e8c273ce3a149d1bce087e72e3a31fe728e8c2f3cfda161d1b6a094d0283a3179b04a95fb465e3208010fce9a5843e5e17b3357099d441b360b9b0bcd835cc2ee608f30655839ac18360b1b044d82dac3ee60aeb04119584410021f9d062e9e5442f7a0bbd0fda85c4c168208d306d18293413020e21051659d463f3a6511062e995443f3a755105de8290c12a608d30b898226c1ae609732aa85d5469ac25551963085d5acaa3795106479fe42f2a3080106e487e741a8a7dc11656891c4b0421ed30bc98234c17060d731cc682a4c1d1609cb04158208c19360e9b0bde87ef4177a177306798252c3f9609ab0fda82d0413020d9907108a33456e60d79067882a141b4a0e28bfc8c20043f3a49912f888338c1c8a7dc11656891c4192658210bc9835cc1d36398d04e5820ac19e6082304bc826ac2f7a1fbd064287ed41c420b4104c05264610022d6104a195c8410460c1b050d8386c1ae61773047985d2c159609eb0bf585c6c1536749105c18254c16c60b350fda839f4168221b2ba48c7e7411b2709104698368c3f06326d053e95582e1231f9d0b8982a4c18fa0ce5069c57c46d6220a4304a987d4c17060d8d3b70834bc6eb60cceb588d5c849ac20823060d835cc13d60b35040087ed416820981049089efaca2308010fce90844ae424d6104118306c14360e1b06b985dcc11e608eb04b582a6cac230add049e838f43f6a1713069087b34130209410ba6820ba842308010fce8310c105e67e1056a82a0c1c7a09533380820cc3f6a171306908226c19360d730bb9825cc12d6098104a082bb43e99) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x317507148326c2dda1773047a825ac3e994e05856b832342e3d560599f99c0a419764be904ad8df5c96f20c39040382f1c10aa179d07528b7a415da081d0fa997fe4b4320d730f95839acced20c8d05df91de413aa1f2d0fa657fe693f22beab7fcc7cbca6f25579178c8223cc3f27029065d826ec97d2095b066d92de4100e0bc704bd85b6410aa179d3af483a945bd2081d0fa99c7e493f31f2d15025c7e6104625092d0c587e610021f9d32bc85ba419d238753f3c8256c1d0e17870fba828341886082326b08306c1c360d730479823ac13d60a9b056e9a3e419c670f906499fae4130168f98f8f87cb4549970f98671831641cf960f9860085fc418820c610466825d29ef30c01042e8310418c26eb8a3bcc2efc1d4617eeadbcc39142d9d6b798bd987cba96f30e8905328bdc2a6f308010fce8295412aa0ddf04f783a8c3e5a7818aabcd86e4ffd16579860082ca419760abb04ad82d6c18760e3b0404836042f117e7987639d1e2bcf30cdf062f85ecc3e5a6818ab3cc37241b8a0bc5066f8387c2f660ae304118221449220c1aa13cc3594f8f37479042a571e610fe17830fd7531e61bda4468ba3cdbec41725547986498c5d41ac60e1f0bc183a24155e0b252154541e6a33223350bc8501e612524fb8bfdcc2cc48a420d30b7dcc7e8c2ea54fb98fd49b6e2ef7308bd06c955ee61a8a6218b3dcc20041b9208710bbb82bdc10020dc90fd8829c43f6e0ab706a2960c2db735539315c9b02493720bed22dcda6e41b7e172d06bf5a6e6195a3d34a4dcdb5a410aa56b912eb586e62dfe1f2d073f5fae614ae1f2d074b5bae61aea0975045e830d2ad73098d39b459ae61a760ec8a35cc2f5418797ab985ff825fc135a0ebea55cc337c18be09ad0bcf58ae6f9726c08a15cc7dd412197cb9860082e4cb9d2573906c087bc413920d3b0b9d822ec12b61f5b0b6d8376c1d0e178704b38281c1cce0855211c8f162ae730b93232c9ff642fda6338ad9cc263417ad6b39940a87e7296730da504425cce6131653398bb98202ac6730b930ba99d36416ce68d90fad8ca02ea73172d0feb554e6a7326c09249c821e4b2735ce9349cc36342ead493986009c0e41b021ef104e4834ec2e7608bb04ad87d6c2db60ddb074385e1c12ce0a07073382154e6d24839211cc217417264a5905f182acc19660b6504c982df43eea0d8d06188243290733c5905c95c0e617265ce9232c9e764ffb30d53252c82f8cd3525e69042a827c412ca0b6504e4834ec1676095b05ad839ec19f60c7b05bd87bec114e16d90bbc85ea4a3322a64bcecd8d64d6b2088f061787f9c165e41d8b0ecc26341d7d41d986009f3646502081306c487d6c18820a072ad88215414ca0d8d178c87cdc199e0dcf0f67890d2f9b368d90bf69d362d9b3098d0fdb5336653c2085cba6cc2e4c98b2175306f88259cc46209c8b46cc2e4c13e209c9069d82cec12b60b5b067d8259c3df617790ba987e8c1809475986008310453e21788b5acc2e4c1d920d3b04ad975a2c6b30c01042e8270c187a0a2707138249c1a4e095b05ad87d6c2db60d3b059387e9c174e0ebb056d827241d92727135b8831041b120d132bb45196610ba16dd252c85fb4a0b14a5985c99bea43e666d69042a509663ee64d6104798350c83a14c59842e82e4c2ea6505904b382d9c2dba095b0fad82a9c68e95059860082e4c2ea6096706b382d9c12b60b5b0fad834ec174e175b1940934c41d927d31068954e66175209c9069d82cec2e76095b05ad87d6c1cf6096705bd8229c140e0855044793a64d8115199842e82e4c138608390bec82f4c68694e99b9b483434c53217b90fdc82e4c2fda175305b285b64f63208aeb14cd8c64e9320c83264c85e0c18fd4c99b68c821bae9330b93304c99c642fda17530bdf82d942db27b190bc185ebac1330b930bf685d4c10be0b650b6c9ec642f060aaeb38cc7cdc811248e8bd8cc2174138617ed0bd49b464686a17d8b18cc7b7c1906178307579b466172617ed0bd485d4c10720b650b6c5e46611360a9b074d835cc11e60cf304b9823ac14960b2b070d826ac131a22f3041185e7c58c2273ead0cc7e7411d60d9b062d8dec415b9621985498324c154665a8ae0cc226c15360d73047983a2c16562e99068a5e06615263c910ba65a0661b9209c505e28317c3dde0ea31d855ffa61b920b6d0fb6839fc103e0ea305498f24416997be98480960c2b7d369d135f4c3a0c1a7d4be985c9832ec1b76095b0b6d82f1c3ece179d0f8e8d042ebd30c0105c98e1d416520cbb055d836ec12b60b5b0b6d8201c178e1f7b0ffd87e1c3ece08550bce87c742ea61f533bb49c3a4496a230112aa831842f4274e8be74c7ea4b9d36d69042a9cda44bad74e9842e825d41aea08bd061e8cd8412fa7b68a474c26342f9d70e98722835148a92230105f75fda61482370cafb4c306c1ae60d9b1d8a5dda6fb824430abb4c240c132567698fab85e0c2fad7b6986008362410c20eb90fb25cda617260d3b12108256c15665d6984b38f162dad30a070fad85cec4bad5569860087ea47c2235b70fad828ec2e766a6904e498ea41b0220770404579a617520bed04e482cec11760b5b0b6d83a9c1cce3b3ab534c300410ba0b930bad85cec134e0c6726988310413920e930b6e8374c98114469a03487d6c2e7639b7076482ba410aa28b50603501a617260a0705b38cdb2df5351f112eb53ea6113a098d0bce82f1c3f8e095b0fad85e1c2e760a0d067483b22c75309c90bfc83a4c3f4e095b26d4c396c19762d4d0594596a61ac644b139d8834bce95169a986008201c180e0a0704ad82d6c3eb60e5b065d83a9c2e760c6704e483b241d264c09062082a24165209f106f88258a85530ec9069d8256c19f609fb10c45d2a61b921f9d0fff97324112a172f3294835b416da176d0fb68265c129e0b7f1500839cc12ce0b670fb385bfc12b61f5b0b6d82b8c1a760dbb044f9d4a41cda0c6d0b9f93d241cfd752984e49c0a41d91652985178300410ba1fff3314822641532) (ReplayFast.packedGroup 6 0xcbaa0dad8ad41ae97eb5861e87f549c616eb586008c794ed6b09e10bf083102cd6b085d315a986c41b260d7505ba833f41d7a0c3cb15acc89410b942b58fce8324c152608e31fac532d610ba0b93040987f8c187a0ba30ba9562d611e22532b45ac7bdc148a16ceb85acd244e46150b58fb882602c16b0a19106883522fe6b0b8d1bbc57cd66b6e3e110fad85d6c1476173b0bd3827241d922077241a8300417265569209a826245a9a0e890b74820242f3a0bc10be382d6c2ff6613506a98374c99b20d12b09acd2dc15494135a5f482ca2fc6b6d45336a834347c221f5b0bad828ec2e760afb05fd827241d9276d50bd9910d4c86a39b70594832ec12b6080725f482152c86b65d5341a510d6e3aa78358546832341a7d6835a81a920d610aa38751eb6540d64af645b935ea85e3c197e0adf075f87edc112e4be905949d4a410d24bc4b5eac2a34186e0e3704eb87b9c1cae0b5725f482ca4ea522d4d0bbc8cfd2cbab087938ea9a7544af61756b4eac21546ef21756b8eac2ba416520cbb04ad82f6c799a6ed585eb822342fad76d586df8223414fd66d58f9791b562f66706506269d354c5aa0d8f326a85e7ac5ab088f204a9335489aa087927ca53356195a0adeba6ac393c2e7e64d586569025289ab0c01254a9de5416520cbb055d83aec13760dbb04ad82d6c3eb60cdb0b6d8276c1a760d7b040387c9c3ef61f870bad825ec170e1f6704e483b243fe217f13a4a9325465020c410bd0831843eea0cad0fdb8225c1a7e0bef058f82b8cf8aa0b152bb292954f8420c0d1fea85e4411725198a52ac2e4c1b1a425505b28e93284ab16d9283c5f15610aa17c525f48363417ae21cf05b789584134a2e992e0c834543e26172b045182a8c19e62b09048d8208a9f2b4221123a5de56736e1f5b263c85f14162a1f9d3a4a93254c12a38ed0fe9832b43f6e0d3f2fb48208c1d060d8315848254c4afe0b6f06cd82e6c2f3673b11097835cc2ee608f30bde8f2b41a560b6b0fb5829ac181220f30bc6838b2952b0d4507229525416524c79304a82c94195a0beea64ac32b41d7d74958656832faa92b0cbb075d8256c3eb60d3b04e487fc42fe232810b7758256195a4564a04adc594ceca08010fce9ab948a2a0a55072a8267c2fbe1fdf0fda832ac13560d7306798366c1d360a93064995454515a5720aa8ac21e4844209d6a28adbf941a2e09b705af9845410f242210b6b584561802085f380a82ca419760abb075d826ec12b60b5b0fad8336c1a761f870bad82e1c13920ec90fba85fc418120c41194085e8418c20e1f2b3c8c5d41886791906065c056736e4c790fad82c547c2279192a3c5bf96185e0b932b7287fc413920d3b0b9d8256c3eb60cbb0bbd83a1c2f0e0da704b38239c7c220b2906f683a7498f21f750ba98a534164a0d8d0400837247aee20512044971e43f62087105389efa2adcb5ae5040090224120267b8ad72d088460a16ae58bcf832fc15be1fb70b9f9839417de64e50bdc821e416de297f05eb59396c4320a9b04798386c10460d3f35f48360c57d560e58ff8827241a76095b065d82ca4caca4c78abb2c5e0c1b5d67658ff2835141c8a1ecf2cb282b7c3f6e70e905f782c7c3eb60ebb050382ca41cca085532b2c2c948acb0daf0bc1834fab2cb0dcf0f9b830bc811171658fce8237418460a2306298294c1ca60857047b82d7410a60ebf0b898226c15360e9b06b9823cc19e60973074587fac1c160e1b04d59119484420e36a232c21e45b42344d0411972c43e857065840087e743e6e69a5046e8337418460a2307118215c1d7e097f3d5c85c4c11360c9b074d835cc2ee60cf304b9825ac13560c7f0faa85d343f6a0a75069082504130169a5b2628223cf04a17b90fdc821e41bca0dcf0be7916e4f94a1fd705d787dbc1b1a2c99159d8dd6a954b0a9306498e0ec114642a58bb188c22f94b69392192572961d460a93044d8326c1d360d730bb9833cc12e609cb0415823ac3f960bf304d582fe413f20d79259282004610a0ae306a082604b64b0e21049082a12964b0801070085c0419c23084a192cf8443eb6175b051d85cec13920ec907389c494c24a1ee7060b91094142d7125a6d48c81c2ead6125840087e7410120a413a1283a8c1526089b064d83a6c1ae617730679825cc12961fcb04d58260417f20d99059e85cd43f697425865785d5c1cde4425959d8901af04b08010fce93b148b7263c5052a839542fbe1fdf056f87ed4195609ab06b9833cc1b360e9b054988fa419254bc596a685de4fed20808b1e2c37243f3a61c538e882db42eda1f6d04cb85dfc1cfe17bf19a087d546be20add059a8a462c38b0cbf0b9f834fcb7d26ec586c19dda29d8b0d1704cf82d7c2f3e4ab9062f8ea342dae0d8d1f08945047e721f5b073885d6c2e7668191e668adc49b5164c58ff2835141c8a088f286287bbcfe8a0e1ea862d9d14103e089f3fa2c8c043eb60ebb05038371c868a0b28b3a2c373cfa8a1f5b075d8281c1b8e0b2922dc91524868b0e653e3c5f5168b7271d138745b516176a1f373f225d516171a51b11f9c945043eb6175b0b9d8f3344af60bdb1c3a8cc42828b633106495f9163f3a578506118288c1c460bff0bd99f114131a3e110fad85d6c2e760c873122c2724c1f20ec8be22c25fc1802098d1f0887d6c3e5a175b0b9d82c1c190e171304e483b2411360c0927bc835cc10420d6b04ba828d41459578584c68f8443eb6175b0b9d82c1c190e092704e483b241ce260f90600821749ef20a4105e087f0417e20821125a8ecd4416a09753b18830f4146a5e79051e9aa1460a2668535bc9bfe2cd0b7a850bd994a12f50b0a7f0646834dad50b5d611cec82274caf1528585c994de4aaf22f19044795814caf208690b748e1d4bac217c53f3c8256c1d0e09670fba93ea49c0a7305358282a5c2fde17d7318287cb45b6a1f5317d685dbad60b0c8d0f7399412e60b0bbf064687f5ac60b65050bf791de42fae1f2d05499706464862a94b282c3724191a0cd70f968d6b41d46))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x80106e482cc42e621f1106488ea52813b0b95074a97474b63a3e24a78ec298441a24d750f7b59c761b9222211a7085cc2b63b0dc904c68c794af6a1ef710688888477e20b48ae8ed1fd42eae4d1d994a9bad4936a1f5b228ec3aec8e99791d85c692432b23b0e5b0bad82b6c12b61f5b0b6d82f1c3f4e0b670693826346c49761d85da96872ac3b1fff06c78267ce43a095ead0ec373c111e6c09390ec30bcc839521db306988761cb6175b04ad87d6c178e0ebb29065d0761a760dbb336659076f15a0bb90bdc87ee410f20a15070a82b941bca1fe5182887cdc116e1ecf040b8273c145e172f06978323c179e08cf066785c64ef5a0a613f36836542e2a54ed0f7b83b143e8a0cc50f9785b3c159e784d192183a0cb9da4eed0fda87d54eb9a082ea776c20043f3a0b35069082b74bd9a08eb04a0835041ae617cb044d8adcc5e5a0c92ae76c200418da082f0faa91e32a9db1f9d05c99db344ba21f2f05b987dcc15e66939046285dcc11e616f31cf982f442d9e0a5b0bcd87bac1b620bdb04ad85c1c1d0e17870fba8d06c2ea61f5304a989a04180209bd0b718290c1a66081d0bf697584101a2d7105d6831841b697e6d85c9971b4ed9a1f2f349c839cc73e60bd136e68d41c17b6095b074385e1c3eea341b159d85d4ab8db1f9d0f7b83a0c9f5a1f2f3c269f734105e1f550fda82cd415ba08eb0575835cc11e6089b0bcd8fab29f5b0b1328565deb6835a0a3d046a829d4195609ab30e6835cc19e61f2f04b983a2c19160e7329568352416927b4d26a6820bc159e086d05628298c5bc21f5b349c981d2835b5cad0655826acc39a0d73067987cbc12e60e8b0645839cca55a0d493ca682d22a55b1ef70762942b4db9a660cae56c20043f3a0a75063a83354166a3345056e5e2b63e6e5bcd0530982b41d0640aca856da4e473ad60ad8f6791a32815b1ecf3f2697a344ba21757045b8205c139e0a2f0b97834bc191e0bcf0f7b85c64f25a6c2d0422884942f0669391ceb8e7cc16262c0128e85e4b610021f9d04d985ecc75f21f2f05cd85e6c12da0ec50bb9823cc16d60a6b057582b74137a0b350fda87d5419aa082f0bc697b349cea0e213b3a5b0b61002402d04c0833543f6a2125059a910c43e5e0ec533e685e0cd2722d26a016c20041a421fb50faa960843e5e0ec533e6c5e0cd2723ad5127356f3610021ecf2f4691a3414ea0c75066a8fd12fb9b0c6d23669fc32db9b0d8d05e896332eb9b0d8d194e9973617da3c9ca2e6cde2cbac179cd86c68fce417523c9d06d8837445fe561cda34687f94f0997ecd87419bb12bd9b080106708d994130176cd92e883a0cb71966cd86369e4328d9b2c0104b382d9c3ece095b0fad85b6c17b60d3b06dd82724191e0df1367a82ca41ade09d106ce836c2b19b0e5b06ad85d6c12b60b5b0fad82f6c3f0e0ebb06c3826c43eea0b911a0d937d28e9b1fc729065ed363eaa0a750655826ac1ae60cf304b983a2c1916454caea6c352416924d4d8400837241ae2177115d851536929a0d48bca6c20041b920b0917585253610020dc905a482dc4638a2bb0bf26c200410f25e8d1630929348d1a584d053a831d419aa1f2104c052936122a3af906cd8216c1ae616f30605832ac17161731063a832443e223ee0bc26d0a343f39584db3c68ba641d1642e106c554136122a3af906cd85e6c1ae608f3060587dcc58c20b30b3c6d3c341661478dac46834843f695b8d8fce825cc3ee60af306b9823cc2de6089b0bcd87bac1926788d056e556368b1a658d8541909628b1b25d128c65e6361956572106b99263611d60d9b123b5463610020a75063a87b5449f15e8d86c187dccd6724d6104798290c83a1468d8fce832acae420d7304758366ca51b0e8306c18d0fa851b0cab04d5835cc19e608eb06cd83a6c19262ad13c46c2d8c7629588d840092a94b94a089b05788c942c11b40793f1a50236126a2840bf86d01e48da95f0d86c19d3d412a54f0d86058382c1a160d73047985bcc11d60eab068d9d382e61b1f9d05a29b43415ba0bbd05219d832da1b1f9d062e838f43e8608330f8951436b21a0be6bc86db3d41391590da03c9b512d21b5cf5160052436dd6a329534da89202c21b0c0105b38b76c3eb617e104f08fbc2ec1b0953046987c4acc1b0c010f7082f8418815a0d8bbe8298c7ed94a0d84118260c4741520d86c6988362f3a1f1d044e97036b7ea0b28b606c2174172608630bd1830f417c61752bc06c2c24a169580d86e4823ac15d60d730479834ac1b163231152457fd61bae0b8d0b6f53fd63dd630252bfac5bcccfeb0af312e851fd62eae0b8d0be756fd6495a0b92b5fac321c936a17ceb9fac2ea47e7153f585c982ca410127df586dd85b6c3ece3a4ca6face3b41aca0b28aafac3a0cc1e965f585c983aec1b761f5b0b6d8b7843ece6fb8a8fad10a4139161f58400837243e120e693fdc5bbd6113a0dd1184c89084151209c90600836342f3a3e8904138310419b60bc1041d83ac2b9eb0d8d1cf95b3d6736e0df105945d3d61a1635e50b798290c1a360822ac7ac29e42ead68f5b03a87d6c2e760c67243a583d63f3a0e8b06c5835cc11e60c1b05758b1daaeeb098d2c9859dd63f8a09f8a3bac286418917b7585c982d9c74996b7584c6981d476321f5b31bac5cec190e6874bebac251c3e8e084d0566535d6131a67b4babac2cdcf2ea6975060a936d2f2eb0a49040a82522d2eb1f0b04458322c1ae608f30679823ac1c3609ab3a70539d6ede25674bb3ac358c145956758600934c4a3e21f5b0764827241d760df10bf8989d616520a8906205f1d610ba62b53a3a91ae416e9747586008ecd4c56a17d506ba83ad418816875a2da9891290eb09c906f8881daa0eb62b506c9581d617260ebb0fe382d9c2f3a0ded05f6946d2af6b45b533dacce54652a49b504e483b243eb60ebb0fe385e74175216e90594576d6187a1fd50620536d6122a3af906cd8b3c47bb545b58600837843fc20c40b4dac7d6c936b0927063399ad2a36b3de10594586d6640e) (ReplayFast.packedGroup 6 0x43bd28118ebe41b36534306b982b3c181679c30b9882cc4164a61dd04675408eb7861fcf2f4693f0c1692177127ae53f0e3e16088b06b9823cc1d160e0b2c4e56f0e159e79c3059285c94119e3e110fad8249c18ce65c30be78957cd2ea2324b2e1d8ad4f9860d92bce1c300410ba1fcf3b0e85f3c7fca3295042a82d9498ba1f5b05838249c18ce6bf530d898ad41b260c630531830f419fa0e7506e0830d2f987085d28619a30c159e6ddd06318298c187a09bd04c18e292d18774dd29a18ebe4bbb950c3860d8346c1ae616f3068594372de871f0d05a88ce4416615743a1a192d0ace870c01042e8355416aa09750b6f52d0e199e2e250fe754d0eb4fa0d9ab1a1c7d6cd7e94343a1de87f3cba87256119c899c729a870b752a21835d2aa87640306479150e165e0bcf2fc183a542f9e0b8d30a15450e5b6e1ef6b0a1d2e0c828751b11e9d87d6cdc87175b2721c321cec870c0105c997584113a1f1d0ba985fb416520cbb04ad8276c17b60bb106d88d41cf8794c4398ba82b8ce169544386009610c10b9444384008350442c95843865a9fad2d0870c01042e9fdf4c56a0cb5055a976d416e95f83bd019500cef054f83bc8e85f3aef077b830be755e0eb7fa7bfd14be99b32f7070b8d06179ce0c9707621d3d2e5ce0e3d9e4c82a9c1d64343e2a0a7932c15f60ec0ea1f5b0bad98dd29b070bd11bad8ccec1b616583860082e4cc43a451d3b1887d6c2e760a7b05838321c2f4e0ec904e49a1d4b57a4f79235e836043de208213a948ecd41976175904ad8fdb41d8e0e1306a987fb299070b930f97824bc2f66750305498226c1ae60d9b062d87f3c424a7f351e9d97584103a1f1d044e85d4c3ea617d30bf68254c10aa0b290bb183a9419760d3304ad82d0c17b62f7906675d40e3f9e0b9310929fcd47a765d61283e820743e3a082f0ba99cbf419461f230be98226c57d6085506b983a94b4317a03aa0185f3c171a1f2f125a96de41a8a0b450f7b901f446021f5b303a9f6f2a807565d0be75900e165e44038497907f2f007521d3efe5600e19ca0e45069c882641ab1500385ed820ec12b60cdb04b38381c96ba0854bbfec5d6c55aa1f5b04948a8b2f7fb2f8b05c956ff612ce1f6704ad85b6c178e0dbb303e85e72fbfb096d203c945047e723a812f9a87d6c15d2175b30da82ca2d3fb09970bdf82234e43951fd85a287bdac3fb23012dbc507f63fce7d7cbf7ec3b1415915efd8b798390c57894efd8ba987f4c48d156fd840087e742e1a798d287e95634811a0c74b97ec2a4c192642b50f9190a92f9fb1fe70597953f2d9fb0a8b15ca90ad2e9fb099b1d28553f6185e0dcf207e513f6111a641cbc7ec2b14118a0acf2c5a85b3ae1fb0b5b0433543f62e1a798d26be503f692fa17cebfbec29b483695f7d8701839d2defb1f711c849adf43f3a0a9306518902415b95b7d9a0c87cbad6fb08eb0575835cc11e61f0b06c58a022fafb0bb50fe79b5f6111a5a1ca6bec5c341a6a0c74aabec25cc3ee60d73047987c2c1b16673ca4bec7f3c111a2f19320e585f618823b010f6d5f9f616e22bb0af3ede5341a916e7dae3e9d37415262eed04518254c4f165a7d8bcd8216c1ae608f30b7987c2c3ee60b8b2ea6571f61136099b1636835cc2de617e904b982a2c62b5587d841785f3c3f5a6074b83ede9742f9d507da2e682e4ac0fb0bed1710501f653321ef6bfdec2004646208f11eb98c56c1c920d4118b251ef6877a3a810fad8e7cc2eb60a3b0b9d8321ca37943bd9f4c87f3afb7b55bd1d4082b3c3eb6175b30de556f62f2a0acf215e834ec2e76095b0fad832ec8e9951bda39e978f2c37b0cc52c868b00412ce1f6704ad85b6c1a760dbb2aae51af6ddea0ba932bc56af617e209f126d48256c1a0e088727bc50af6198a09c9076482fc413e24da904ad8341c110e0bc7385e87d6c2eb64f78b85ec3aec16ce555d1600940f2fe7b683d3e9e95cf41b1a098d2c9e55cf63ffe1fbeb39ecc8c44649473d86ca8b0047e720ec919038259ae67b7d3d0fe754cf617260ebb06768a882fa7b1f9d044d82a6c1ae608f304758366c1c36528d0411564f68b72683d3f6685f5c18ee2cf5069f504f63e5a7ecd0fe7578f618020b932eb0822743e3a17530bf682ca41976095b04ed82f6c7f2e0db105d89f0f62fea1f910be0825d2987b24b505a296de446021ef6a21ec7cb4170609833bb45a0f615261f2306519dda2a07b179d0b748c992807b0dc905988888414a20e29356e8b08460763f88a3eec302c67220d7304758c0ea97bb0d8b12b08f344607563dd8400826046cca16e0aeeed277448d16ddd842e8249c18ce61b1315a8204c784a0d92aceec2c643ded69ddac8e916d293bb1f9d04118290c5e8161dd8bcd8216c11e616f30fb982e2ccdb976dd8b9882cc4cdbb080106e4822442e223a94b56ec20041b920aeb0f75823cc2de60d8b05799b3761c522c2104c05d37611d60aeb0f75835cc11e616f30f858362c15e65d4ca86ec5cc4166208910b888fa52bebb27050be75bd7662620892a7aec2004c6ba0980abaec2174172608630bd18c012b6bb0c8724da5ad76115a082ea5aec2e4c18e61fb30ba958d7610020b4906a4935341642306d07455d57678520c48aaaec3314a3e9655d8bad8fa243eb6595d844e83aec77d65c5cb8aed16d42eb63e890fad87c74113a6c5cb72ec372419521f2906a655976171a4d1cb32ec2e34e7ea7544bd2eddad418015a5d86b9837aad4bb08b5068e85e74178e095b074385e1c752d5c5d9afc82e4ad8bb0ebb2e0653176b7ea3e10ba2ec26cc2f6617e5060a83854122a3af906cd85e6c10b60d73047985bcc18161f0b0bc587dcc171617cf06e79ae72f73b0b192dcecc794af696b9d84e785cbc1a5e0bcf0f9787cdc116e081705178323c14da409d3a4e91fd42eae1719248682b14118a0ec5056785b3c3dee5d4d04008372414c224810fad85d6c190e09273e3a820bc11e20e4907108382413020e29072085bb41d51749dac4e883443dee0b19076293c72b13b)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc8704a387d1c124e0bc725798256c17aa17d52a2183a1c2f0e0c3d0620835d43eea0c2104be82604181a1f111ea6567ce199e655d3579981d4b7fa1f5b3dfe8321c128e1f47049382f1c95e6095b074385e1c3eea58f2b579d04f4105d4af386008217416ea09751d9a9d3cc156a0c3d0426993cae9e70c013eb982172c9e70c410f9e85fc4159958f386008217417aa17d5061e831043fa22026bfb9c5e54d2195f73b2ae91474a7061f5b074a8321c8ee73d3b3b215edce1b2a2c0104b382d9c3ece095b0fad85b6ce8397d73868e822d4aeea6a5d128c835f4188217a1170c5e5cee16609b306ca85e5458020e7304b382d9c3ece095b0fad85b6c17b60d3b044382c9c2eb60dbb3a3983434542a427332019f54a84e70c8f2e395f1ce13523d26ae39dcecc2eae6403383e5d1ce165e1f370617824bcdf6617b9043c82f3cc0e65073a20185f3ac0e70bb5064794eccf4ba3050b7d9df6cccf6664032ffa9f54acf670c8f39d99aeccf4ba1756b5d9d100ce0fa0bd6b9d9d73d42ead53b3a3fa85d5c4d9a0ccebed9c7b3c9b6664330fe7536ce14c242b304ef9eacc41a2097305b987dcc15e64d6116b093ccc1ae61773047985bcc1136081b0bcd87bace61a1f2ebd59c323c3dee7529336687cbc105e5b79209e50acefc9a5e8d3e9e88344191e44b30b6f82634ce8544b38f7b8272488521f2f2bdc82b3ae167554330a987e24165e43bd05e78323cee654f33b44987e72ee6757d3178c9f5f491d14733a71998f4cde2608010fce9bd0c16620e5106a89ab7482660d73060d8208c48ee0e4305cd8216c15ba17730b799963410160b8b2a19504ce100209730ff983a2ca8654e33840082ecc122a3af9212c9bd0c1b360b9b042d835cc2ee616f306058202c17160b31072883544a8675e6304c0590cebd1a7fd3048a8ebe41b36085b06b985bcc18160b8b2c4e5ff4ef9265493174c5bf4e124263dca7e9c392c2f96268cabe9cc144a3a60a61178c85d5ceba60815060a87cdc9ba563d386058342c1ae616f3068d9e44a9ba71ecf25295d74e3e6e0c2f22e95974ecaba45b4a2e9c7b3cd3a60ec527095a74e9c265b9d25a985f3aa3a74ad3042283a541d8a0cc5049795b4c2f665142ab69c30bc3e6e1f2f056787b3ce67a6218a569ddd4c185e1ecf3a6958b4e1a56172b06b9833cc11d6091b25065d34e9ea6092f3fa987f3ce8ba7d3d21a99034cfb061f2f341e820ba81a7414506df5fd4e86a64d230fad9c54a9ea72f192da95dd4e1cb632651f448256c2dd266b8ada9c7cdc2eae4b53bf2687f3ae6a70925162854d4e10ca0a1d047450d4eaf6a17cebea9c300410ba09c306aa82d543dba0ddd2fbe85b7af2a70e89073283612d2a708cf063c8333ae2a71f2f30fe892d2c2a75453042282cbc60a243bd178c87b3c3e6e17570f7b82864f8a652532529c30bcf9261fcea929c8344185e5e8d0fe75f14e98a620d116029d14a98a70c2f37495d14e185e3af8aa29da84c1a1a6d930f9b8bc64c0a616d705fb823846e316053b7c9838dc161e08e130ec5be4ebe266793041b8238465116793b9c9821e4e62620d1047097a3485257393b1c98355aa7275b25040058e4e60a25b3912e897a342fad6d93b2c9821e41c6e0c3728495964e10020dc93f4987ec410e20c29051485ddc11ee7575366c5fa4e5e320b2f3b495ba4e75f223b127115da4eb1260815060a97c4c128a5a13394982634b2257293a84994f8cf926429384c6834faf9275e8d2249835cc1816589d2a49c2e2cabea3714a249c3a2c1b366e22ac49dfc4ca1256893857993584cb1a5efca849c263417ae6d7d0beb5fc4e86265f1387079cc4ade272e9907458362c17160d73047985bcc18360aeb042d8fbbae6270c0f04c6913f4101d4313850c9684c131a591324898958467222d61338e8ea62f227498d04115644e2f3e561d042f5244e9c460d7304b983a2c1b363af937119f88c1a7d4e138f9787f3c3d9e17b32b715184e1b920dc517ca5684e131a4212b509c323c3d9e0c2f3e095484e124e0c67283a5084ed3fa173ebe09c7cdc98255c1385a28a4c41c914c13b77187f94102a0c15200987bdaf0270a070fe385e7417264c5d1f0882acc7159401385a282914128a41e3059782f3c2eae1f2f049794f8c159e17cf0b679938cdbb953e3840083724151a584d17c893c34d2ea23450b9882f2458421f292b7e950c416420981066894ce416e541e3853085d5c11c25ce2b771c2cbc125e46e30f7b55b8e191a7eccb371cba64b13946e3a271829842eae08e1106887dcc11e6179b1d7c8b4d4b9c774e333a19938c190d74e38f9798d0c9a4564e38fad9348a89c73051040087e74da4663a305009058c1a6e17b3169a9bdf452627563191883a2c1b160b8b06b9823cc2de60b1b044d82bac10b60a9304698254c77b60e3d06d15d58e3f3a0b4906a49e5341d160d73058d8226c152608d3071e8d3c282c70a19233187cbabcc70dc9071482c4458420e310f86833428cc7080106e485ecc68322931373e82d241a92174104b899e8c1ae60e8b0714839a41c620a0b07058242c2ee608f30679838ac2e360a9b0b9582a4c66e608d306928260c69e167a386e48302c9c460e310f86839a419a27339071458e8e2eae0a1926d19ade4b6fa5ea2a6d1c200411d60aeb0f759adf41ae608f30b798302c3e160d8b057983524cd460980af51c2004be4609812d518a4c43e5d66a386e482824ca460e28ad51c2d241a920a09068487cbcdcfa6f232a51835cc18160b0b329185bc2a9470dc90745824ac1c5208a932918382c121608f3067982a6c2e5626acaf91cb4d43e5d6f238fce91c8c15163e310b799d3f28e470dc90fce82d241a920b710504838a41d160d731b849748e58620adcb691d548c2ead4d23875d87f1cc4195523850c9248aca47080106e487ca412e23c2907185248eae860bcf211187f3c191a5d42bf11c957cd2ea454cb711d7c34b1394e2384008372418161f0b0b9882cc416920d490f9485d0416420e6919305088e199e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb130ffe9eb6c87166402bd6dcbc6495b55adb86a487dc447494adba66d85f3ae5b70ceb057585dcc11e60a5b0bcd8ecc412a54cdb8656907f2e9b70b2106245536e3ffe78db0739838baf1b71fff071782b3c2d9e17cf05368323cdbba1f5b075d822dc131a5f1abbadc2b3cdbba16ceb3adc8344f535475ba39993ccc41a15b5b864682864b2354b5b87648272417e209f120c58c81cd5155d5b991883ab41d160d73044d82a4c1926176304718e272d2b70ead1068982d4d6fa652318125056e3f86531abf2dc20041d5a4f9ab72dc20041b926f7d05a49f9f41a91465b8fce83a2c1b160d7304798226c15d60a9306519748af8b717190bab5716eb0b60bcf262dc7bdc1632445b064791a6a88b70a613fe987f3ab0b70d0d0646967743dee09df04279c5748d357f9ba2da91a6abf370d0d3f9e5be6e1cda1ef6a7cdca4c45a6a60b5106882c248cc60980adcdc5d0c1706539b04a95ce6e12420d58a9cdc5d8c3f4a4beaa1cdc20041c0217010b708cb829b371f9d056e8200cb4ba08eaa2cdcc144f33717cf0bab824bc1b9e66eab8cdd866c3dd5519b86c68c142c33716f333fa9adf2fd370a31349c57a6eeea624b5261e986f43eb61795269151a6efa167972bd4dc2004143260b53c0682d22e53760750fad85d6c190e09273d2e9f1d2d937086304e082b32e9377f0b3cb95526e12e60af306b985bcc11361eeb215a5226e10020dc9071483a441cd2174123ba57c6e139e0d2f05178a884f025571b85c982e5419da09cf069793c2c2f9d4b1ba48d8c0ecb235531b8f7285f94182a3af9188a85e6c10b608f30b7987dcc171620d13b6e5646ebd1a20d13e495246e11d60aeb0f75835cc11e616f306058362c15e6421abb0dc7b942fca0c151d7c8c4542f36085b047985bcc3ee60b8b210dc8344b1397c1b84c69e04ab8371f2d35f55b06e1c521f6330fa94e4c722a0a84a20dd606c3f4a3b14ac0dc20041b920d152bf58254416a20a51071485dd413020aa905a09dac2afd7080106988c4043e226fd2adf5c7e9448d16beb87519cfaa97d70c1d06995cfae5c766f5ca9f5c300416ea0d750410958c2bbd762d3068a5b7aef2e6172d04175d7ae3fce09cf069791bacf6e6088f2f7583b14d1ea0d8d0597824bc3d9e4eeaaf75cf144eb167972a775c7cdc185e17573375d7e2c3f9d46eb8b668223c99d60d9507629fdacc1d668eb1e289e5ccdb166c8b3065533ae18020b930f679c3acd1d60e7339a594daad1d716ff1f109fd2ae1d7092f05979bdaac1d70bff21c59fd2afed709ff3ec59fd2aded75b6b07398b00416ce1f5b0bad99834c1955b6b860082e4ce69660cb29b5d0f2cf8d654cb06a98f4643eb60c672f35837c42fe20b293c6582aec13760ba1075082d6c19b61f8705c397f2abcd70c01049d85cec128e1f47063382b24109a09a12ee59112cf196340504b2837049b957c6b860082174172609293a9585d2413420ae906749e32c1b827dab3dba87d6c18ce7d7506f695d742ea60d670bb382d6c19b61f8705c387dd4c756099304be82df4121963ab842e87df496957dab85c997cac12b60b47059387e9ca95666ab04319112cfaea0e93042687d6c16660e4706c38211c16b61f750f83836d4121966ab842e82e4c13860c3d04818389c124e099305ad87d6c16661f070fc38361c1b6a42b8aa55c217417c608c304c983acc16fa0ce70b7382d6c19b60987062390ae2be571707074385e1c148e0a27047387dd4109a085d05c99ed2c187a0db5043182434159a0b330ba39c3f41d25752b842e948acfdfa0d3b059d85cec1176242104ad82d6c3eb616db05238289c11ce17473dba8399c109a17651eec9112c17ea0c3d05f183acaa4570c0105c985fc43fe278cb06d082e841d4257cb0bb282fa4177617bb043d8256c16b60cdb0fd38261c188e5fcb8fba83334121a0b33074955f2ef6ea1f5b057d82fec2f4e0c6705bc9e54c199a63cba66c8bf5a8797089d0f8e9a72abb970c0104d085e229b97085d049d8319cfaea4d310bc496834132569cb860082e4cc5964acb3f7e82684f19668cb0bd185d4c1ace1f6705ad85b6c1c760dbb2ac585e229597173b0fad83a74c0e962cb86f885fc43fe20b29065d8256c187653f4aa65c2e4c17da7df505945e32e1802617d06085a32e18020dc13eba87d6cf6e960cbafa594e2c14fd7f4b8ffe9e5cabe97674b0ffe99074b9165f8b2ec559d2e15ee5f8b069b5ed2e10ba08c3075992d2e19fa090cb9a5d983417c21ee1072d8356c2eb608db056d8256c16b61f5b066d85b6c1a760b470fd385eec19ce0ebb05b3981d41a8e0d270458832c4109a7a4b1e289b62af497085d05c99a12c2e92444b061e93364ab160ded360691d642ea60e9d04c982ba45e21444b842e8218cef720accb425dfbf41be20b2906f683a7480d20b1505f457e2ec5162705047582bac3dd60d73047985bcc18160d8b05798b184cdc5538b8ffe832b4f2e5438ba64a82ffafb17749504ff5762e48ea0d36b6c5d900ccb16698abac5c32b43e5d558b87448b462cb17618b065687d3ca43a1f0eb4c5dc62c195a1f4eb8c5c34bcf915518b85d28ec52c3170cad06ff5062e1cb6175b04ad87d6c17b60ebb06d89f1cc1761468b8f7382f5cea727972b545c30041cb60cbb313a54a2e6332213ab145d90ccbd1a2c60be45d322c3ded5c8b865682bdad9170cad066f5322eb1160e9506c6914743eb6488b22dc5622eb9ea507d22dc5222e2e765782b845c3aec140e0dc7213c82ca2fe177d0b2f85cf1dc3e5e4f0b84c69348ccaba1f5b06438249cd0855b0bbc0987d6c2eb60c872dae91dcc1a6d430b8456839dafa170b13308582ee42f721fb904c68c144199e08cf30869dff4580237ad32e69f82ac217098d2f059a82afc171f2d04175782e877a0ead0f7b97dcc1b2a17953db99dd4cc37a47bcb505c7f3c185e1ecf059787cdc125e5e8d2a4983ab43dee780b2fb985d5c5d32580abc05dedccd5e5580bb2ae967cc67226af304008300410ba60752dfe87d6cf7fa) (ReplayFast.packedGroup 6 0x69e78546824bc1b9e0c2f33755879eddce1f3704978373c81cd6ee78be787cdc125e46e7053095c6a8dcf64e32dae9159c128a0a453bad5cb9e16322a21299e836ec3eb616db0fb387b3c111e1fe706e787cdc125e1ef7207385f3cb64e6a67345a9659a81cf0c2f05469191abecf7c5b3bb3883642ead7767840b98e9aaecf080106e4830bc44420a51366e5ad9ecace7d2704178333cb8ce4f0aa1b3c2c642e320d56aeb3de5cc8d160aad29c38355aaacf41db13825959e191a6226a2b3d999c2eae5967850c8373c877a4e67299e87d6c124e4a6704179889c3f9d4e67add387f3cfa4e3e24b333c2e34f4cd4667bdd387bdaf4cf1719375a5699e1c124b38b533c249ce74d4a6784ca8a884a42661b106dd887a4d8195c67860082174caba60752dfe87d6cf7fa0c8704a387d1c124e0bc704ad83a1c2f0e1f752c79839d4174208b5065a83104109a6386bdd3c3b14f7395ba7bec382c4c165e63a6b9d3d484c996a61b0b1d3c223c1b9e5f270bdc87ee410f20a150ff282f3c3d9e79a7a4d38c144191e4f82a4d3c24bc60a21fe7064787cdc9d4e1ef7290e9af6a9d4f3051061783634f0261f5b06338323c199e08cf05569e5ccf3b61efd138282b3c13260d9304758318c164a0a630fd1835cc680a2587041787c2c2d9e0a612f6d5fc9e155a6f86af93c7b3c179e0c8f21e39ac9c542a17cf3c8e85d5ab64f0a6135fa5ac9e9f0617cf0ff387cdc844e4fc729135f49e3f3a0c2f050c9d86cb6b61783271399f1c41a20b730fb985dcc11e60ecb0fa585e6c1d0608d92be39366a9c4f1f9d06178302c1ae6174b046c83a0c9b360dbd06c18c9b2a44f613b0f7b5889e185e6fc6a113db09c984e0a190bab5b09ea84e4c27a7859a7743ded54278bab9e09c14c24f0abc13c30bc3f9e098d3c0987d6c124e521330d890e1c105e6fc7845694f1a9f8f0a4504a29536aaf8f0dbd372359f1e185e17310598888843e220c9105288c982a78f557d27e199d6a878f0bb51a129851c125e1fe70f9b9071c14c26deb0f7e89c143dd616f305798b184f28e1756a0e3d631cf18e0a310b6695b1c1b1a7802ab63c7bf4d2727813143287d6ccc1a173b04938319c1d9209c925ad895ec7a76099306c982ea470ea4cb532bc5e31e185e6646ac63c2004185e6b873cb985ff44e0a082f0f7b823ac15d61eeb06b9823cc2de61f0b0655839ac16360d8b05798c8c49db61fcf0faa821d42e6a098106c187dc413462f0905245e51ed27278131e9d975843eb60c671a5c5851ea70e092f0ff39391c3ded6e4797a68ec529c8f58470f9b9e91ce70d66478bab9191e8bb61fcebd23c30bc3dfa2705047582bac3dd60d73047985bcc3e160d8b05798c8c4ef0e1f5b3c099e11efd36799aac23c20041ac21f610f9b8260415e616f30f7589c14e70d6f878617979f4d6f9778786178319c1b260aad053193b6c159d6b878b9682ab4141d738785569e5caa70f1f8928ed58e1ed9360c3ca1c3d6ff4d8197d87aa4382984191e1ecf0f978223c165e092f24c39cc1ab30f65db044b5a61e10f27686a4c3d861c179e6c8718285861e179e6c870ff387cdc3f9e17573b43c30bc191a0dcf32198c0ec11d60aeb0f75835cc11e616f306058362c15e666e2b643c2e34f4ba3d713c095521e191e088f218394c1cfe0e0dcf39838295c1a6e30d12c459e5cafe0f0c2f0518821e4e60e0e3f052b827fc17fe0cdf06df82a34ce961fceb983d976c2f9d53078b6f9976c127d4307860082174185e0bb52b3d90becd80e0c5506aa82d543e2e17b706cf820fc187e0d6f04ef824fc3fee7d7b0bdc832342f6647dd25ee8ba642f06403d2cfd9716c1a8a0e4506f78347c131a2bb8b603d501c3dee665d0bab5501e146208790f9785ecc3d9e092f040091fec1502085722868c0ec11d60d73054b837cc18160c8d21cd51fee1b9e0b2f061787cdc199e1ef730468c0ec3dd61fcf21de85bcc8fba4bdd05798ba64b13a17832cfdc30bc13fa303b0475833ac15d61eeb06b985dcc11e616f3069582eac16960ecb0fa5836ac2f360af3046c9106c1b865802a17dd03ec1c7e0a57057b824fc13fe0bff066f82bbc2f7250fb051882864f50a5fbaa87dc34dc171a5b0aa07dc5ecc168a1fe73abd9f5ec8ef609d705c69050a8ef7749b0f7e96dee2eae47f528d887d6c2eb6637b86438249c9a857d7b8600821741aaa0b55313d5d5ee10f2717b062a85edc1b3e083f061f9f1ec13bd717bb73d8373c125e0b2f0f9b979eef8f61fceb73dc267c16be1f5f233d559ee14721ecf293d519ee168a0a193a4d9184c94f7303b18c8834aaa4f71f373a3d589ee1bae5ff5187c5f1ee185e08790646828649635747b84979eeec165e1fe70f7b9c1ec8fea4d830bab5c1ee14620879050c90ef41b9e5fbb861787f3c9236761b0f978c0ecb6b547bb86b893f4af7770c2f0fc482cbc8276172f064782f3cf276608d04478373cc4761f37215d87cbc3f9e17b3181d823ac15d616eb06b9823cc19e60e4b0be58226c2f360bcb0bc182fb4105e7c1b0fad85cece2a609c92e0d827c4159d42bb8f9787cdc3f9e17b3181d823ac19d60aeb0b75835cc2ee608f306798392c2f96089b05a5830ac2f360bcb0bc19add41802708b041787d6c2eb6173b38a9827241d920c092e0d82b3c12f20bf11180831042d9e0c2105719876af277613b04479c4ecf06a6ed4b89dc7f9c3e6e459ab09dc2634f739413b8b978323c179e665d311d96f6cf39a708b0fad85d6c2e7617a706338272484760ec8b11dcc344c119423b8b669b0ec1b1a257ab61dc300496f2483b06b28274415125003062082f041561483b85c982ca4caf20cbb06dd8256c2db608070fb38215416ca175331e582e8ccbe95bdb86c69f3a2d7b70bcf0467999742f9e65db0f979d76c162a08a528cd97cd2ebb75939349c8a41acbb70bb53b6d5176e10f25f8abcedd900c4e0a1eeb2bfa9d372e3b774db06685476e18da75eab0edce454e46141dbb8cd82dc49fe95edb852296b6cd6f94edb84a297532edb7)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa610f8585f2c1a560e6b044d82d2c1d960d8b0fa585e6c179644cf19189e33c607a0acf20e78333c634a0a6530868b00461760b250f9293bf4119d41cf86179d33c11b22f4d04a987c8c112672cf2c0682dc43dda0e4906e682d32e59f08e50492824e46c4217510484885943ee20e48ba67d933c11ca5b4eb267ded3c1a2944cfb9cd82002f19f734f1479820041b920c2f25cb82394174a0da51b6d8254c1c520d41045182e0c8f75474f981d9093af69f0c2f2df556d3e185e0e2515849593ae69f08f1075199dd4da9d434f860587c2c15e6695ab6a7c30bc11d60aeb0b75835cc11e60cf3072585f2c1136179b05e59706ac29f0817045b85cbc1a5e0dcf360482f3ca49d564f86e4830bc1a2a0a250712838a412a60a1d396d5493edf3677b6b127c3234e01d424f85a29de3af89f64030ff387cdc191e504f0b97834bc116e0bcf0fff87cbccfee0e2eb827c2f3cef6d504f8fff822fc2dbe0abf0f9f821dc137e620ebbc7c2c4c2f6665db36049ae3c137e5d0eb5c7c5cbc179e0c2f2bdb87eb4139e082f2ead9f96cbf3617570b8c9e63acb1f0c2f11925163e14da1f2ebcc7c7ffc185e17b305a28a4c45a6a082f232d8c8c4dcb60a6121478c69475aa443d397e8226c15360d7304798366c18b6086b2d8750a3e185e72fd044d835cc13960d9b2bf385b3cb9ea2c01238795c3cfe1e0ccf05328c2ec3e4a375abf87c30bc4aea1fcf05868360ca61d570f86178a36c159d470f86179fef460795b0fadcd891a41d1a17932987c30bc12a60b4307418ae2aba1f41fd0b6f82afc3f3e1f3f0fc78225cc41e087905eb85c64841e7972a887c23c41d460a93044d8326c13360d730bb985bcc13961fcb0545827e417f20e491479834248885620fabdb9083e165a5072be07d103c3dae1719055685fdcebd6172d052f5103e3e5e0e73055687bdc1d8a5f66b807c30bca9ee7d3d045b92fdc1a5e081723fb82bfc3e7e67f785369deda8fef6bf732bb85cbccf6d6bf785969fdda97ef53f7256d836faa7ef1f2f3e7b99bdcabee08ff057f8243c1cda77b6aafbd17dc165a5776a2fbd95dc83ee0d0f2ebb830bc14c208113219828da83ef0c2f33db9a5dc2e1e0a610408990cc126d66f78617834a43f2e0c570bf3839b492ee0a610408990cc13cd7cf7ba7b8205c2e5e0d2f3bdb5d3de165a7776aa7bc5ecc3e5e08b7387b8325cc1ee0b2d3e7e5c3de14da0817307bd95dceaee52d6bfbbd5ddcc806777714fc87cbaeeef0b453ebb55dde185e53770f979976c95b6528b0736947f4d07953778617829b4c83a3df8bebbc30bc82895d7786979dedcd2ee09bebabbc23fc15fe77b6b2bbc7ffc1abe175f046f941dad2ef172f24bbd3edc3d9e0b2f049787ffcf8ee0e15233b82c5c2e2e0bb7283b8357a8cef6c09045b8223c3fce0dcf0f9b8205ca5ad6277b94d90c2c166d7c778fff911dc2f720e2f040b8273c116e64d6a23bc205cb0ed7877858996f5ab0ef1fe73604921de116e7fb7283bc36dc171e0b9f3bdb5fede111e0dcf0f9b9eeda9f6f098d36045dede145e57b784e799edea5ae48e93ddbd2edc2f9e5a372eeb52edeb3ba1fcf3d1b82c4c2f9e1ef72c5b821141d2a0d950fa2833142d9e0acf38db85d5c80fa477ab8dbc3724185e0c8d3f1b9974ce936303b0475833ac15d61eeb06b985dcc11e616f30605834ac16960c2b06c585e6c15e62e9928c59627456020d1504a982094d83558b7ac9b83234a16e0a6134c3542de185e7753209b87bf4607608eb057587bac1ae608f30b798302c1b160af3174c962742f0659fb06678f894a4f62c0104b38256c1a76088704e494fac1d9159378bab901f4fee65ba70f8a963d4cb054137af4d9fe6afc6f0c2f25ee91f74134a2e9933e398f5cb3f64c5abd1bd450cf7ad5a3784e7824bc165e0a2f296b950dc2eae0a190fe7830bc191a4b1b3e93550de1462171905c6920dc1d2a0d9530a1520def7ae0b4535eb82984f4ba175b0fad83ab416ce797316008c0ecbaae587cbdebc7cbcb7af0e7331f35af5e168a469b0f7e97a5cb6f563d78fe28345494f65deaaeebd275c108a1fe505a282f3c165e0a2f04e787cbc1ce64216a4ebc2f3ce3af0b2f04e793d5c125e0a2f326b94b5c95ae1f9504ca85c642eae5e7b0f9782634e5cd4ad7b16b979ecbe1552d78bd995a5ac5af31a50bab8333c8fea51b116ed87d6c58026e42b26bc2ee43f7208793e2d85d5c199e08cf23fa946c45bb677fd0fad8b0049c854f5785309b55c1462171905c69e974634a0ccf051785d6c7d12610d0fad8b004b2b95d5786178b492daaf092f182885d5c145e0a1938ab87e54132a56572cb387cbae2af56570f97839cc131a0c2f0fe783234c8661efd35b35595e2f665e7ab32bde95c1d5a1f2ebd2bc30bc3e5e303b0475833ac15d616eb0f75835cc2ee608f3067985bcc3e160c2b06c582f2c15e632310b84820041b920c2f06a4839241282098104909ae5c1b4a0e2906b8825e415c67230b5cbc8694972f0dc906178c0ec11d60ceb0575835cc2ee608f30f85834ac11360c2b06c585e6c1a2a2b0104128254c40760e28a0cbd4e4c722a24dcaf4bc5e548a3a655d0fad98deaad2f0c2f04d987b942fca0c15048a8ebe4622a0d9b05cd85e6c10b60d730bb9823cc2de617f30f858202c3ee60aeb05c587cbce12f0d2f0b979685ce22e6917278b57c5e2e322ba531d353c5e962e0a310b8c9150c8fea17cf05e79ca6cd6b94b178bab88344877a080106e4830bc8eb6761b298d85cc41662489b2bb382f243e5271dab48bd039cf8b67386b88bde85cb3ba514331d397d9c185e0a8d16308be44a09a173130ee9a54af42f514327f35685e3f86270505e797d74f82e5143210bc2634c7cd7c17bc0b91fd42eae5f670b8c9ca6c105e08ad3c7e5e05e10020dc906179056cec3620d10b9882cc491361f2916109d5729fcf48e905e798f9aafcf0801061785c24b8261f7104788260412f20921262158f9ebece0a31040b9cb9cc74e1fe70f678223cc3ce1f3734f39199c2f9d) (ReplayFast.packedGroup 5 0x407ca32fd976cd4be6c5f28a15a97ecbb61f2f07399e69aa4bf0dcf23cf82114191e08b7362fc205c145e6c09069782f3ce0be0bb50b9797a7c2f7271d6b82fc5f3ccbb6092f0f9782b142e5e0c2f2f4f82854159e0aad3ced51e7ed33e17b90fdc8323c1a5e0a2f0fff838bc116e08173ccf9976c3e5e0e7304e78c1442e5e5f16bccfc5f3c2e5e5dd6b4cfc323c1a5e172f045b9b024102e7e9f851797a7e111e0b2f0ff3824bc139e79ef05da87cdca93e65db28a182f3c3e5e5c9f06868ee94f0ed5c9f861787bdc12da78473c3b5527e1b9e649f86179fbbccbb627050bfe837f411d60ceb057587bac1ae61773047985bcc3de61f0b0bc58392c19560e6b058d827cc18960b4b05b587c6c1b160af3191889744179e1f2f3f93830bc108a0945052282ab4bc3e082f04369e1dc1a1a7846af0fcd09410020dc906179707cf2ea501f0fb882dc41cb20981071485cd410ea0aa1072688312b83f0801061782124161247ef118282604133216d50760821d4139a6e5ca80fc20041b920c2f3cba87dc416e20981071485d442e6a4deea3f7c2004185e0849058488c14130216d50548821d4e6a609cd04d185d329bdf535306f1828b41c9a17c3043a5e7be3e6e0bcf0be78373ccfee614f35bc9f4bc3e5d7eef860087ffc185e081735b79b3bc108217b106f385cdc16ee09573e77821dc151a628b053b5f3be176a624f053b5b3be111e0d2f3604828bc3e6e576f0ff39ddbc176a172f2e87903bc81ce1ed6a077d039c1bae0aad21b39bb54bacd776f8b979c13aaedf0b2d0ff39edba8edf17b33e975edbef89e17b336575adbe14620c2f23d7826cc2f661ee50bf283054122a3af9188a8366c1736179b042d835cc2ee608f30b7985fcc3e16080b0fb982bac171608b731378223cc8060b2d360487cbc3fce1f3704e7828bce12d626fb60485c64111e1fe7042e9e1bc2fba1f77055f9c3dc1bfd786fa837921bc8b1e504ea437d83dc147e704ea837c36dc2f6e0977067b82bdc3f6e0a6d05c698cbcc4ee4542a3d7c7ffcfb5e17b104bb835dc3eee43af32d787eda875f65db26575f6be116e0b930fff9e6bc16a645af0f7f596be171a5eaea2d7c3634bd5d79af851797abc3fce1fff26579976cd95e0d4f05c685e3abd5f4eaf044790aba9d5f08010fff832043e2e0d970bcb992bc162665db3e979661cc65e0be6a157c7cdcd95e0d2f26575b2be16267b2ea657d1cbc3e6e0c8f3257db024179e172f0ff38373cbe5e088f2e879083cae5e2c253e0757cbe176a572f0ba7829b490ed572fb82782cb4f89d472f86c69b022f65f0dcf32ed834bc2f9e08b73e979853ac65f0e6d04089a5dafa5f1f8905a2828bc125e088f0fff838bc3fce172f06179c13c165a474f0575823cc1b16323127179f16cd45d4e2f861782cb48e9e08eb0f75835cc2de6434eb517c2e4c185e09cf0be782f3c2eae47f52bdb82cb43f5a424f23a7820bc13fa0bfd332b823ac19d60aeb0b759755c2d9e0d730bb9823cc19e6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x83b04ad8336c19760e0729ef8c0ec19d6252536a785dcc159e0b4b061582c9410aa0a6537af85b3aa7bf0dc906179cbf46b5a089b04cd835cc2de609cb041582a2ccb1e510f0567825e4164a085519d682994165216cf0b949fd7a9dbf080106179337ce5fa35ad2a4d8f5cc1936099b0bb985bcc12960a8b32c79fef41a820e98a66fc30bc60760ceb12929b53c2ee6303d05a5830acdebd70df85309755ccb1e303b367e5fd7e1c520ae32d335bd7e15c64196a7afc25b41cda5b5f065f826fc61a25d0eadafd976c3e5d6b5f8ff3834bc145e0c8f045b87ffc1c5e555f040b85cbc60a27e9eaaafc28c42e32081704e78373c2e5e7e9f05dc85ee43f720a150ff282f3c165e465f0be79a5dca4be) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbcf069782cbc3ffe0e2f06e787f9c139e4f5f229f82ed4b6be086d0f7b824bc9a7e172f0ff29927a9a7f0c2f0b97820bcaace5d0ea29fd44fcfd3e09bf0b87829b48ede17fea89fc2ee42f721fb9043c828541c2a0ae506f287f942f9e0a6d0fd68c144125e172f0f978233c199e47f50f7b820bc2e32610d160093b7ce1be0c2f3bfe8deb417b6) (ReplayFast.packedGroup 0 0x111e1f370f679ad7c165a0c8f040b822dc145e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 20 ||| neg 32 ||| neg 43 ||| neg 54 ||| neg 56 ||| neg 61 ||| neg 77 ||| pos 84 ||| neg 96 ||| pos 102 ||| neg 103 ||| neg 110 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 20 ||| neg 32 ||| neg 43 ||| neg 54 ||| neg 56 ||| neg 61 ||| neg 77 ||| pos 84 ||| neg 96 ||| pos 102 ||| neg 103 ||| neg 110) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 20 ||| neg 32 ||| neg 43 ||| neg 54 ||| neg 56 ||| neg 61 ||| neg 77 ||| pos 84 ||| neg 96 ||| pos 102 ||| neg 103 ||| neg 110)) (b20 : f 20 = false) (b32 : f 32 = true) (b43 : f 43 = true) (b54 : f 54 = true) (b56 : f 56 = true) (b61 : f 61 = true) (b77 : f 77 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b102 : f 102 = false) (b103 : f 103 = true) (b110 : f 110 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [40, 65, 87, 109, 113, 123, 155, 168, 193, 204, 207, 221] := by
    by_contra hno
    have : (pos 20 ||| neg 32 ||| neg 43 ||| neg 54 ||| neg 56 ||| neg 61 ||| neg 77 ||| pos 84 ||| neg 96 ||| pos 102 ||| neg 103 ||| neg 110).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 40 : Nat) ||| 2 ^ 65 ||| 2 ^ 87 ||| 2 ^ 109 ||| 2 ^ 113 ||| 2 ^ 123 ||| 2 ^ 155 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 204 ||| 2 ^ 207 ||| 2 ^ 221).testBit k = false
      have h40 : (2 ^ 40 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h109 : (2 ^ 109 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h123 : (2 ^ 123 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h204 : (2 ^ 204 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h221 : (2 ^ 221 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h40, h65, h87, h109, h113, h123, h155, h168, h193, h204, h207, h221]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 40/2=20 by decide, show 40%2=0 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 109/2=54 by decide, show 109%2=1 by decide] at ek; simp [b54] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 204/2=102 by decide, show 204%2=0 by decide] at ek; simp [b102] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 221/2=110 by decide, show 221%2=1 by decide] at ek; simp [b110] at ek

end Packed33Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L1Proof : Packed33Bank.R1.H2 := by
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
  have b20 : CertH5.Sinz.extAssign p w 20 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, true, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b54 : CertH5.Sinz.extAssign p w 54 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (54 : Nat) = CertH5.slot 53 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (53, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 53 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  have b102 : CertH5.Sinz.extAssign p w 102 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, false, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b110 : CertH5.Sinz.extAssign p w 110 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (110 : Nat) = CertH5.slot 45 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (45, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 45 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b20 b32 b43 b54 b56 b61 b77 b84 b96 b102 b103 b110


namespace Packed33Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xffe).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 77 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 77) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 77)) (b77 : f 77 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [154] := by
    by_contra hno
    have : (pos 77).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 154).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 154/2=77 by decide, show 154%2=0 by decide] at ek; simp [b77] at ek

end Packed33Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L2Proof : Packed33Bank.R0.H2 := by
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
  have b77 : CertH5.Sinz.extAssign p w 77 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (12, false, false) (by decide)).mp ⟨i, (coord (q i) 12 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b77


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 :=
  (Packed33Bank.R0.main (Packed33Bank.R1.main Packed33Bank.L0Proof Packed33Bank.L1Proof) Packed33Bank.L2Proof)

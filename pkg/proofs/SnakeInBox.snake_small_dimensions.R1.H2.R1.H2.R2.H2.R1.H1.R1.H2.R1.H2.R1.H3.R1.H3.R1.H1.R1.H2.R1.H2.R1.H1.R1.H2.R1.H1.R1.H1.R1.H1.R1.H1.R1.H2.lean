import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (∀ z ∈ ([(45,false,true),(7,true,false),(48,true,true),(31,false,true),(31,true,true),(55,true,true),(42,false,false),(19,true,true),(42,true,false),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(45,false,false),(7,true,false),(48,true,true),(31,false,true),(31,true,true),(55,true,true),(42,false,false),(19,true,true),(42,true,false),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (45 : Nat).testBit h.val) ∧ (s i == s 0) = false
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 2348867587))) (.fork (leaf 4496351235) (.fork (leaf 1275158531) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539))) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 10939834499) (.fork (leaf 10939850883) (leaf 13087334531))) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))))) (.fork (.fork (.fork (.fork (leaf 13087432835) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595)))) (.fork (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051))) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379))))) (.fork (.fork (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243))) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971)))) (.fork (.fork (leaf 81923079708803) (.fork (leaf 108311358775427) (leaf 90719709601923))) (.fork (leaf 108311895646339) (.fork (leaf 117273036364967636236304517) (leaf 1105927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755))) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939)))) (.fork (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267))) (.fork (leaf 39035280089091) (.fork (leaf 78624276406403) (leaf 83022322917507))))) (.fork (.fork (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691))) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (.fork (leaf 1122313) (leaf 22541666164743))) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 22541666164741)))))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 40134926082057))) (.fork (leaf 79791760533807327459983364) (.fork (leaf 84122371432583) (leaf 110510650499207)))) (.fork (.fork (leaf 110511187370119) (.fork (leaf 84122371432581) (leaf 110510650499205))) (.fork (leaf 110511187370117) (.fork (leaf 110511187435657) (leaf 118482109776551452418818180))))) (.fork (.fork (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (.fork (leaf 111610833232003) (leaf 1155085))) (.fork (leaf 42333143932933) (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 81000834017446539126980612) (.fork (leaf 81000834017453136398098442) (leaf 86321394720901))) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253)))) (.fork (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 119691183188135269071143044))) (.fork (leaf 1171471) (.fork (leaf 25840603750407) (leaf 43433863536647))))) (.fork (.fork (.fork (leaf 43433863667727) (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886))) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687)))) (.fork (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999))) (.fork (leaf 113810124955783) (.fork (leaf 113811198697607) (leaf 79724190736521)))))) (.fork (.fork (.fork (.fork (leaf 97316511015053) (.fork (leaf 97316511015049) (leaf 114908697059465))) (.fork (leaf 97316510998665) (.fork (leaf 114910844559497) (leaf 120899075936032527735685256)))) (.fork (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771))))) (.fork (.fork (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 85222151577731))) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 1220629)))) (.fork (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357))) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46732801187861) (.fork (leaf 83417800140907063963435012) (leaf 83418980840614172431630340))) (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901)))) (.fork (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (leaf 117110136316053) (.fork (leaf 117110136348821) (leaf 117110136283269))))) (.fork (.fork (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551))) (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 84023517546404981246148614)))) (.fork (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301511) (leaf 100615985504407))) (.fork (leaf 100615582834823) (.fork (leaf 100615985488007) (leaf 122713866609000723063652486)))))) (.fork (.fork (.fork (.fork (leaf 122713866717087114120544390) (.fork (leaf 122713866717090412655427718) (leaf 1253401))) (.fork (leaf 48929945346057) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)))) (.fork (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))) (.fork (leaf 84628054252200188107194376) (.fork (leaf 84122774184073) (leaf 119307280507029))))) (.fork (.fork (.fork (leaf 119307280507017) (.fork (leaf 119309428007063) (leaf 123317222723171364021371016))) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)))) (.fork (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154))) (.fork (leaf 2080612379) (.fork (leaf 1946378251) (leaf 3959660571))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3959676955) (.fork (leaf 6107160603) (leaf 3959644179))) (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819)))) (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 12550627475))) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 15944730714125) (leaf 33537051025429))) (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837)))) (.fork (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389))) (.fork (leaf 121506572230805) (.fork (leaf 121506572230797) (leaf 121508719730843)))))) (.fork (.fork (.fork (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 17044242358287))) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927)))) (.fork (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895))) (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303))))) (.fork (.fork (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945))) (.fork (leaf 35736342749209) (.fork (leaf 35736342732825) (leaf 123708011454623)))) (.fork (.fork (leaf 123708011454621) (.fork (leaf 123708011454617) (leaf 123708011454609))) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563))) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))) (.fork (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))))) (.fork (.fork (.fork (leaf 55528088969221) (.fork (leaf 29140078338053) (leaf 55528894275589))) (.fork (leaf 88255274414894044026257412) (.fork (leaf 125905692565637) (leaf 125906229436549)))) (.fork (.fork (leaf 126945623549545180858433668) (.fork (leaf 1368103) (leaf 30239724216359))) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))))) (.fork (.fork (.fork (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 88859811120685952352403462))) (.fork (leaf 127005875364007) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)))) (.fork (.fork (leaf 22542605918217) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))))) (.fork (.fork (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898341)))) (.fork (.fork (leaf 59926403964965) (.fork (leaf 59927477723179) (leaf 59927477723173))) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 129361999467265690067828876))) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)))) (.fork (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 34637770743847))) (.fork (leaf 61026049810471) (.fork (leaf 61027123585067) (leaf 61027123585063))))) (.fork (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 129966536164050399005032590)))) (.fork (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))) (.fork (leaf 129968307114531869905174670) (.fork (leaf 1450033) (leaf 62126769446959)))))) (.fork (.fork (.fork (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 106114751783085))) (.fork (leaf 106114751783057) (.fork (leaf 106114751766673) (leaf 92487031319405306755432466)))) (.fork (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))) (.fork (leaf 1482805) (.fork (leaf 33538661834789) (leaf 33538661834773))))) (.fork (.fork (.fork (leaf 29140480991253) (.fork (leaf 64324987412517) (leaf 33538661720085))) (.fork (leaf 64325524299813) (.fork (leaf 64325524299797) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568025198314593222676))) (.fork (leaf 134702859460757) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195880447467618452) (leaf 1499191))) (.fork (leaf 34638307680279) (.fork (leaf 65425170161715) (leaf 34638307581975)))) (.fork (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104730989123407757334) (leaf 135802505322647))))) (.fork (.fork (.fork (leaf 135801968320663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))) (.fork (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569))) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542185)))))) (.fork (.fork (.fork (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593))) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719513)))) (.fork (.fork (leaf 136902151184567) (.fork (leaf 106115288703129) (leaf 136902151184565))) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283))))) (.fork (.fork (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483))) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260044443)))) (.fork (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605))) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759))) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))))) (.fork (.fork (.fork (leaf 69823350956079) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270))) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592289)))))) (.fork (.fork (.fork (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575905))) (.fork (leaf 8657575997) (.fork (leaf 4362543137) (leaf 8657575993)))) (.fork (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969))) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))))) (.fork (.fork (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295))) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 17248559293)))) (.fork (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))) (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301))))) (.fork (.fork (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805))) (.fork (leaf 55530236715013) (.fork (leaf 55531042086981) (leaf 55530505150469)))) (.fork (.fork (leaf 97926681115941660810297348) (.fork (leaf 97926681115943859833552900) (leaf 125907840344261))) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765)))))) (.fork (.fork (.fork (.fork (leaf 125907571875973) (.fork (leaf 125907840311429) (leaf 136617030286623793684693124))) (.fork (leaf 136617030286625992707948676) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 56629748359175) (.fork (leaf 98531217821735768159698950) (leaf 127007486189767))) (.fork (leaf 113812943986823) (.fork (leaf 127007083520135) (leaf 127007486173319))))) (.fork (.fork (.fork (leaf 137221566992414602499211398) (.fork (leaf 1646665) (leaf 48933703852103))) (.fork (leaf 44535120453641) (.fork (leaf 48933703852101) (leaf 44535120437257)))) (.fork (.fork (leaf 48933166948361) (.fork (leaf 57730333810761) (leaf 48933703852041))) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 128106595131529))) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498))) (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 51132727140421))))) (.fork (.fork (.fork (leaf 44535388872717) (.fork (leaf 59929625501773) (leaf 59929625468997))) (.fork (leaf 59928551661581) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)))) (.fork (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939107644646129676))) (.fork (leaf 100344827939109294114897932) (.fork (leaf 121509793849485) (leaf 121509793800333)))))) (.fork (.fork (.fork (.fork (leaf 139035177055746581992079500) (.fork (leaf 1695823) (leaf 61028197556295))) (.fork (leaf 61028197523471) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)))) (.fork (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 131405532717255))) (.fork (leaf 122609439662223) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502))))) (.fork (.fork (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366))) (.fork (leaf 1712209) (.fork (leaf 62127843434573) (leaf 62127843434569)))) (.fork (.fork (leaf 62127843418185) (.fork (leaf 101553310987325458780586000) (leaf 123709085573325))) (.fork (leaf 114912858316945) (.fork (leaf 123709085573321) (leaf 114912858284177))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709085573265) (.fork (leaf 123709085556937) (leaf 114912724066449))) (.fork (leaf 123709085556881) (.fork (leaf 123709085524113) (leaf 102158438020456222074355730)))) (.fork (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 48933972254741))) (.fork (leaf 51132995510293) (.fork (leaf 64327135043605) (leaf 102762974726248130400632900))))) (.fork (.fork (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (leaf 102762974726248130400518164) (.fork (leaf 121510330671253) (leaf 134705007206549)))) (.fork (.fork (leaf 141453323878914215296663700) (.fork (leaf 1777753) (leaf 66526426865737))) (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526426767385)))))) (.fork (.fork (.fork (.fork (leaf 103972048137830297584173128) (.fork (leaf 103972048137830297584173080) (leaf 103972048137830297584074776))) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337)))) (.fork (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329))) (.fork (leaf 136903761928345) (.fork (leaf 142662397276985583665217688) (leaf 1794139))))) (.fork (.fork (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072629275))) (.fork (leaf 138003542139035) (.fork (leaf 1810525) (leaf 68725718556749)))) (.fork (.fork (leaf 51132995575837) (.fork (leaf 68725718556701) (leaf 68725718491165))) (.fork (leaf 105181121531399715726983244) (.fork (leaf 105180088500219139439820828) (leaf 105181121531399715726983196))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 105181121531399715726917660) (.fork (leaf 123709890928845) (leaf 139103322218709))) (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 123709890863261)))) (.fork (.fork (leaf 139103322218653) (.fork (leaf 143871470688569400049107100) (leaf 1826911))) (.fork (leaf 105785658228184424664186958) (.fork (leaf 105785658228184424664121374) (leaf 140202833862863))))) (.fork (.fork (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 123710025212121))) (.fork (leaf 123710025212113) (.fork (leaf 141302345490653) (leaf 141302345474265)))) (.fork (.fork (leaf 145080544100153216701431968) (.fork (leaf 226) (leaf 6913040483))) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339)))))) (.fork (.fork (.fork (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 6913024067))) (.fork (leaf 6913024035) (.fork (leaf 7181459523) (leaf 7181459491)))) (.fork (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))) (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789635))))) (.fork (.fork (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531))) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 15772442819)))) (.fork (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 64328745918563))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237))) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)))) (.fork (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681061))))) (.fork (.fork (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 1892455))) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607)))) (.fork (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227)))))) (.fork (.fork (.fork (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411))) (.fork (leaf 131407143526599) (.fork (leaf 135805190037703) (leaf 127008828350631)))) (.fork (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243881))) (.fork (leaf 66528037642341) (.fork (leaf 62129454227497) (leaf 66528037642313))))) (.fork (.fork (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 136904835915977))) (.fork (leaf 136904835899593) (.fork (leaf 147498100659037338362216616) (leaf 147497805479605312215908520)))) (.fork (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683))) (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989)))) (.fork (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605))) (.fork (leaf 62129722466349) (.fork (leaf 110016824868412175078228012) (leaf 130307497500845))))) (.fork (.fork (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174052606756505026732) (leaf 1957999))) (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071)))) (.fork (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463))) (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203773452495) (leaf 131407143362735)))))) (.fork (.fork (.fork (.fork (leaf 140203773255855) (.fork (leaf 149311710749391465442230446) (leaf 1974385))) (.fork (leaf 62129856946257) (.fork (leaf 62129856913489) (leaf 70926084153425)))) (.fork (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336))) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771))))) (.fork (.fork (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 138005152948451))) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603)))) (.fork (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093))) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528305913909) (.fork (leaf 68727329300565) (leaf 68727329169461))) (.fork (leaf 64328208916533) (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582389300)))) (.fork (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028053) (leaf 139104933028021))) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869))))) (.fork (.fork (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271))) (.fork (leaf 69827109511223) (.fork (leaf 66528440279095) (leaf 69826975162423)))) (.fork (.fork (leaf 113039213253971786519593046) (.fork (leaf 113039213253971786519461942) (leaf 113039213249465437307715638))) (.fork (leaf 140204444672231) (.fork (leaf 140204444672183) (leaf 136905775440055)))))) (.fork (.fork (.fork (.fork (leaf 151729562424653919393988822) (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414))) (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))) (.fork (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825339096))) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624))))) (.fork (.fork (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))) (.fork (leaf 8523849851) (.fork (leaf 8389615707) (leaf 8389615675)))) (.fork (.fork (leaf 8523833451) (.fork (leaf 8523833435) (leaf 8523833403))) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255266907))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8255266875) (leaf 935920755438411884356153589818)) (.fork (leaf 17114833147) (.fork (leaf 16846315739) (leaf 16846250203)))) (.fork (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845))) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019293))))) (.fork (.fork (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460))) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757)))) (.fork (.fork (leaf 139105067180253) (.fork (leaf 139105067049149) (leaf 2089087))) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243663455)))))) (.fork (.fork (.fork (.fork (leaf 69827243663423) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967))) (.fork (leaf 140204578889951) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)))) (.fork (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313))) (.fork (leaf 70926621089857) (.fork (leaf 141304358969537) (leaf 141304358772929))))) (.fork (.fork (.fork (leaf 141304224751809) (.fork (leaf 141304224555201) (leaf 141303956119745))) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4366867) (.fork (leaf 4227333) (leaf 4243717))) (.fork (leaf 4227337) (.fork (leaf 4276489) (leaf 4227341)))) (.fork (.fork (leaf 4243725) (.fork (leaf 4210959) (leaf 4260111))) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967))))) (.fork (.fork (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043))) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975)))))) (.fork (.fork (.fork (.fork (leaf 4260127) (.fork (leaf 4227365) (leaf 4243749))) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369)))) (.fork (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907))))) (.fork (.fork (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))) (.fork (leaf 4292909) (.fork (leaf 4210991) (leaf 4260143)))) (.fork (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683))) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4227389))) (.fork (leaf 4243773) (.fork (leaf 4211007) (leaf 4227393)))) (.fork (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015))))) (.fork (.fork (.fork (leaf 4260167) (.fork (leaf 4276551) (leaf 4227401))) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321)))) (.fork (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4292939))) (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4243789)))))) (.fork (.fork (.fork (.fork (leaf 4292941) (.fork (leaf 4211023) (leaf 4260175))) (.fork (leaf 4227409) (.fork (leaf 4292945) (leaf 4342097)))) (.fork (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4325715))) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4227417))))) (.fork (.fork (.fork (leaf 4276569) (.fork (leaf 4227421) (leaf 4243805))) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4358499))) (.fork (leaf 4227429) (.fork (leaf 4243813) (leaf 4211047))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260199) (.fork (leaf 4227437) (leaf 4243821))) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4227441)))) (.fork (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361))) (.fork (leaf 4358513) (.fork (leaf 4227445) (leaf 4243829))))) (.fork (.fork (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449))) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753)))) (.fork (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835))) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523)))))) (.fork (.fork (.fork (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4211071))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))))) (.fork (.fork (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4473221))) (.fork (leaf 4424073) (.fork (leaf 4473225) (leaf 4424077)))) (.fork (.fork (leaf 4440461) (.fork (leaf 4424081) (leaf 4456849))) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4424085))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473237) (.fork (leaf 4456855) (leaf 4473239))) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707))) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))))) (.fork (.fork (.fork (leaf 4538779) (.fork (leaf 4407711) (leaf 4456863))) (.fork (leaf 4489631) (.fork (leaf 4424101) (leaf 4407719)))) (.fork (.fork (leaf 4473255) (.fork (leaf 4407723) (leaf 4506027))) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))))) (.fork (.fork (.fork (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647))) (.fork (leaf 4555183) (.fork (leaf 4473267) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735))) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4424125))))) (.fork (.fork (.fork (leaf 4440509) (.fork (leaf 4456895) (leaf 4424129))) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4473285))) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4473287))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4506057))) (.fork (leaf 4407755) (.fork (leaf 4440523) (leaf 4489675)))) (.fork (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525))) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4489679))))) (.fork (.fork (.fork (leaf 4538831) (.fork (leaf 4407763) (leaf 4473299))) (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533)))) (.fork (.fork (leaf 4473301) (.fork (leaf 4424153) (leaf 4473305))) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693)))))) (.fork (.fork (.fork (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779)))) (.fork (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4424169))) (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 4424173))))) (.fork (.fork (.fork (leaf 4440557) (.fork (leaf 4407791) (leaf 4456943))) (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4456951)))) (.fork (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4473337))) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))) (.fork (leaf 4555259) (.fork (leaf 4407807) (leaf 4456959)))) (.fork (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235))) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040))))) (.fork (.fork (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))) (.fork (leaf 11543085067) (.fork (leaf 11677319179) (leaf 11678081070)))) (.fork (.fork (leaf 12080734260) (.fork (leaf 12214951990) (leaf 483339))) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))))) (.fork (.fork (.fork (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859)))) (.fork (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 14362001419))) (.fork (leaf 14362435670) (.fork (leaf 745483) (leaf 1794059))))) (.fork (.fork (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 876555))) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259)))) (.fork (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1990795))) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 9663832080))))))) (.fork (.fork (.fork (.fork (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152))) (.fork (leaf 10939924496) (.fork (leaf 94567664025616) (leaf 95667175669776)))) (.fork (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 9664159760))) (.fork (leaf 12550537232) (.fork (leaf 9664225296) (leaf 13087408144))))) (.fork (.fork (.fork (leaf 109960827043856) (.fork (leaf 112159850332176) (leaf 116557896908816))) (.fork (leaf 117657408552976) (.fork (leaf 9664421904) (leaf 14698020880)))) (.fork (.fork (leaf 123154966773776) (.fork (leaf 9664552976) (leaf 15771762704))) (.fork (leaf 9664618512) (.fork (leaf 16308633616) (leaf 136349106503696)))))) (.fork (.fork (.fork (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739))) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 11543928876)))) (.fork (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796))) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347))))) (.fork (.fork (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))) (.fork (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))) (.fork (leaf 13691412556) (.fork (leaf 14227767315) (leaf 14362001427)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14362501206) (.fork (leaf 745491) (leaf 1794067))) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 15033171987)))) (.fork (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139))) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 942099))))) (.fork (.fork (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 10200834072)))) (.fork (.fork (leaf 10939990040) (.fork (leaf 94568200896536) (leaf 95667712540696))) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680)))))) (.fork (.fork (.fork (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688))) (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 116558433779736)))) (.fork (.fork (leaf 117657945423896) (.fork (leaf 10201292824) (leaf 14698086424))) (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248))))) (.fork (.fork (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616))) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203)))) (.fork (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868))) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628))) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 14362001443))))) (.fork (.fork (.fork (leaf 14362632278) (.fork (leaf 745507) (leaf 1794083))) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 15033172003)))) (.fork (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403))) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411)))))) (.fork (.fork (.fork (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688))) (.fork (leaf 95669054717996) (.fork (leaf 11543207980) (leaf 12550766636)))) (.fork (.fork (leaf 11543273516) (.fork (leaf 109962706092076) (leaf 112161729380396))) (.fork (leaf 116559775957036) (.fork (leaf 117659287601196) (leaf 11543470124))))) (.fork (.fork (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 136350985551916))) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 11677425710)))) (.fork (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934))) (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 116559910174766)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117659421818926) (.fork (leaf 11677687854) (leaf 11677818926))) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 136351119769646)))) (.fork (.fork (leaf 100067638165556) (.fork (leaf 12080144436) (leaf 109963242962996))) (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 12080341044))))) (.fork (.fork (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 15772057652))) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836)))) (.fork (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 109963377180726))) (.fork (leaf 116560447045686) (.fork (leaf 117659958689846) (leaf 12214558774)))))) (.fork (.fork (.fork (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 15772074038))) (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923)))) (.fork (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13691740236))))) (.fork (.fork (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 14362001467))) (.fork (leaf 14362828886) (.fork (leaf 1794107) (leaf 1531995)))) (.fork (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 1532011))) (.fork (leaf 1925307) (.fork (leaf 1532019) (leaf 1990843))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691))) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))) (.fork (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 14362001475))) (.fork (leaf 14362894422) (.fork (leaf 745539) (leaf 1794115))))) (.fork (.fork (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 15033172035))) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 942147))) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851)))))) (.fork (.fork (.fork (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 112163608428616))) (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 13422518344)))) (.fork (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416))) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424))))) (.fork (.fork (.fork (leaf 136352864600136) (.fork (leaf 116561923440716) (leaf 117661435084876))) (.fork (leaf 13690953804) (.fork (leaf 123158993305676) (leaf 13691084876)))) (.fork (.fork (leaf 136353133035596) (.fork (leaf 117661971955796) (leaf 14698578004))) (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 14228021332))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16309190740) (.fork (leaf 136353669906516) (leaf 14362042454))) (.fork (leaf 14698594390) (.fork (leaf 123159664394326) (leaf 14362173526)))) (.fork (.fork (leaf 15772336214) (.fork (leaf 14362239062) (leaf 16309207126))) (.fork (leaf 136353804124246) (.fork (leaf 15033172059) (leaf 15034179680))))) (.fork (.fork (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 1925339))) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875)))) (.fork (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 15033262176))) (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056)))))) (.fork (.fork (.fork (.fork (leaf 136354475212896) (.fork (leaf 1990763) (leaf 1925235))) (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16643981427)))) (.fork (.fork (leaf 16644989048) (.fork (leaf 97) (leaf 13087318147))) (.fork (leaf 9329238147) (.fork (leaf 90719172731011) (leaf 108312969388163))))) (.fork (.fork (.fork (leaf 117877573070759544562450567) (.fork (leaf 118480929112868742923075716) (leaf 118482109776551452888604806))) (.fork (leaf 118482109776551452888604804) (.fork (leaf 94018647187587) (leaf 81000833945388945089052676)))) (.fork (.fork (leaf 95118293049477) (.fork (leaf 112710479093893) (leaf 112711552966797))) (.fork (leaf 119690002524450360552145028) (.fork (leaf 119691183188128672001376388) (leaf 81604190059559036492267526))))))) (.fork (.fork (.fork (.fork (.fork (leaf 45631544647683) (.fork (leaf 116008879808643) (leaf 46732801122309))) (.fork (leaf 83418980732527781374738436) (.fork (leaf 117108525670533) (leaf 122108149311589196837830788)))) (.fork (.fork (leaf 122109330011296305306026116) (.fork (leaf 18143619768341) (leaf 48930482233353))) (.fork (leaf 119307280490633) (.fork (leaf 119309428007061) (leaf 6107144219))))) (.fork (.fork (.fork (leaf 2080595987) (.fork (leaf 1286173) (leaf 51131384569883))) (.fork (leaf 124527476834463938610626700) (.fork (leaf 18144022454287) (leaf 52229017165851)))) (.fork (.fork (leaf 52228882915343) (.fork (leaf 55528894341157) (leaf 126945623585573977877397636))) (.fork (leaf 56628540203047) (.fork (leaf 56628003266567) (leaf 127005338427527)))))) (.fork (.fork (.fork (.fork (leaf 127005875298439) (.fork (leaf 59926403915789) (leaf 131404458746027))) (.fork (leaf 93091568007182266614972436) (.fork (leaf 103915996995733) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 135802505322675) (.fork (leaf 138001260109979) (leaf 106115557138589))) (.fork (leaf 139101174472861) (.fork (leaf 69823350956063) (leaf 4362575921))))) (.fork (.fork (.fork (leaf 4362543153) (.fork (leaf 124808731320451) (leaf 97926681079912863791333380))) (.fork (leaf 117111747322053) (.fork (leaf 125908377247941) (leaf 117111747289221)))) (.fork (.fork (leaf 136617030250594996665729156) (.fork (leaf 98531217821732469624815622) (leaf 59928820162629))) (.fork (leaf 114912724033677) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109791426989293708) (leaf 100949364644900102929465414))) (.fork (leaf 100949364644899552838074382) (.fork (leaf 131406606508239) (leaf 122609573945487)))) (.fork (.fork (leaf 113813078204559) (.fork (leaf 131406606491851) (leaf 122609439694991))) (.fork (leaf 131405532717199) (.fork (leaf 119311307415701) (leaf 134704738771093))))) (.fork (.fork (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628))) (.fork (leaf 141453323896928613806145684) (.fork (leaf 141453323896930263274913940) (leaf 67626072694811)))) (.fork (.fork (leaf 138003676356763) (.fork (leaf 138003407790235) (leaf 105784551419033653416149022))) (.fork (leaf 105785658228184424664186910) (.fork (leaf 144476007398866557538582686) (leaf 141302345490649)))))) (.fork (.fork (.fork (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960))) (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100152117189804192) (leaf 7718363235)))) (.fork (.fork (leaf 130307497681093) (.fork (leaf 135805190037671) (leaf 139104127590605))) (.fork (leaf 139104127590573) (.fork (leaf 139104127393965) (leaf 67627683438675))))) (.fork (.fork (.fork (leaf 67627683438643) (.fork (leaf 139104933028069) (leaf 139104664461493))) (.fork (leaf 139104664330421) (.fork (leaf 151125025727869210456785076) (leaf 151124878140404171691163828)))) (.fork (.fork (leaf 136905775554793) (.fork (leaf 8389615731) (leaf 16980599003))) (.fork (leaf 17114816731) (.fork (leaf 139105067180221) (leaf 153543024963568506460930236))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204578889919) (.fork (leaf 4260119) (leaf 4292911))) (.fork (leaf 4276535) (.fork (leaf 4276599) (leaf 4407687)))) (.fork (.fork (leaf 4407703) (.fork (leaf 4424093) (leaf 4440477))) (.fork (leaf 4522397) (.fork (leaf 4538781) (leaf 4473253))))) (.fork (.fork (.fork (leaf 4489643) (.fork (leaf 4407731) (leaf 4407743))) (.fork (leaf 4489663) (.fork (leaf 4440517) (leaf 4506061)))) (.fork (.fork (leaf 4407775) (.fork (leaf 4440547) (leaf 4440565))) (.fork (leaf 4456953) (.fork (leaf 4424189) (leaf 4440573)))))) (.fork (.fork (.fork (.fork (leaf 4489725) (.fork (leaf 4555261) (leaf 12080021515))) (.fork (leaf 13691347020) (.fork (leaf 1138803) (leaf 11677319187)))) (.fork (.fork (leaf 15033720928) (.fork (leaf 100067101294636) (leaf 14698250284))) (.fork (leaf 123156845821996) (.fork (leaf 14698266670) (leaf 123156980039726))))) (.fork (.fork (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 112162266251316))) (.fork (leaf 14698315828) (.fork (leaf 14698332214) (leaf 876603)))) (.fork (.fork (leaf 1925179) (.fork (leaf 942139) (leaf 1990715))) (.fork (leaf 14698512460) (.fork (leaf 14227824724) (leaf 123159530176596))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 39, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 43] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 39 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 1 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨extraU1, (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide))), (sz.lift (by decide) (m.upC 11 0 [15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 4 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 4 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xa9c029d0e4e832701274313b044e004e87c741e380e3b86c702c74063a1d1c0d1d028ec3238123a011d0f0e070ef030e0d0e828740438383a0c1d810706074103a001c1fedc1fd80fda1bed05f601f6c3bd81bda05ed0cf604f6f807b07bb41dda06ec1aed0576c05d839da0ced02760c76e08ec00ed0fb683db01db436db05b601b6875b41ad80adbc32d812da016d0f360736819b61a6c0a6d0136871b031b702360c36821b400d83f5b07d603d686eb41758075bf0ed606d6816b43358135a01ad87ab03ab40d5a1aac0aadc0558395a0cad02560c56822b600ac1f2d079681cb06cb782cb00cb43a5a0d2c052d0c96c1258025a1e2d07160316e1a2c0a2d0116870b030b6042c182d0416800b07f37c1f980f9a1bcd05e601e6877360dcc05cd0ce68273007370f66076681b343598159a02cd873303334099a18cc08cde00cc1f4d07a681d306d34169b01a60ea6835340a98329b8253005343c9a0e4c064d869302934049a1c4c0c4dfc0898309a084d00260fc683e36078c1b8d05c680e30763706c602c6866341318031a1e8d83a301a34351a0a8c028de1c8c0c8d0246862302234011b0f86078681c343618161b80c3074341a1a050c190d8243004343c1a0e0c060df0d060506808343818181a040d860302034001a1ff40ff5c0fe837ea0bf501fa0efa837d605f419f504fa807d07bd783bd01bd435ea0af402f50e7ac19e809ea18f5047a007ae1f740f7503ba86dd02dd603741d7506ba815d065d7e097401750f3a839d019d434eb053a013a871d418e808eb861d021d400ea1fb40fb503dac3768176a03b50eda06daf02da0cda826d403683d6a0eb581ad06ad4156a02b41cb5c1968096a18b5045a005ac3e681e6a07350d9a059af80cd074d41a6a05341935049ac02683c6a0e35031a0d1ae0a3402350e1a830d010d4306b041a001a87f541fa80fabc37a817aa03d50eea06ea8175619d409d500ea87b503b57036a0d6a82b5405a839ab066a026a8635411a801abfc3ea81eaa07550daa05aa80d561d540d5502aa86550255700aa0f2a839540ca834aa0a5580950715418aa04541855e085400550fca83e501e54372b05ca01ca876541b280b2b866502654032a1e940e9581a506a54152a02941c95f064a024a862541128012a1f1583c501c54362a0b140315c3a281a2a05150c8a048a804561e140e15030a868502857808507054182a04141815040ac00283fca0fe503f20df2e0be403e50ef283790179619e409e500f287b903b97e06e41ae5057280b90739419cb02720c728239401c83ecb83d901d9436ca0b6403650eb2c1ac80aca196504b200b2f0f3207328199434c814ca026587190319408ca18640865c00c83f4a0fa503d20dd2c1748074a1da506d202d2f866902694034a1ea40ea50352c3548154a02a50e520652e04a418a50452802907c941e4b03920d9282c9406483a4bc1a480a4a192504920092878960e2406250d128289008970e120612810943048104b00120fe283f140f88378bf82f100f143b8a0dc405c50ce2c1388038a1ec507620362e1ac40ac50162873103314098b0c620462803143e881e8bc0e88368a0b4501a20ea2835160544194504a280510791707220322869141488048b0e220622811143088108be00441f8507c281e106e14170b01c20ec2836140b08330b8261006143d0a0e8406850d42c1508050a1c8506420242f0c420442802143e081e0a070586c102c14060a1d040d05c0a08320a090500820f02c1c080c0a1a0505020102fc3808180a04050402000287fe60ff807f90dfc82fe00fe70efc06fc817e433f013f201f987be03be40df21af80af9e02f81cf9067c813e063e411f3007c0fbc83de40ef036f382de00de43af20d780579865e025e402f21e780e79f033c0d3c829e404f038f20c79811e061e410f200781fb9c1f700f721bb905dc01dcc3b701b7205b90cdc04dcf00dc0f5c83ae40d7035720ab980ae072e4197204b818b9c117001721f39079c039cc3670167203390e9c069cff814e064e4127201381e39071cc0c7034720a39011c0e1ce0c3804390c1c820e000e43fb307ec03ec86f6417b007b3c3bb01bb205d90cec04ec807661ed80ed9036c86b602b67016c0e6c8336409b031b3046c006c87d641eb00eb3e1b580b5901ac8756035640ab30cac04ac805643cb01cb381960696414b202581c59062cc08b030b20859002c0fccf07cc03cc86e64173007321d99836601664333209980199c3d301d3206990d4c054cc053039320c99024c0c4cfc113001321f19078c038c86c660b1803190e8c8346014670c8c048c804643c301c32061986860286404321c180c19e04181819040c800607fa41fd303f40df482fa407d03bd3837a017a433d209e801e987ba03ba40dd21ae80ae9f01740e74833a409d031d208e9803a07da41ed207681b69c16d006d21d6906b402b4865a6096801690f34839a019a7869a029a404d21c680c690234c30d010d200690fd407d4e07a81ba905d480ea076a60da805a90cd4826a006a7f0f54075481aa43550155202a9872a032a4095218a808a9c01503e520f2903940d9482ca603281d290694814a064a7824a004a43c520e2806290d14c145004521c2906140214e18280829001487f203f2607c81bc905e480f207727c1b900b9219c904e400e487b260ec806c90d6482b200b270e640664813243190119200c987d203d240e921b480b49e03481d4906a4815206524129300a40f24839240c90349382920092438920c48044986120212400921f880f89f81e206e24171203881d8906c4c0b103312098900c40f44e0e8806890d4482a200a243913064402448622411100113c3e101e1207090d84058480c261d080d09028486420242700840f04838240c103413050401048702418100813e18080809000487fc03fc40fe30df805f880fc43be01be3817c067c413e201f01ef10778c0de035e20af101780e78f06780278863c411e001e21f7183dc01dc436e20b700371c3ae01ae205710cb804b8c02e03ce20e7103380d38ff05380138871c418e008e21871821c001c43f620fb007b1c3760176203b10ed806d8816c619b009b100d887ac03ac781ac06ac4156202b01cb10658c0960316208b100580f98e0f3007310d9882cc00cc61d300d310298864c024c7c02603c620e3103180d18828c602301c310618810c060c70418001887f441fa00fa21bd182f400f443ba20dd005d1e19d009d100e887b403b440da30d68056880b4439a019a381340634411a200d01f5183d401d4436a20b500351f8754035440aa21950095100a8c3ca01ca206510d280528e02501c51062881140614410a300280fc883e440f203723c172007221d9106c802c886646099001910f4883a401a470d48054880a443920192302480c488224401203e23e0f1007110d8882c400c443a230688028886444122002238784038440c221a100a110108c3820182204110c080408f00080ff083f840fc037c20be180f8077841bc205e019e1c13c003c21ee107700370c35c015c202e10e700670fe04e018e10470803807d841ec303b00db082d8406c03ac383580158432c2096001610f30c1cc00cc21a6105300130f0e3006308118430c010c2006187e803e840f421ba00ba1c07403b420da102d00cd0c134003421ea107500350f86a802a8405421ca00ca10250c3140114200a10f900790e07201b21059080c8074841a4302900c908248402403c43c1c400c421a2105100110870860c2004210c108208000870fe007e081f043780178301e00ee0837040b803383f04e000e087b041d800d821ac182b000b0439820cc004c1c3180118200c10fa007a081d061b400b4101a0875003507815006504128201401e410720c0c8034820a4101200e20e0c4004410c208210001061f800f8103c086e002e07c07003b020d8102c00cc08260601801e81074081a006a070540014087204190009030c400440802043e001e03c0e0036020b0101800e80834060500190104808040078070700030086804140004030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1563042e8350c59521de29e54c564411912ca98f928580c3d060a390f558c2a615a61df29054c780c121a1d829794c20041312358912f887824121227c905698262c14561d6b048e888a42cd61e6b04b587b4c2ba60bd305758322c109631489114c20042ac60863042e859741a861de30b0187a0c2b5615d30fc58c8224f93080104c48558c1a161f0b05c587aac2f560a6b16848218c3b12172505b885d94130215790f0985ac42d8217c50ee185cd41a6a0cfd0486833543d06158b0b0187b4c16d61de293a4c558c2b660bb30bd982b4c2ba61fd30f55829ac3c5608eb16784c5265e12094905b8826042d8226498b9a834d4121a0cd49924c28e444931e5905cc4f12610021f3106588260410aa16a1069a4c12669120c031fc4c558c196616b304d982b4c2ba61fd30eb5856ac2ad62a889ac4c26243b5215a904a44a6262ac615b30bd982b4c3fa61eab0535823ac55131e831944c7e8c10c61e231644c284c3bc5348986598ecc4136620f10fe9821742ad608629784c26242ac60ac90b6485d943e4a1de306a18dc425a130801065987c2c2d160b8b05358218c581215d30ec5878ac123a165d1904c5cd41a6a090d1bd84b026100209890ab182ecc2ed609490ed48242415921f31065885d9413021f250b508778c1a6a0d43042a497c61002096105b08260263e3156306698274c2fa60ad30ae987f4c3d560a6b0bb5824ac59e30863048e893c610ba0d431478c7a0c61e316030ef1483c62ac60cb30b59826cc15a615d30fe9828ac3ad615ab0ab5824743d0608630b018c5c61a861de290b8c262419660a6b0f048218c3b521f4304a48247417662c718ae9878aa68e31eed15d08340c7a61287185698574c14561d6b0ad58ea826f6316a1066a49ec62b7a09bd0fef4aec63d6633b185e98212a4763091d0fa18218a5b631d631b5885ae43f323cb10f7682c0c141a173d0b9c4dac63dda22b10581828342e7a0b389158c758c796334b11658c21b4102534b1860085c0c141a0a610aea4c2c62bfa17e9056c4fcc6100209d30bb989cc6514209809d98c247456630ad305154ccc63d0623319028879aa7a630b3d05294b4c6132a091c9a98c2b4c14d525318f7682cf4127a17f49898c758c11063ba09f18c295415aa0cb49b18c574c4c6317730acc4e8c610da27109518c31b4180215891fe8833843dc2164105f58e3442fd6165b04644ff462b1229d1136085bb42d1208070b03827ac10360c5b054d823242e520bd094e8c56243ac62ad104648256c143615471d68c21b45d212ad18ac482aa411520bd10b448326c49a317eb0bcd4e3463ac61eeb05f5827ac2fd608070f238bb824ea31eed051e830f414a533519b2087a242f720af90ab84d5463ac60c5b04ad827ac14361f3b04038551c142a16ed04368cf8254a3086d11f04c946166a22518ad58574c3f152c5185b687aa268a3091d047e82e0a70a31d9905c18c1462ee620518ae9856aa7f23321105238551c13d60a1b0f8d8256c7cc1239184038f6465a8208c896c8c232418b6095b04f58286c100e15470b768ba463ada08129b48c24fc3b220ace9d48c56243ac6165b065d8281c3c8e08c90b7685aa42eda0a151048c5a4c10253f118bf5832ec142937118fbe85c4a4e2315890eb187c6c153609eb040d8316c148e160704648204c2eda16ec9088c2cd42b320c4b0fe9823ca4c2317eb064d4e846134a08129508c31b4193d32118469831b4127d3c118ac48758c43c216ed043688f8411920c5b04ad827ac14361f3b0aa38285467c30c53040948f862b121d630bb685aa410260a1505238c78613d61f3a90f0cd3842b113ee19d70856225dc316ed043689b862eda08129d70c326c2cb60a070be882324155216ec9a70c201c2c0e1e0704f58206c14360c5b054d85aec119217d106548285266c31eed068387e1c2f3a35618b31828f412c5396184f58576a52c31589064d8596c7cc338810be84b986131217650f148202274c308d30fdf4a9862ac63f411a9082e0a78c31d6b0569875cc133124618f6982fcc107128618bce821642db20cdd046c4be863c5615d30bb549e8613d608069dd0c7c4c17f92ba18eb68340c141923a18ab18334c534229209ad0c558c2b66222114d0c2b4c18fa0a7d1bc04fa863dda1d5d046e8258a4d431f25041c4ea867e822f209550c247419aa37410b154f2861002340104c44d286136a16749250c2e642cb21d989450c58642b3130a18ef5830ea414309eb1f90c7bac2c812f218ab18cc8414fa252118608778a6643156304c18760c18fa352184a98778a4a431563053e8cf025243156306698274c2fa60ad30ae987f4c3d56176b04958bf02444315630ad982ecc2f660ad30ae987f4c3d561e2b04758bf067e821de304a98c3043b0633c1860182472478309890fff8207c10fe094892e0c2db4119139c18b7682db463830c6d0464487062b120ba90bd4823226d830c5b046449b063b36179b04f585fac148e0a071660cc4042dd934c184c48558c18920a490ef14c30612a61f7d05c14fd063ca616030ec14dd063da6158a93a0c29c42c813b418f69826aa56830b99041c4cd0610a2098091a0c23243e362d4184f58316a6a83091d04c0824ac3fa617d298a0c23f414e92141847e8260a7c831e471880889026c830c0105f585e6c2c821ef10b44489061936165b05038d10610621fd10ac485bb4155220418fe4823227f030aa504644be0613d61eea9bc0c7aac1305278185c2826f43b312b8184e2832142ec92381860082fac2f3616890f4487bc453030c710b204c60611721fd890c0c558c19723c810b628778c2ab217991940c7c942c0616389e40c5bf43b8a1f589a40c596c49031fd11c40c2d44119128818464879442c8120818f1687fbc14fe097f188049c062b121d630b2d832ec3c8e3101050a87a94134a390184648a40614da08129880cc0043ac52101860082fac3fb60a3b0b2085ee418e20cf89900c20041312172f05578d0061302094904e98574c1765300185a987d4c1025) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fff0b2e83174618a08630535859ac3cd60ad30f698574c3ad61f330fe582bac191608cb0ad58bc243d061e030b018778c7baa0b0d04ca8a0927bab0b9505da8ff14176125d584008340416e2371498eac7bac17d609eb0bf58201c3c8e2cc09d6ac2e6463012ad58400826242ac634890f04824243e620ac11b8a858a42ee23355042e87df4412a3b5584318eea440713355952a8350c70aa1fa31f2a8580c3d0629558ad58c5562ba621558bb9876627cab15630ef18228c16d63a558f69831aa54ab080104318de542ad60ac10fe98bd9248ab2c790bb24e15614d61e6b05698574c3ad615ab19d44de5610c6155d0b3587b4c165533958fff821fc2b1a16de96cac7ffc151a0c8d04ef4e656131227651d8a8da542c921e491dd24da56662a329504008839413013295840082b045e2a098b17224d2562b12165b0bbd8232416a2080c904ac217419fa2504978ac2b4c4309371584c489d2412913b158686823f463c9331584008262441ca0981108a87e24109215a91a4482422422b3b850ab18218c1a86085d0f2e8c7941a1a3de5065985acc15a615d30eb5856ac3d0616031bf285afc3bc537e584c48558c2a8a1d450ba285e2466c93de58484858243f4a0a650ed485afc7dc931e58b9a8879644a20b829f72c26242ac62ae50ba289d245e512ae58ab18d39415a62c9905718cd9269cb08330f1987bcc1382284506484839619a63f250b694bd96136609089bb2c7b4c2a9527658486882a444a2173499b2c200419a60d330ef98262c10d609811fd287e8c10c6085d0f2e8e19440ca1609055987b4c1866093304f9827043ab20c909c32c7f6410721e030528481962ff208a29fd2c79ac12d615d305e989612774b080104c48c7c44e92348917948204418221601068082e2477523b25048487e945b521e0318528eaa410c60a6b04b582b4c17a6098b042589ea2614b1d6b05b58fc9615a61ed305c58562c4f513b25969282b4c664b1733053588ea410c52d258ab18262c3ad63aa90ef18218c3efa166b0f35825ac3da615d305e987ccc3f960aeb0ad58212c415237a91412c7ffc176209ad1fe2c27142e252fc593e28c6e45b5127c58ab18580c4a422fa10ef148f163be60a2b1290828e26b8b0ad319a24971615a61eaa9ce2c29ac2ad60ad30fe9856cc136628c49b62c200413120a810518858c418920a490beb828dc4e7124c594c48fe24518b358904844c3162cba0c5d043188cc4170537458fd1820f414d60ad30b954cd163ae6159891a2c7acc17a61f730ecc4d5162bd61deb04cd4e5163da60b730ecc4c5163fa2083105a88f2a25c8b1d990bb9823cc2ba61fd30ad58312c53093c458eec85662588b15510b204d11617d616409222c2b4c3ae538458fb88228a508b080105ac875643e820a6504844de1615a60cb293c2c33c43c113b858535879ac12d60ad30ae982f4c131625858ad58212c530b0d35105483352430b1d730ecc4fa1610020ca10f5087f624d0b08a1041c4ea16123a25210fee820e2450b1f250b0187a0c3d561dab056982f4c2b660a8b1ac485d925e0b1563067985bcc15a60bd30f5587dac51e13d058ab18784c3b8a2505843182e6414d60ad306794841611920a1518f08316a6c0b09eb0f8d498163ac6095b050d8551c596122058ac4826e43b2208310f8d827ac18b631c09802c2b24129120058ab1856cc2f660ad30fe987aac14d608eb0f418218c5bf316030f098778a4bf3177104a44e7e6180215891a7c827ac3e3608310fe887a4416a215510464859042cb62cf98bf582faa69f325790ac4493e63ec20d350fc58312c2ba61fd30ad5823cc4ef31e831dbcc5f642b312b7998808285266f30c4b0fe9823cc3b312d79845187e8a6af308550f1a495e618b6155b04648c5e616da0b510f544f9e63f4a15a91ac4876cc3da60b3305f98294463013c798b148294258f3092506784d1e61266087304f9857243ab20890903cc26242e4a0ba504a485b242e253bb984c4830e410720d2905284f6e6180631b9053582b4c3be61e19061c4c6e62ac61fa3043185f743c460c390ef982fcc15a61ed3151c82dac591134b98ab18334c13a60ad30ae9829ac5472176b19444dce615a60cd2939ccc1242c113b39949c827743f460a6b0ab582b4c3fa615b304d9884e2527329891fc4884e66b121e089f1cc778c3c4617929b1cc78a42ec9263984c082dc412912a398f55829ac3d0609dd0fd14b0e62ac637d90f41827743ffa1fa3101cc778c14d62fd98569875aa6fb315630f55856ac15a615d30eb5879ac3bc61e230fd1497662c520a389cecc20042ac60d43042e859743cba08c313ac897c47cb2315904c085a841a6a0b8b0fc58212c15a615d305e9875ac2b56096b12ac49d662ac60cd304e982b4c2ba61eab053585dac4ab31e831cacc7e8c13261de298acc2004140239989f2cc558c7f320ad30ad9875ac6b121de30f0485acc136615d30fe9856ac2ad61e8304c987e8a7f331563065987aac14d61e090f4187e8c6b1209930bd98778c3fa608ea9cccc558c5c322719164c82b4c17161eab053585cd41a6a1e830fd18243457d12c9984c4856cc1316358904a4878a42eca0c8b0ae987e2c4c9127198ab1876a43e620909065985acc15a615d30eb58322c2b561de30bb282e4c3d052e1984c48299468320ac90f648242413820ab30f69830ca68331563137487a0c1706090d1af482b4c17160a6b069a87e8c57d30993066a8778c2b161ed305b54d7a62ac6098b05558240c13260cd50fd1834d46762096a9374c20043d5609ab0ad582b4c3da615d30679827cc161616b30bcc85f1412121f4105ac4dda6100209890ab18247414561e2b049582b4c2ba61fd3065987c2c2d160b8b0bd5829ac176617d304318d6244be21e0904848f12412921e2905b885d9413021e130abc85ac43b8537a984ca89ea619aa0d349dd4c7c942c062da899d4c93c42ac523a98fa18230c17612da9851c877cc17e60ad30f6987aac14d6162b0f418daa610c626a9842e824727553) (ReplayFast.packedGroup 6 0x17dd0bc94bf8e5ac631e31fee8f78c15a625a30fbe8fd8a7bc715630f85829ac2eca08630f928b22263c708010ab18344c7ec60ad30bd5829ac10c61579042e8770c4f8a16b110718d2e463721f2104c04838e51462a9c9fb1c26242ac615b30eb58968c12921de304f6858a477512d6384008262440c6200504a482dc42c52177116548b18c15a60cd312d18260413da16c1156a4b18e2ac60a6b151c87e8c10c61e131f2a4818e2ac63fdd11428778c6d460d4312d18ce8e15a61f0b151c85d942e4a371492d1c26242b661df30515825244a42172512ec4da8e10c60a6b0b35879ac15a61ed30ae9856cc15d60c8b103c85d92514708010ab182c042e022123063e829f411c61e830f55856ac15a615d3043585acc3cd61e091c2287e8a42470801048e8c1241456162b0f0482b4c3da60aa10fb887c8414d60bf306358ca045af13023840087ffc7a061e151f618aa742cd21e690ae387a5c3bee088f0b4787a3c131e0b8f173e8d5f466853ec38400826242ac608810408830442f4e0b89048e8c12477520a2b0f158242415a615d30b99829ac2ed608630ef1831344eb933438400826242ac61fff154e829a42cd21e690f4b8223c2d1e1e8f05c78b9f43b122b7d0f928f60c5086086305098778c5fb231f49421c558c14d6166b1ce282b4c3da60cb10eb587a2c67071de3057e821527b0738510ab18f20c738a09090431832cc15660ad30f69875ac3d161de305a18584c5dfa1f949e41c32c44e06090e9a41c558c10c60a6b0b3582b4c3da61d6b057585c4c3bc5270385d68583c1a1a1f951ca287a2a7a07080104c487ffc73ba1e810534859a43cd21ec70ae387a5c3bee088f0b4787a3c131e0b8f173e876246afa2b7d0f92824945e2a156304598292c3ad61de31afe8218c2ad61fd304d989e126bfb1563050982d0c2c26090f1b7e8fbf6468a0908977ec343468f136fd84c48332452aa30fd0f414cbf610760c3b04f5877ac18b60a47045d8870456f130fd8f01826d442aa15d30ea5855d4175a160e95bec5d943e160ad30699877cc70c9357d84c48558c174a0ac905e282424557a0cb2973ec262440fa08630535855ac15a61fd30ad9877cc136609490f0485c942c521fd8903ec26242ac621bd0484832cc2d660ad30ae9856cc3be61d6b0645825242e4a083916fc85d92437b156311ee8f0f4174a1579165e8aaf615a61df30eb58c3c410712cbd84c48558c19660d0b0f55878242f8a353d0ef182dac11d61ed30fe982fcc2f661fd90b14825226a7b09890ac487a4c2c061e83041c87bf417e6160f0f69898143b66094906148c702787b15631fee8778c3e4a16030bb2820e461521f0a9feec26243ad608eb056987f4c3e1617b31b3648f762ac60b430f0985d0c4ada0bb09ceec2004131215631dae8320410220c110bd382e24123a30491dd4828ac3c56090905698574c2e660a6b0bb58218c3bc60b4313aec5d0c17613b5d8400826242ac62a9d048a8c2741a6a0b8b0bc587e2c10960c4b056987b4c2ba60bd30fe9856cc10d60b0b0fd58322c2b561eb304b5823cc3c1209090fd18218c533a09490b9285dc42eca08a30f09855e42c0617c5129687a0a533b09890ab1832c411620ac90ee185d94142624f8954ec20042ac6098106698c7c415a60c7d053e87aac3d05309d8400826242ac61fff068a82c543f3e0c5f14268cb3471da37ed18fa82b4c3ad61de30f928e0742eca0ac90f628571412120ab30f5987b4c17a61e730fb98907617d21d989c0ec222c19161ed30ae987eac2d663ef49bf6c558c14260bc505a18584c153e26ed04c483324175a089f0aba8552c3da60b730445826ac49d926ed848485acc3d6615d305e98322c2b561f731276c9de42ec938ed84c48558c74da0b430f0985d0c4ada0bb10484832cc2d660ad30ae9856cc1916366c92b6c26242e661f33056987b4c2b66088b1b36c25242e4a17649d36c26242ac62fad0ef1875ac11d60ad30fe9832cc14d617b30f048fc343f452fad84c487ffc3e4a160317968242419660ab30b5987acc15a61ed30ae982f4c2b660cf30ef982c2c191608cb0ad587dcc129217650f418892414720c510586876643dfa09790be24bcb6725a0ad30eb98342c3e161eab0bb287a0c2af217c51296c25643b31392d84c4856cc19e61df304a48e0b4450a1e831f2c856ac2c5215d3051c85dcc17320a590ecc4e0b6131233cd0bb28322c2ba616b30bb9878242c5224a1051c4cf3613121fff0abc8892414721629062887824156616b30f698574c161608cb0be287bf4161932cd84c48558c10c60a6b0b35879ac2ad639c5056987b4c2ba61fd30459856cc19e61df30eb587ccc2b960c8b0ad5826cc3c12344d04a485c942c52176519268778c2c0632490f414c9362ac60b1304e2829341761344d84c487624159224549426c558c7d1a08630535879ac12d60ad30ae982f4c3ad60c8b0ad587dcc17061d831fa08778c1a263b790bb24fa3613121563137a8c0346e1a0ad3065987aac14d61e091fa087e8c3bc608eb0fe985ecc7e1b09490bb88f9526e1b09890ab1856cc3be61d6b04a48778c2e4a16031fa0826ac2b561dab0f698574c17a60b0b0b5985dcc15161e09048485d942c521579051c8766414b217c49806c26242ac631f50569875ac3bc61f251fa0856ac3b5615d305e985acc15160909056485d9263eb0cb30bd58fbd612120cb104588770a4deb156305a18584c14260a9f05c1826ac3da6154b053a82eb4113d30f5840088e8413013f7584f6857b43bda0bed0bf68db142d7e348918f8878241212293513da8200413120d010fb889754159230750431829ac2cd61e6b056987b4c2ba61d6b05758322c5e11307586a18217470aa22851f2a87e8a4f6b080104c482604732a1fe104088304414220b891dd48ead411861f431d5482ec43ad60ad30b994ead62ac61fff0431829ac2cd61e6b056987b4c2ba60a2b0eb587ccc2a9608cb0ad58bc843bc61f7d1bca87a0c3c060b0d0aba894d6115a1ee905d84a4d62ac6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x176b1ac489b6c72f534fb848b87ae42c5d38fb90bd8200251f709190acc4c3ee19662b31113d4fdee3d720c1697bdc2b4c19623caa93bdc7a8413013b7b8666834fa56f71eed0fe685bb452362d7b8ede82ef42f39257b841185e7272f717650f418771461e1217b86698deac13012e7b8ad982ecc15a615d30eb98274c50f5227b865987acc15a60bd306698e1ee3ee6287b8acc8c1ee10021e191450824745356098093ddc5a8c2f393bbb8b26825342c261dac91ddc33f412393dbb865e8e0ea5b7708010f3087584130230f50be9886ee197a16bd175dc7f4c6d77092b048e49aee2ac60a2b0f1582b4c2ba61eab0bb58fd0474a62a609c5dc33a4130128bb8f5c830ba617716b10aca8fd6a7e770a150f9d82aec13d6081b1c0d82a6c1061233b8b9a82cd43b06353b862e857741239393b8aca8260252772fd905c54c4ee15a615b2909dc9d443cc53e3b8acc8778c5fb21d72931dc97142b653a3b8f768758c154616a3040985e743c8e17eb06834e0ee2d7a091c941dc2dc43c11303b8bf58791a40771f370fd887a2453b630a105cd4ef6e185a1fcd05db4cf6e3c8e081305038adca5bb70aa304094d76e3be61d6b19408778a53b70c010f76855a42ed20cf8976dc5bb414da2e90936dc558c3ca63520956dc75ac2ed60ad30ae9875cc7e620ce90ecc4e36e74a61e82946dc2dc4130130db8ac48b6443ac53f5b8b9a8aec41211375b8fe68cd6a4eb71f5504c04ed6e11921d510fe84cd6e7c820cb50bf587eea5ab734b9154e4d56e3ac21e61154e8d2e41301315b8ba887f4242b71f3b055d85aec13d6081b050d8316c15361e071a204f16e44560bce962dc5624185a3d9b1c4d8220c3b361f9b042d89b0413d6081b050d8291c110e0c471b4d4f66e11060c5b04ad827ac143608070b8385e1c2a8e16ed1b4dc7ef45235269b8ac4820b4196a17bb043d827ac10360c5b0fcd8e26e3d1216890fd88a3aa41371efd05c14fc6e75a216ec978dc7bf42b560b82938dcf46c142a38730b0285f0c2cc53d1b8eb18209411f2081305518598a52371d6304b18798c1126085304094d86e2b920948930dc2b4c2ba61d6b0ad58778c2dfa0b82960dc7a2449a23e40920dc91ac2c81381b8600856243dd60c5b1ff5c5904152208c89bf5c56242cb60b5b15f5cb144119133eb8ac4820c43e360a9b04f58206c18b6155b052382aec62022aeb046482a942de231789575c56243ac6082905368b3ae142a16a50409493ae3fd215550b104a3ae2de208c89875c5d443b9d20eb8ac485cb43ac52f6b841685f3419bd276b860085624148e1e470aa3827ac2fd60a1b0ecd82fac12b616410464831c42de20a889b35c5624470217eb0b2d8281c3c8e08c9188082db42dd9246b8ac487bac17d609eb0bf587c6c69012fab936085a226f5708010ab1877cc1456091d1290879f44d0a0a389ad5c558c18fa0a7d0f414a6ae13d21d9898d5c574c2ee521ab8b5f888aa7d57158905f58c7542fd60b6d1555c596c65571fad046448aae64a20b829e55c32cc12112cab848e8d714145524ab85868574c119528ab8b2087bac13d6091b05f04bcae3ffe15ab05d58574c3fa61f8b06658d4aa7a570c6d1d184b4ae3fba3bb89a95c34d41619252b86008291c3c8e09eb0bf587c6c17d608311315c7a442c813a2b840082a843e4231809115c2004131215631b99826a43f4a0a650ed4856a459663a8b064087f8410220c11050885e9c2c020d0118248cb2c7d9609ed042e87df476a93ecb8ab188f1415a60a6b04318284c5f8932cb96548ed2c478a0ad30b39875cc3de61eab053585d643d06086313e285d0c48393b4b8ab1827b45b521e0319c582b4c11661df30eb587f643bc63aa904318d20c2cd61e6b0f698574c3e661fcb05758232c2b560b8318258286419e1304b8b048de2c176a084d14124de2e3ffe37951cca894d41619338b8fff8252c3e9617cb0f55829ac1706086306a187d0c2cba15ad0aba8e65416193a8b9ac4856cc3b660bb30bd982b4c3da615d30fe9878cc2e660cb30eb987bcc1716094b0fa587aac14d60b3305f9878ac11d61fa304318588c12862e0b0af68cea25c1715631e05831f414261de30f1187a7c12393c0b84008558c3ffe22850f4182e0c14fa17fd0f01894842c1a1de30b0a87854122a0d1505938555c101e08ef0ecf87e7c14be155f048085c043bce0c1305a18584c2e860d35052882a7c17623201058685c7c3b9a16090eda855d43ae21f111e228cdca56e71d6d0b764cdce18021fd90eac830642ff21f690fd787e14776609710f388e1cc3e0a1e3b049d877ac2fd615eb053d859042b6a16d51a4a4e1ce2b121d63055285a94119208131bd9c256c143615469dd9c758c53661f050fb285a943df20813041d8e6ce13d60a4694d9c58ec3c76093b04f5877ac2fd6083b0b2387be462021fad04f28ea42596708010b34879a43d8e0b011f3c8d6243c0624610ed94dcce10023d330f0082c042fda0c1d18114f4ce2ac62ed319e9890cc45a60a7d0f3e857b43fda1e83107187aac2b560ad30ae985acc3c1209090f988968a4867080104c482044182217a70b00834047eea302306018ccc4637133d38400826242ac60c7d1169820441822160106808fdd47b7230229769c20043c2a09010b8082fb4103a39dc9169c200460921e0904848f14c3e623f7510718300c69720981055085a843e4237450f118a94c72a60ad30ef98f94c187139538ab1829ac10c60a1318fa4f94e2ac60cf30eb582e6474a716fd0ef14a94e3d0615ab0ae98fcc278a708010ab18bf8c7e2629931fee88a143bc636a306a188f743e820ac119d1833cc14560b99129087d643d0639939da0827ca5327080104c48f414400a2c3913ac8bc14129225d505cc85dc413020a590b608cd54712727c5048e87a0c4b8a0a2a9f89c558c412a391306898796444920cf305698342c14d617c50abc8218a722709890ab18ff747bc60ad30ad9833cc3be60a2b0b75825241732091d129085c942c5209290b7e858e43bc6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16b304d982b4c2ba61fd30515856ac2ad6382f0fd14c2be7a56224e9057c200413120a310b18828224e5f0cfd05ac4ecbe10020a6b04b582b4c17a60cd30fb98c4ba4a5f15630515875ac6b9d312f84c0875844f013e2f8ab1875cc3ee60ad305e9828ac3ad6096b16174f0be2dea09029617c973c3bc5342f93d08316a485f0ab90f4c4e0be13261e23135487a0a405f156305098350c58ee1e8293e7c758c148e1d4713474cf3e44822cf912c74f73e2f5a271096e7c5b04121135cf98b8824724b9f08630fd18230c3c46091c90e7c2b4c3da62acf050587b1411621d789567c26242b661e0b1c9382522599f1d63065d8791c541e0a149467c7f6c12760bb906824fd3e102615a5050a4dd3e7b221f3a93a7c558c2b6617b3056987f4c3d560a6b04758e5643b05394f99078558a529f1fa311988760a429f25c10b764f93e3ac632770f9d4d93e2b123551046487a9454a228369127ca13c18013c4f84c98760a589f15630ef9875ac4eed384f8f7e89e3a509f1fd10418825444c553f8f8eb58be3e4b8a1d829bc7cdddc3ad5278f85c18e64c3ab12b8f84c4829ac738a0ad304588a21a6b1f0d3d0f814963e18021fd115f3825442c81218f8f5287544142a2dd70fe849a3e14a608129d47c316c12b609eb050d8201c2a8e348f9f8d8758a491f15631cd387a643ae60b73056987b4c3be61d6b04f98eddc3bc61dc519134f43e3f8a17eb13804d43e3ac61d9b0bcd827ac2fd6155b0523832ec3d520a150bb68a83e144a08129907c7aac14d60b8305098218a681f1eab05c14903e3c8e29009c07c20a41429280f8ab1875cc2ee61f7305698574c17a61d6b0ad5825ac3b063df785c18218c3f46099316444e7de2fd6165a94fbc56241936165b1dad4fbde3f8a0a14977bc282c3da60b730f4c4ebde3ada0a52957bc7b4c16e532f78f698282a45ef0c010ac487f44106209510ea88ffaa51ef0c010fe8820c42f421fc10b204ddde15a60c0a93bbc778c76ef160313504adde3b22083099bbc3004151a1fd1041885544152216409cbbc30042d121e8905788a6027cef15890eb187ca42b4a16890ecd8c9de13d60a471e3bc5eb410252c7784ee8247268ef1fc50f97491de14d628710f354a1de3fa20d39103bce5843e353fb7860087f443e3609eb0f758556c2c820af10f544f6de180215890f4f8df5c5fae2e370f7287f14144a3a91138885fac57ce179b0fdd8341c130e1f870f4485a2418420a710fe082884115216ed04038301c13d61deb066d87b6c10b20ad914cb884dc3e2e363705c28e8da426f3ea105118cd825c6f2897060b4d8de15be08cd040b4e8de3e2e1553190b4c8de2b123a910bf585e6c2d1208a90f948a0de2dda0a150f038286c2d752fd78af28ba5a6faf17cd1eeb8c404148e09eb0f8d8e65a7baf2f5712eb4b75e1576081b054d4975e182e2be70f8d8226c19360a9b04f5877ac2fd6081b066d87b6c2f360abb042c8c45c61ae08e50f848d3e261af158904448fd5e3e520a1497abc7b943eca0a250eb18915c182e2be70f8d8226c13d61deb066d875ec120e0a470ea387b6c2ff60859040985db470ae166d05848e7e258af0b8504c282eba48af1691060b4e15e5f2e08890bcd85fac1936399697cbc56243dda17291f0b8af9c11361deb0bfd859b4616234710bce4e65e57ce3e1694cbc7bb42d6a25170eae85e725d2f17e518808291c128e09eb040d8766c2db60adb0f4482164622d3897845485bb2512f1d6315f385a443e36089b04f5877ac19b60a470f6d82164620216d9054989c424a2f1eed065a858f42d69311799f383002422f096b04314f85e3e9a0c2d041687c5c2aa60b85190bcb05c4ece17e69e0bcd2e463e12c178b0c87864553924178ac487bb43ac6088305f187f2418da08d90b6c833743bf92be78b48820c267cf1fc10610823627bcf1d63062d8296c13d61deb0f9d8201c2e760a150b768314c3b4926e78ac487bac17d609eb0bf587c6c2cb6083104c88232271cf355b04004a39e13121fd90bb28e8ac3f223005040449d9e2ac622670acc875cc2ee61f731a3382b4c2ba60bd30f92828ac3ad615ab04b58778c10c60d4305098c99e4a421e829133c5d842ac22d5b1ad34d19e3ae617730fb982b4c2ba60bd30679877cc14561d6b0ad5825ac1732083904318cea44a4135a7840085d847d0d39a78fb3826e42eed31a78ba7826e4182d3ea78679877cc75a936a7845b826e42ecd3aa784f3826e42c9d32a78ecd85e6c10b609eb0bf58286c120e0a4705038311c56f53f278f7e85d625e4f1ddd048e4dc9e2f761fbb043d827ac2fd6081b04838291c140e084715bd4e49e2ee20d250ffc4c49e2b7a09349093c56cc17660ad30ae9875cc3c563dbb0ecc4c89e2dfa1d589113c200c12393c279c038af1c15a61d730acc82a0c7b76162b0f1587b4c2ba60bf305798ad02578f0cf30ef985fcc10d60b990adc820e4100a0c030b0185c8a438f176b136d4fb1e19a609d30be982b4c2ba61fd30eb987aac2ed6092b0ecc89b6c718f091d052e82e0a618f0cd304e985f4c15a615d30fe987aac2ed6092b136d8d1427a8f1f3b065d85aec13d617eb050d8241c148e1f870f038adea6c8f0a7d04c14991e3dda0c1b1e838286c177a1dbd058385e72688f09890acc8d7ec3ae6177105698a21a7f0f0ae90eac4be1e131215630fff8778c129216fd0eac82e0c3d061759057485c44123a080305864861e3da6090a9f43c558413012e878ac487cdc185a203b04648316c14b609eb0ef58766c13360bf10b444a21e2b6609489843c56243dd60beb04f585fac3b36165b0f448cc1e2f9208c89183ca46c2dd93d078f7582fac63aa09eb0bf585e1c3c8e291a9083cd81c19ce16b905734d81e3d7209b905274e81e2ece1eb9065b4c81e100209810b6987b4c16660bf31c324e01e3c16090b056987b4c3ae6162b1edd856624ff708010fb885dc413023ca10669876a45ef535fb8acc891142fe61e0b0adc87fe243f7156306698274c15a615d30f8587aac1766) (ReplayFast.packedGroup 6 0x48210f8d82a6c13d6081b062d8581c712e08c8a870c56243ac65d213050925843b6e1f5f0b4f8234cc5423e41155f8b06c2fd608710bcd87e1c7b9e16890fe885ca411920c5b04f58201c2dda45618bd682d34102608530b3152586d4c208d3188082ddc157e0a470f2385f3413d617eb160d87c6c3b360beb2d30ca3dc2d116a61b23082ddc159e0abf0be68f904583617eb241082fac2f365a81232059186c5423e41155f85fac17d6179b0fed824ecaf4208b705a78b06c2d1208711ee78a3daaf430c01355087d94144a0c250fe295c04b50215bd398082ee4467e1fd115f385cdc3d6e1e77044b82b1c18ee15b70abb832dc2f221641045c88e842f421fa1048285adc124a0a85050c8d69c2b3224451f535aa86f9424821160d87eb43f6d62a185e6830b43f6d7ca18ac4942843f6e0bcd1ee78856c679e1fd1050a832a411923de70bd68e1caa1430c2d2320582862b121eed044e87a74189e0d0f0f9b8234c2f9a3e41160d85fac10e2179b1ee78f66c2d121fd13e90c5ca411915d21860087bb42f1a6f813310876041702089d0f4e8313c3e6e08d306168f904583617eb241087a6c2ae23237162d8ba1acc435a21043b5188613aa0b030406568862b121eed381087c742d3a1f5f0469830b47c82215b160d85fac142a179b0b4487ca490423d9b0464520862f921588b810c5624c7820acf0469830b47c82215b160d85fac142a0beb0bcd85a2451ee1f290f8d827ac18b63306b1e0c30042b1241c118808291c3c8e154704f585fac14361f1b05f58256c3fa2083115f382644510141c1be608264410621f1b044d827ac3bd60cdb052387b6c150e0a6d396052b06185a1fbeb960c758cbe820813042c8905af9830c010ac491904185a63413ba087f4410622be70ec894304142a2b7f0f9d543062b120ca9046489bbc18b55f418eb18cf7c742237bebba0c56243ac61f1b054d827ac10360c5b052382aec7e9e08c8b1a0c56243dda1d63044182f8ccc82246b272087c6c13d60c5b063d875ec2d0e08c90ada8863c16da0b5106068d63c3fe94e41860087f4457ce2c44b320c76d4988146418ac48f904583632370bf5823244dce179b062d85a24b88309eb0f8d8a3da988315890eb1824fc6d22083110b787c6c153609eb040d8316c157608c9050a97e062b4a2cb0b7c0c57943eca62810627834dc1a3e0bff05bf857fc12ce084f05bb82b3c3ebe0a25061289ec42b121d632340820c43e3609eb062d8291c119208130bb695a04ed020d2f05a88fedc3c823db6bb40c276443bd5681845c8877c1a5d46818ec88a3faf5030afd05c156a062b122c1b0b4482f24ae0228f6b140c30042b12470106168f90442b62abf160d85fac17921e9b0acd85e6c3f0e16892b8087f44106217290bd087f0417e27701938d855c2ae031d630b4989c428e0308b70edb87cdc144a0c2531005cc06180215890f768758c1a1a17b70ec8885bc48d639f914b0820c4102617eb0f8d8226c3ada0bbb068387e1c13d61deb062d8336c2bb61d7b0ea387b6c11920b511a388b6c42f3a0859137f588063ac6740104ec8cf7c7d7e267f04095d006180215890f768758c71fe17b70ec8820c43e36089b064d827ac3bd617eb0f758316c19b61d7b04838291c3a8e1edb0fc38232410b208130bb68e7e416a234710bce89bfe616215fd0b2082b6414c21f5d0b6e828343f260a629c7fc76d451ff15890b3682fec2ff609eb0ef58316c1136248095bfc27ac66ff1eeb062d8a2027aff16cd043b4b5fe2ce217cd160d495fe3c2a09150f1a4a5fe4d3e1d8298bfc200413121f590eac87f842f31267f8ba88877c3ada1fd11edf85bb43e360c250fe6827ac69f215bb0ebd8751c68e234b09bdfc863c142a3f3b055d825441036241e9edfcc56c3e3609eb066d8576c3f3217510b81834e27d7f080717c088d7a6d7f258f135fc7c6c5a822f9e955fc291c2a8e09eb050d87c6c100e095b1a204e2fe15a615d30515856ac17061d83047e8889a4e7f1dcd0fe682afa567f0bb70ee687eda467f15890eb18f90442b6383f0bf58204c17d609a511af828542dda08290bb689c441192258f062d8589413d60d3a921fcaf7c15bd383f97cf85eb418b60b4f04f587c6c679d37df855e822f412393bdf90578225a57bf1dcd069f4cf7e148e1e470aa3827ac2fd60a1b0f8d82fac12b622f690efc30043dda1d630ba887f443e360a9b04f58206c2bb60c7b0ebd8291c3a8e0abb18808a57a41bf08e904fe4fd7e2ba60bb31ac44dd7e100239c50f048ae3c156228da91afc201c2c0e09eb040d8316c153622f694afc204c7cbe089519cf4f97e2b121d630409875b4134a170319cf89f3c142a0b391a388f67c48de15b50f02820a473f13f9f8491829ba5f3f15890eb1829b42d26218f04644ce7e3ada170306064f67e18021eed0eb482da419ee17510fe8881dc12713e9f864d8a7dc2b220830934fc558c513e1de30eb585dac15a615d30535878ac58ee1fa2944fc558c3ffa0993048e8d3bc3f45371f9ad387ba43b313b1f8b7482602563f0cf3198fc2e64589d231f845685c4a7a3f15630ef9875ac3bc616030f92828e2623f16ed108fc5eb45d213e1f8ab1828ac3ad62c2e930fc200413120a310f1885de2443f16071c0f8206c2aa2241f854d87f42703f08070b03827ac10360a9b0fe8820c416a2381a9df7c56242f9a2c1b1f20821c42fd6179b0b4485bc47dde08c91bd98c4027ddf08710bd68c36a6ddf1e230ef149bbe13d60bfb0b364abbe18021e910ac88906a79df15850fd14b3be6bb615629a77cd4c4145524ef8ac48758c102616a50eb68294c4f9e0b4704f5877ac3e3615eb052d8cddc11912d6f86008b06c7c8217eb1b2087f0467d5216f8ac48291c3c8e154704f585fac14361f1b05f58256c58df1fd119bb8e20248df1d630ba887f443e3609eb0ac38291c3a8e09a318808204c134a3af691d7c26242ac60b450edc4d6be13120a291b1c4e6be13663f890fe9827742ad61fa29757c7ffc3f6a1dac9357c558c1966)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d6b0bb582b4c2ba61eab0f158b1dc3b056cc985919a3229993158d1f205d3263d1a2b76aa64c7e1ca6921dbd0f315e326124a1638ac64c5ec4119168c98ab1824748e920a2b04c98be3a8193098904e28ae042d861df9069285de413620948a3a4c24742e463a550b155ad268c921562a5a4c56342fd62240a9a4c7bb41a0e1f873ea4c5e743cc60b5d0b31535262daa1640baa4c29842c8155498ab187ffc15fa1efd0ef1856b43e220a031a5054526184616710b3187a24188e0a1b042d5392613d61d9abb24c5a143ff15649955f8887c691d4649a00482d8ca0615a498ac48758ceb121f45046283314144e0a1f058f828542aa608bb0ef587b6c170a684904f693e22d0931563200482d8ca0627f893a189e022ff13177d047e833f4b7114f8985c2910c4a712177d057e85bf4b7131eef0f2785b643b2215e6a9c4c2e0c2b5615d30f3587e8c17ba743111555d626100209892ff887f8410220a110bd387e9c2cce160106808259c2aa66b0904f699224170609ab0ad587b4c2ba61e8b0aa587e2c3cd60b850ab1910c43f4608630b0982f74168609751abc592262ac6174705c2910c416c60c13057e8284c729e08a7043182b4c131a1e6b0515875ac2ba615ab17908877c178d6b09a08482e0c3d5615ab05698574c13160b4b051587e2c3cd6091d05c28558c618a40090fd1878d41326159304fa83352821317472504823f419fa08a70ee3826343b2208310f8d827ac148e5c08a504c247414560ad30f558760c170a4408ae04c758c11fa08a705c2900243d262cb0a204ce53c4d3d780985c18c7943d560ad3051582474132a77b0a004de74487a17ff18bb58778abfe315bf27f85bfc63cea1e3ea7f8c7efc2aa666712b7892fc4f7e3176b0ae98274c6b4d4bf1b6f88558c9be209dd0ffe8778c14265ef0b6f8dd7c49be360711ad35d7c62ac651f1048e828ac15a60a6b27385a7c62ac60a13048985532a3e31f7d042e8778c13265ef185d1829ac15a60cd31ad355bc69662777125b89b3c4123a0a2b056987aac2f560a6b0ec1934c4170a394eb678c558cd1e24e310ec182cd4135615ab05ee944c2d1e315630aee827743ffa0b350ef18212c14260bd304b582e8aeee31d6b0bb582b4c2ba60b8b0f55878ac46754b718ab1995c4166a0b8b0425938c415a60bd30515825acd8e2091cb2b8c2004a2e208d50aee938c4c0e2393b0b9a545c6123a0a2b056987aac14d61d832738d59c4fa621562ab38c2e144d3d6671b23882e0c3d5615ab05698574c14561f8b1ad385cd4ef627fb116985b1c63ffa09dd0ef182d0c1745647186698274c15a615d30f558871c1705707185468887c2dd960718669964c413a57fb1840088aac63ca08d51c9d5dec6100209890ab187ffc2aa60b8311558c7943d5609ab0ad582b4c3da615d30669834cc116615b30639833cc3be6082b0515821ac3e66087304f987f2c3f561e6b24588247412ba165d0b4a87654618a0ba304c0879942f4a0c650bc2856143d0a16a10f50832843b625351045187ab459de15930bcc92d4291630801046a82f7413021fa31e77833042d821ec10f3285e9418ca17850f4287d6417326ed0a598c7df418ba085d0b9a983449c617d3185b18e53c3d0a5cd0a698c558c3bc6269f04c9856143b860ba2ac98c2b4c2ba61eab0bb5968c2a2631ed30ae987eac3cd60ba31e779ed429c630b8b0fc582b4c2ba61d6b0ad5968c64db61d82b518c248413014a31854688904583617eb043882fac2f363dcf2d30530c6151a7b10ba18c554cf06234b91ad3510c66fb2297ebc18c558cf3a243d105b19ff44a063091d134f8be3c14557fd184008c314c7a2085d0431829ac12d66551056982f4c1316084b0f1a85c8419a963d193ac8d69a87a315630ef18e53c15a60a2b12978247410c6233118605e7463ad6176b05698574c3d560a6b0f158daa417057ed19120893442d116ed184c48558c3ffe09ed0baa82f74750a08f105d1859443b86161305b18572412da7350ae68c558c91a2091d0b15878ac3da615d3063585dac11464750a468c7df410ba3e5505d1583462ac60b8b042582b4c17a61d6b04b58778c13260ba2a3a8cb22417457b5185098770ab6a30803050190d4296a3347939a8c2ca4129153518ab182d8c11454351b0a88778afaa31d8505c282ddadaa317351a9d82cd2eaa3091d0ffe8778acaa30a6b0f3582b4c2ba60a2b0eb5856ac94a21d82b0a8c75ac2ed60ad30ae987aac3c563450bb28c30042d121ea90ecd87d4441415a51848e87ff43b054a518ab18280c10061de3186082472f8a30d19048e571462b126f9104648316c12b609eb050d8201c2a8e16ed22b08758ae0a30a610406541463dda7b910eb1501462b12178735c88f642df230c0105f585e6c2d121e89057889d02f7230c4305218598ad72315890fc38311c2fd60a1b05038216c2dda08a90b4453646180215890f768758c752217eb0f4d85e6c11b609870fc3884dc2d121e890578822a42de217290ab885bb4184208070603827ac3bd60cdb0aed8291c3db60813056c82164892216630f3182d74144544918eb18328c3f260c99059c52246f5021de2b848c56242db61edb04f5877ac18b60b9b045d823247eae1688b388c5f243d1147118fe485622f62359e10bf2823943dca43110eff8791412ed43118ac48758c97c20c4f05bb82b3c3ebe17ff042282914afc24c110aa48264410621f1b044d82a6c13d61deb040d8336c18f61d7b04838561c148e1edb0b038bb6c440a15b50fb6829b4e7c2253104d153046f0221f091235939046c0a34f8bc08c5624448217eb05f587a6c2f364de12008c30043fa22be70b20855c42f420c88abf0c5f34448217eb05f587eb47b9e4e40a5f0c791410ed73e18f768758c10261d6d13e78340c2e062860a6f0c7c6c153609eb040d8316c2c0e214eacf0c7bb43ac666e128708310c14861d770bff8234c185a22410b3185fac3f0d66e18ac487bb4133a159d0eff825dc11a60c2d112085fac17d6179b0b4487a2451ee) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x242f0acc8b3bc19d235a7049082382c4f308010b34879a4589d5c798eb182a3442de20911bdf551e62e1a3a8eb23cc56cc17660ad30ae987aac3c565a50b83ccfe0414295079859283012c0f30cc30bd1501e613d61786bfdcc75e43cba1778b7dcc223489714fb984b295ce2ef730c090f3285822cf730cb30b5987acc15a615d305e9828ac2b56084b3ad450ee62b1259390eb1576e6b3920c010ac494d24db9217eb0b4487a242cb6087105389c6e611920af10b20586e63dda4ed9375c9d5a42d696eb986008945c9db21e55055a91ae63daa1640bd5cd6ce43d1256190b4452ae63d1208712e2854ae69db20962b15cc56243ac6165b05038791c2dda17ad0fd6924e2c9735b39225cc5624654e3727299c87a242d1217eb0b2d8281c2dda17c90454823229e73179d04aa85902ae730b65136d875ac6f0a3bdead9cc30042dc215e10b205cce62fd65339868387e1c93b143398ac48758c120e0d0704f585fac100e165b0f2385bb4b2730c6d0436924e64dc208c8b89cc2ba419fa155cb09cd710418b54139a76c82ad2fc73179d04aa93522dc730d19054c824743d861f78b31cc2464130146398ab18278c2bc617a70beb8d6ac4c763588b11cc30044c8e7c3985709ef62b87308010669825cc3ad60981136d85ac412123efd055985acc3d6630fb0f698574c17a615cb065587eac2b561f730acc85ac4b7b17bd984f085902b7b30801050085ba453561ec1067485c643bba1e830ec19a7c42b8609fd0fda855328bb316e90f7496766130269d9858c8247293b31eed276c9532412c60ab50b5a82cf415ba179ca76ccb5ec3dd976d9849282864ec9166d98400879843ac20980ad6ccedec182e62d9056f5cb661a7e52d98566821dac5b3158d10ad50b66137a1fbebe6cc26f43e2d5cd98ac490144752217eb05f587a6c2f360b870f4485a24b8a261590600856243ac66f293eac8e5dc2de208a90ab885bb43f820c070ef582cec86b20be30649961a42b454359a6c885892fab3158920d482322dab366992a2c85834752217eb05f585e6c3d1216893f2c85624c3526159850a8c8dc6e9d7e598ac487d943e5208c9062d8d54413d61f1b147b969662fce0d0d0ff3529663ca6086505b289b6ccdd21d6b065685c4415a61fb30ae455166ab324a31060b511666c6215aabc2cc558c3d5609ab056987b4c3ad60aeb0ef182bf4bad15f9984008558c3c2a09150bb78567c18be171f0f1a938c417161f8b042582b4c2ba60bd30eb5856ac12d63df6baccc350413015599855c95da43d3e40e8bcccc2bf4e55159998fce85e72d33315890ac69332458367ed10bf582fac2f3628f72d4087c6c646e3d90b34cc2efc111a3a910bf582fac2f3609bb0fdd8341c170e1e890b4495864d4320c010f769bfa43f820c210638828844a2e29970bce877bc3f3a7719055c87c5c2aa64718bb8cdc1c467d60b6d3ef451c662b121e9f0b5f856fc161e7d193ef4822a4e0e20c16be8ccb5bccf920c5b20d4827ace12253e90f6c87cec100e0a150b768789470e61e6d0609992a4cb520ad30f559d2a43d0556198600829c42c820a610ea6832d2d4330c010ac48ea3c11926fc9045487ca415e216ed0b208201c180e1fc105108f8c413d61deb14cb832d41346157b0fba821b43bea27ceb7f4c30043dda164105309eda2cfd31de3049185e8af7d30a8505b756fa62ac61de330a8830fae7d360290ac454fa62b1216f1065288412fbd30c010ac48232418b60a5b04f5877ac2d36099b0ab88560417e149e9857e85c4ae3d308010534859a412d20af71217875e465ee0b72bb74c5eb4c25156e98b498758acdd309890ab18778c16d608eb0f6987f4c14e617b339a850ba62fae1d97130f8de3c69814ce984008dc7c6b4e091d0acc8766416323b1eb474c562410524c68b874c7a34106150e9856e983a62eba0962a074c2c3c2d7e0adf0ef782efc19ae5a48abb4c7efc15be08cd069f5eda6156a0cb50bae82d5296d30989187a87e44129163698ab18778c4f8a3f8eaeb4c5d0c2e256d698fcc824e29ad31d9b0b445d5a62caa179caab4c558cbcd217a30535879ac15a615d30eb5919a42b561de30ec98760abcd31563049192b243bc576698ab187e0c108617a2a334c558c14561d6b0b75824743bc61ffd0bc9996a4d9920b6eae34c861c16d56c698bf58d90298d3786935e45d1a63dda16a30f31878f42e097869a5549eaa2b0d335610f765a1a6150a098505975c1a6151a17e6a834c30042c82354505f85fea610021ee90b748d5029f53156304e9981c42ba60a033ff85eea63ac608130b238791c3bd617eb0ec38d9042b465348aed4c7bf4170655a904ba5d6a646760b82aad4cdd94135565a98ab1828ac3ad616eb1f1c824729353174304619caa2a3535b510ab1586a6b5020c16a0d4c758c18b6095b04f58286c100e15470b76875b441217aa9b05482854895250a8a554c2a34182d72a9a2189ad22a5531d630ecd82fec2f0e1e8921948598a99531fbd0f315d2a619ce1efd0ff3592a64f8a0c2ea254c758c3b3626c104f58314c148e2900a854d9c442b1160a98ac4832ec2fd6179b33885bca6180263291d48901442fd61e9b0bcd974a43d1278290ac0971442ae163298414856228653089305a6859b2ba530c010f768758c17d6179b04c387e1ca69216410f448598c1a3a0c933ee4584a62b125a290bf585e6cdf2216890f948285411761deb0bfd859b2b4531d63065d8791c7e9d72298ac482db4111a16ed04038281c13d617eb0ebd85e6c181a17290b445e0a62b121e89047c8598c2f0e09eb3014c7bac18b63977046457f26e1220cd8b7e4c7a24cf921688bbe4ce5dcaf931fb1046459f262b127ec91b205ef2612920d2515c05af263ffe09bea5e4c8e0458ad73c9840085d842e6a1ec10ecc5f72614e20c7105115b7263dda1d9b042d827ac1436090706239f522b3931eed0f758306c13d60a1b0bc382c1cfa917ec98b7896322bd9315890eb187a242d120a710bd8823243e520a150b49859b29593) (ReplayFast.packedGroup 6 0x17d304818fa141301659584008334c14566e64accac20043ffe0b8b0bc587e2c18960ad30f698574c3fa60a4b0565828ac3ce6154b0ae587f2c3f5615ab0479826d4123a0b830ec187bf43bba159904cc82e14130a15c305f487a541582581526a25c2563ca6095304b282d94c62a1def378ac20042ac61de33752875ac2ed60ad30ae982e2c3c5617352f3282cd2c62b080104c487ffc13da08fd0b4a85cd41716178b04258312c15a61ed305e987f4c19a609730565828ac3ad609330f998552c2b961fcb0f59823cc4db617892674856649a0a1d9914d58c1ec2e320ae90f2e82a843e221e090eba856c4b02b1d8d04a6856b2902b16951d8a5c056a34a0b8b1c5f87e2a802b303b18805ff96151a17512b725bf96136a6725048e5df96151a33cf0fd68f73a8fcb1f1b064d827ac2fd60c5b0bcd9f492a7cb16fb0f7d827ec13d61deb0bf587bac18b60b9b045d87fecd6c979e58eb182a34e9c969e584f585fac10361eeb0bcd82a6cb4c21e88af72c2a346f7d6ee5847e9e6629dcb17cd3e925db9673661f1aab72c56243dd615eb05f5827ac3bd617eb0f8d82dec2cb6167b0be8856d41322339f31825d396673e3c76aa72c281ce48964e5854a85cd41716084b056982f4c19a615b30f599259281cb776506675fd962b121d630fa2823141429776584ed9ec14184a09910b6c5ed963c12456504845ad96180215890b4487a24bd925444a1b2c262418521d5104a48774413620cad0688857228acb080104c4822c415622638a4b2c7824100209890484832c461762638af32c7a54dccb091d046a82602eccb1553321298094d6914665a3d28d69cdb495a6584c48558ccf4a65a50569832cc3e16168b0f5582e0c3b0608030501824743c56092b0ae987f4c1766176b0be98d6243bc625f10484878241a2635af1e2482522cf4b5ba523d2d3ea43efa6470add2c97c4db496ba585c587e2c9c620ad30ae9828ac3ad615ab25285b69610021735059a876544eb565a585a5828ace64a091cacd2dca946b4e16953b525c696c84a76a4a8d2c20042e6a0b350b4a87a54a1496ea5b23882bf4cd4976a5b01294514123966a58ab18274c618e60710ae987ff4ffe172a58b9a878d46b4e30c70aee981c2b94b156305c587e2c9c620ad30ae9828ac3ad615ab3452c2e0c11fa0afd3aa8542963eaa40a4b052da3a4dab140a58baa8d502fe4b1563048e857743ffa3383049a55c9662027244b392c23f43ce947258ab1827b410ba090304c985e8ae64b08030baa87bd2c64b08130eb69c1c2fa4b4b790f4457496d1d26698b692dade462014d25867e82ba44f1d55259e8782faaca4b17eb05f59af12f24b1fcd389256496d6921ddd0bee8a53ae24b62391b939cce4448141258eb985dcc15a615d30515856acf38a091cb312c3004184a0a251f7089c442fd66c24b912c30043c8e33df0bf58278415c23444b612c2fac2fa2083104d09ef62c84b482505c18c7942b56095d18aa5209618ba0a5d19bc85cd2c04b5fc50aee8777442215fc58ec1938c42b560b350ae987f744c6147c5a1dc85bb2f78b17510f1c56f162fd6093ab5e2c300419c21ee10b2054f16100215990ecc8246471755dc58f5598b1476614dc5b2e282dbc3f0a0baeb2e2c31142c8a0b2ebce2c558c17061d830b7e877743ffa3e3ab0e2c308c519d41c584c48558c123a1ffd0eee856643ae6177305698574c3ad60c8b0ef1855143a8a1764b162c20043d5615ab05698574c19a617730acc87664163238babc62c20041456162b049582b4c3da61fd30eb98252c11561eab0ba585aac2fa615990ecc82e0c3b061ddd21a28260419d24d4504fe50d16100208a10f5085864785d4d45840087b0411821674b2a2c5dcc53563f30bca2c33f415d23850b4a2c2e0c3b060cfd12905451610020a2b049582b4c3fa61d7305c585f4c2b320b3539e489deaf48b2521048e8760c3c324458b922c5624151a62458b76875b416da5c45ad4282322d88b1e6332228258ae88b1efd053a5511610e271b8b222c7bb43ac61fc305e185e7419460812b822c7aac2b560ad30ae9828ac2ee64ce8b7c2c262414561e2b05698574c3e160bb31ac48d9b2d70b0b830ec182bf4a351538585f3856343e3d438596388f6eafb0b0c010f7685c543e2a0be71bad87c7acb0b4985055c87bdce20a0ca5047b5261610020a690b34825a415726904bf42c2ae43ec21d83303891a12ed0b15651ac4898ec3b0546858ad59e214d9f15a8592078758ad50b1d730bb987dcc15a615d305e985fcc3c160c8b0f59941e42eca0809063c856e2f10b31ab2682562162b660bb305698574c3ae609d30f159f412fe0b4821160d57c162b121d630464855c412b60a1b0aa38f1daf60b15890b2d82f6c11921ea50ea8834e2c60b2ccf0f5282322fa0b66d92e82c5664da0b7c512682c20042b3229ab331c594162b6664790569823f4681d6905854298414485d71059fa089714c4f161058ab1875cc2ee60ad30ae98782c2b563c4f040259816b6f21e88a302c5b9c3d7216cead02c30042b121eed044182a343d725ef93bfc823241a3a0c5b052d8796ca8f209eb0ef58206c3b36099b05bd87a1c3cf6168905f887c0c2b6a4ff98bd09c142eff30c010ac48758c151a09b92f7c8232418b60a5b0b2d8256c13d61deb0bf58286c2d361d9b0bad820ec13361fdb0aa385a2417e208130449856042f5a081919a857be616da0b5117d589b0415e21e89060082a342dda31d50b038590410361fc1054d82f42f9f30cf304f98c5fad9f31eab0ad582b4c2ba60cd3051585dcc6b4e091d068c85662e1f30a8d1f20893442b120a8d3838891acb5020b6d1ef382322cef3081518809ede6d6f20c16adbcddf242b116b798546885ba96f3158937c8821c4119163798f5c9b9e286f31f670f5c823dabaf33f7b06175b5e63ac623811b3585fac481d6579865294fa4142a16891268832ea92f362b90bf585e6c3f0e4ab8a0bcc2474182e5679373cc2a345add4e798534859a43d31567984008c69c3c32))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x98126b68573ab6db08010663921b4485e15990fa382d043d7209810be3935b612424bccbab6c335c10020c0104c485624bd5a486d1217856641682166104c0824841a424bcd0bcc8841c740e1efd047485d64105a46050b8899ba412921e6d0614822342dda08070503827ac2fd60c5b0bcd85a243d120d312be4521b6100247ad0ecc82c841302174104a095eb43c324e2d37f255eb62f321559108351eb6153264f5183d8841ad75b0c010ac491ab43f0208410b08878442e920cc706338799c2ace1fcd275697ab42d8e1fa90fa3856343bc217d11b9389844a6715eadb36c962b42b314ead862287914104e7d050b6351ab6ce5a0c570b2b85fdc19de161f048f82c7c3f9a088d3c56912b4188a1e450bd79f414136d44adb4569fd92f15b08690af3562b69bea1d98b456c7cec197609eb0bf587bac3f7653390b3096ce42b321d9926fa826dace5b704d0b309073419ae0c010ac499b648b9a1fa904169e4b418820a410498834c4186e093730c682cdaf25b08012016920b4a85a1e990590826043c826fcd2be6998b48f994e2d8f0c8780c4282091cb316c5634c5b27bcd26648b06ce24a2abf3f68828642fd6482104fb87a6c3f0e3bef3b80550b610020a9905a08260412424bcd2fe6520b62ffe50510b8b92d243f0d402d868b85634cdc15fcdbbe69bf363ebe0c4f2e925df36cf9a57cda9c29f612cf9b7bcd23e6c239cdf717bcd8ac68b06c904243cca5e6c58e43fb22521057482e62879b15892d8685d443fa21f1b2b80827ac431e36c0a2e6c76dc12ee1d7705bb87cdc192e1767043498a32839b0801060087bb417ca474d27dc99b643b6e09770ebb82ddc3e6e0c970bb387f342c8a0c450ac693324156e16b70bf582fac3f760d07276c986e42d6a1fb73ba6890bc16821ee904c0824743c421edd279c5dd3610020b213acc9b8e28e9b0801041687914108a0a450bff87d7c3bfe0d37062782cdc16de0baf0f8b933242fd60beb0f0d8341cdc9a1e990590834641302091d0bca82504f7696e4d8400830043dda1f69054c82d043dd208e904c082474159e1e21069087b742c821ff90bce85a4412aa1621053c859e414e21d8d055f87cb43c99704d8acc87664c9ea1f692f469f6348f1a1e450422834dcda0a0b6ea3c6c20049f724df505bb85914188a0ab70b5b90e362dd26638bec6c30042b12568d062082904186209310698830dc126e0b3726fa87f34192e618d85b382a242b1a32a6af46c21a43f524fb926fa85d9aad1b428d27dc937d42ece1db704bb875dc16ee1f373146c5634f249428d8bf8820b4c91a508d068b856343bc266e0b246c5ffca0a21f870b8b85fac2b1a1de111205423619ae307b3b8682f9c3ebe53850ef09f612ee1b5b0d298687ddc159e730d067356c3619ee0ae706979cc362b1a7124a986c30043dda510d05b48239c2b1a1de1160d8f67c904217510bfe87f44130657010bbe97f22a21b08012c0690834b67264b9347485634941a091d058c8346413021ee70b7498832941b4d050f7487b9cc41b54f50b73508363dd60beb060d827ac2fd60a1b040385e1c3c8e0b072406560363e2e1de12e9252036111a2b7ab806c7f7c3dbe1ddf05ab85c7c2eae0a0f0bef87c9c2dde1f1f347a856643b32307b0be7963d4c9ea154f26fa82edc3f521e453cfa537d610021e09048482a8415820980bcfac2004185a5af5277a826041632091d0bf387ba4d78a55250f9753bd62dd21f2f0bf387f14d78a2cf9138056bd6100268e9367a8247416320d1904c0821bc2dd27db4b67ad34143dd27db50437553d63f8a6578b27ac7bf415d22f2704c1563d63d7217e6b47ac5984cdb20bb71ded85f9c3f521e4539ba826e43d72154f0be787bf41306252105748fe1c3bb21e98b9bac20042b1268e9243a82a64168209810b908348412426c7505cc8553c630217cf2d3a87ba4123a1edd313a820f42c465db929a48337c2fd60c9b0b2d90d9411915a758adc87cbc3ff21fc532bc821bac4eb09dd0502821bc5b2a2d6eb63ac7bf411d20ae904c1856e44a421ff90be798de410dd4875840087a64164208e10ba08350412827bb5048e87774d76a09830f7e8553af76b08fd0f96875d2d76b0d190f0c88ebc10de17cf0ebc9f6d668ee6578aedac20043baa49350b309fad412ca1d65136d875ac15a61d7305c5906d44afe70d4a0dad39e410017eb58400856243d3e70d50634829a42cd21e690ae387a5c3bee1ff704478263c171e0ab90fb087d9c2e6e08693d9a8221418ca0b85054282614709e084f0f7b82bdc2eee39a70469830b447021fc5347485fac2cb60cbb383c5ecd6ba6a1e990ed185dcc2ba615ab05c187bf4734e4c30ae9ad54d4e1aa175f055c97e62aa6b08010534859a4109e242f055c92352926b1e9f040087ffce1aa0c690534859a43cd209690ae382a5c3d2e15f70efb87fdc3e1e088f0b478263c171e17ed2c1a87ce4a86a09653a1ac923c86f1543584cc85dcc2ba62f1b1cd3560d63ece086939ea82214dfaa084f0aa982ae491aa0998b7eac79142c8a0c450b9b82bdc3dee0ab904cc875cc439e0b72b9ead0f543aca3c61136d50f562ac60ab904cc875cc16e61773047982b4c3da615d30fe9875ac14161fab0ad58312c17061d830b9a87bf415fa0a950bbb989e43bc6090f047b87a4c17266585246a8213c138608d32e3c9ff947c9e6bc5050a85cdc158a1fc50ec282de415ed48d585c28a03ae1ab16bf3daa543566b4e37390f5550356d78a7f558f7582fac13d617eb04038596ce48967558ecd8256c9dc97b55855c8335ca6aa1def37528d69aa6ab08010ab19c254902a7015342a9ba94b94a1735059a82a543d2a659504c082b4c11aa16a1065085ccc3f661eab048e82e0c3b06162b0f1582bf418ea08750f698574cde2a0a7305d98764c172659a504c48799418ca0b2904a4857243b0a09850ed85a156100209890ab1875142e8a17890fb182b8cb32a1735059a87a54cb2a0ad30f5582e0c3b066d510aee858ac12561ed30fe982fcc2d56) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa46bfa1c267c2e1e5d7926a1826a410d21fa9396c9a7742ad66b43a2a187f4c13663bdf36a158d0e2b121d630b2d85cb443816d43bbee85d9a9a870bef2aa15d50e2ea22876aaa1c5efccc860c16a2a1c558c14d61e6b34a1c2b4c2ba60a2b0eb5856acd14a1d82bf21d5da4d3ba1e6b0ae9856acc8860b82b321c7afc3b7e3e410bf582fac3f7644432bb49a7743cd615d30ad582e0cd6f231012b249910eddca0c3ea221dc10c908631012281830fa9087722506175c10e3b6a6d253bc182e0c11fa0afd395496e0ca5b177838ad58574c3cd659dd043b96e0e8e3a2abf1f20829142fd61e9b0bcd9f60e180215890eb19c1c416da1d6d0409829b411920c5b04f582c6c3e3640110fe8820c4fd070bf505c88208419694e83923b88e84187e0cd72a4191c74108a0a450537832bcc0f20d231fcf96fa4115a0afd04e29e1641705548398d387bf44d765ddd05c187aac135615ab056987b4c2ba60b2b0575858cc2ee64b030f4c82ba4123a567905a187714463d4b038400858643c320981048e85d043e867138b681c200414321e993c6482d04668145038eda8335ccdfa0bef0ac48758c3bde0c1728fe9b80c2e5a659cb701d600cf0064c0336019e3f4175a571d05a782114148a26bb0637822bcd28a0a19047491ff2d8070bad059f5300e2b121d630b9682eb4615e082ebc01c2eb43f6d5803843b9a00ef7fa1ebf3c7e95c74108a0a4506578330c14de0a190ba7823a491ba47fd9828890baf7fb15890eb185cb4f1fa571d042282914615e1ecf0b678293c198608e9246e85b143d5609ab38ce82b4c3da616fd3e7c547f63bca75bcb0fec334c2fa60ad30fe9875cc3d56092b1c6387662cdfb20eb2d7e9abf4cb395afdb17e9abf6128a0bad0af782b34d2f962fd85d69c3f413de08173c7e82d3c89fa082f0f5c8c2ba89fb2dbb211e5e3f62b121d9104dc9e5f4e1d170fd856699df413ce697ca07ec7c2c19160ad30ae98334c2d6617732f5659df6131215890ab19a5f42a8a1d450ba285e243f121f630571939f43bca30af04e7965f42c9e74c93cbeda1f47461597da6929b1f2d2fb59dd246a9827414d6156b056987f4c19a609b3229e539f6131215630aa2875142e8a17890fc487d8c15c6747d26929b1f4139e1eb904368877ad8fb487d0f3093ef2e8fb15891d538593c3b2266251e089a1f62a922204a43ed34949f7a66d90eb085f4c640e1fd30f0c8daea9f7b1fff3d22977141456162b0f158760c15a61ed30ae98780c2f960c2b0b25855b43b5a1eb53c625d6f63d3e15630edf9e2f43f0608430533828dc2afe659d31ae90d74867217eb276c85e6c3f760bff05d68554c170a17a3045f829ac12d6156b056982f4c3fa60cd30ad987dcc1366453d0abb9b0f4162d78bd8b538335c2ac6593d063e829f42cfe098332ce98d7486ba43390f55856ac2fd64ed905698574c2f361fbb0aff8334c2b6616b30bb982eb4170a173f229e879dcd87a0916a29ecd624159a5eacac9ec7afccb3a635d21ae90ce42fd64ed90bcd87eec175a5d7911d0891dc987a155305c29f0f4b3ba66d9040b826e4169e423d935d97772f87b0c172e1ec21dcd87b703d0600530f618026fdd0f8b826e4159e26bb2eee8b6ec16ee703d8b448a8c43d221641053085dd419696fdd8ec295d7416ed77dd8bc297b746b1208172cee82b3414d6156b246a82b4c3fa60cd33eeec26ccbd595ddd956d89b6cf28a7a44baeec5fac2cb60a071ce0517763fa208610b2056776159a69dd843182d0c3e8672a8a8eed3fe4180161dd8ac485bb411523086af6ec558c2b661db305d985ecc15a61ed30ae987f4c11561eab053585aac3c5608eb0ec182e0ca2ba4a51326e5d37614561d6b2528593768e4a09fd048e8284c13ba17a2a46ec558c3b060b830b7e833f4aad25e6905c9880e4c0f1775d863e8d91aaebb0b850bbf96d742fd6635cadaec221497927be8a5aec281c3c8e31011a4758d763c8e795ca1aedce74cb3a310105238791c13d617eb0bdd8341c8d39795d988097c72b2bb0bb31ad08b1c46fbd715d85c194576d4ba1562b0aec7bac17d609eb0bf58201c2cb639c0bb2ec75ec16f609eb0ef58201c2c8e348eb52ed217474a54a5da528981c2e4bb1eed068387e1ca9924ed90b51895ec12c54c5d863690142e8bb15db0eed827ac3bd60807052d8591c8f89485d8ec182e0c3ffa23bab02ec7914a7d9405d8aec85d92ff3b0a2b0f15824ac15a615d30fe9832cc176617d33db256e7616ee082d0fef52e763f765338b9cec5a3486725f1d32ce85fac3f76469cb6cec758c2ea61d53040955676199a0adeb2cec2fac63aa17eb0b2d8791c8771499d859285d92e33b15630f55856ac15a615d30eb5879accfd14e9d84229bf22ed3b0ad305558240acd3b0a45330251a7618021eed0b5a82ad418aa0a55235c85e72c53b158905f58c7542fd60b6d0b2d9747414da08c8b24ec79e42ec9449d8ac496ce417d631d50bf5875b416da6d1cb04ec56cc4e9e0ad31ca757c762cb60a070f2391f12ee3b3727327655c762b1a7f0534cc51c76ba4a5458bd8ec5e143d7a5f98b58ec7d842b7a21e5189354c763ac61e471e3b50c76f8720c00be8ec5ab42e255d1d99ed8758ada3b165b2e2253476b50a3a90ba8ec20042ca61e5304a98554c10ca166504b28759416ca26db0eb582dac2ed61f6b047582b4c3da615d305e987f4c14660cb30fd9875cc3de60c0b04a58272c3d560bf3048587cac13a61ff30b65878ac2de61e4b0bd99c034b1da16150f0a83454162a0b270f2b8555c101e08ef0ecf8297c2abe175f0fe698fb43bcd53ed9323992e2c7db0989043485634cdda1de50b22831143c8a6aed0b9787ebc2b6e1661112085fac17d61fbb0683986e4153e1eb10b2682824195a25f8b376de4941372094f0f969d112d5db09890b22831143c8a172f0fd7856dc12121e090458897e2e9db3727311c993b6a67244ed8bf59e3b62cb654e4ac76c200441d66bad0ff287794b6da756d062b921b4485e15990af382d043d72) (ReplayFast.packedGroup 6 0x9eb0ef585fac14361f1b0ead82fac12b616410aa885684d5e565f38b8785efc180215890eb18204cc4260a470b238551cd6f2164104f5877ac143615510ad087c6c3ab6095b3579c5f442b222beab979c76fc89e552f3851587dcc10965f72be79c2434c8e6768535d282cd419ea0af52d32513cef6e635890ad982ecc91e70ad30ae9875cc17161e2b2fb95fdce184616f8afb9c200453561d990acc824743d821fdd069a5edce2b121d630b9682fbc86e65373861f98dce1a1a4934a1b9c76d4c2e57d73b33998d74ecba49b30bf587fd42b360b6d0af85e5ce3f261f02acb9c5d443c7217d10fb2856446c9d61738bdf9e9cc13b20bad3b399cacc90e576738ed1959ceee660d3eb339c5624751e39c0bd39d29cc175a72b30417529cea4e637330fdf549ce3b4668b305d6834faf8e71fd104188794479514c738fcc82324a8e71ea50f1c591ce1002090d33dc9ae945b9e1734a439d7ecc9565707386008201c936609eb0ad08fc82bf674c1305d6820bcc3260d110ec899acc169e08630fd1833a44f021d7305b985dcc15a61ed30ae9833cc145609f30fd5856ac2f32202f13978770a9367158904038581c13d6081b062d82a6c2fa21591046487a9469f166b384008e71415823b2ead59c2db43ada3900a559c2eb4157d72b3985d83434ba267732a159c758c11a60b530fa98313c2ffe216f0409592ce14ca1da91ac49be145cf568b3ada9922ce3b5235890ad982ecc15a615d304e585f2c2d965932bb99c2004c2661da91ac4856cc17660ad30ae9875cc171609cb0be58274c2d961e2b2c99826042b320b190f50900cc123959338ab187ffc2d6215950ec68eeeac26708012519828042d620909065987acc15a60bd30669828acb8721f733e82528ce100251d33fe9832cc15661eb3056987b4c17a60cd30515879cc3ee6084b04c0876642b324ce90f5082fa480670995069a5ff4e100209890484878243d620cb113fd9934cb87209811e5082b4c3ba61e290b99859cc3ae60d0b0f858272c17a617650ecc87b2c2f8a0be90ec682b0c132a324ca8e9c2004131250d3048487824196227fb3269970e413023ca1056985f4c3c521d730f8587aac3fa617650ecc824ac12b21dc50574907143d0564d384008262415420b710acc8252462761d72a869c200419661eb3056982f4c19a60a2b0fb9826043b32159905749a762b6a7080104c48558c140216b10aca8c2ec12122765065982acc2d661eb3056987b4c2ba60bd30699856cc19e61df304c582b2c14561d6b0619824cc13e60b0b0ae587f2c3f560c8b0ad58212c1a6a6f9305cc97e4c123a485304a4832442e4a09c10bb2879743bd217c505898553290a709890ec4829447a3e0aad056185532bf2715dd16955be4e131215630fff833543b1a43930aee825342c9a0a510f418284c3b121daca1c9c26242ac60cd50ec6827b42bba1fdd04a6859343d060a1317578570c139215e910c05864e2ea217d10f8d8326c153609eb0bf58206c148e1dfb0b03858b4691d6a938636821b4119208130f528d1c4696234f8ae49c20042eb208c10eac5d24e78f20a38aa49c5ac419d23efca249c76443f8a08d8ac49c20c43fa2155115775c24e187e0d0d32729ed5416ca1565231c5bc4e1002098905b289b6c3ad6176b047582b4c2ba61fd306598274c2f660909390987822ba27080104c49b84c10c60a6b0ab58e71415a61fd30b58832c419a615b304d98260412923589141d5b84e1002098905a187d0c4d3e37691a5c8931453123b393909c5ac419622638b109c7baccb3a09eb0afd82eb42c594c138ab195f8cff3a086312e785d0c3bc63e1f0bb5823ac15a615d30fe9832cc13a617b33db253f8e802a0beabbf1d26a410c557e38535855ac571e0ad30fe9856a419a609b31baf54f8e3b361e88b1f1c26242e8609c5057e85c4c2d5a7bc8baf1d978c3ac555e38fd689702cbc7211f38385178e3bca76a2bcf1c8e04daf217eb05f197472e3c715892f7c85f24fbd141e3863887ec4e7d209eb0f5d85eecdfd156e38fff95da419ae52d90b878267c15ae1ea704df876fc3d7e17bf05f787ea4d1c65b39060b96a8ceb460caf06619838ad1c70beb0bf58791c6202629cb071c3004a2c60a6f042287a242d124da30b9887bc4102a1eb918d385904185e16c5047487f043ef22a3105058582c187e1ed30ae987bf416e609ab0af987a0c3ab21dd912175458e13f25ba30ef285f9499922abf0bf587a6c3f7662633ec19e3f4615e174f0617823a41432242eb131c558c3ae60b730bb987dcc15a61ed30ae982f4c2b660a2b0eb58282c16560c8b04b59428cc0f20a6506918fe7c123a1de30f7487df43ef21f8d0aae56e8e3d12173126d187ae4634e0c2f0b62823a414322ef70fbc5368e9186571cbad1c29143d121689063887ec4e7d209eb0f8d87aec2f7608072b5185fac17d628f737f49da8e102a6c3cab51c596c3c8e669d188098772b5471d9b0bcd827ac2fd60c5b05238281cae497ca3866985f4c15a61fd30eb9824ac3b3215990f749f142b147095b1d478286c2a8e3100a851c558c108a0a450537832bcc0f23f9f20648778aae471fff0b539348c964657690446826fa964769dd22a19f48c111a170d3f215f48e3ffe163f0f868785a9a471fff04df9070c2cc279c3066b9570cd3ba280f304e829ac3cd6096b0ab5891dc8a860ad30ae982f4c3fa60cd30515856ac109609b30ec182e0cdaa25bc33811877842eae1f270f8f8283c11be16ef0f6f8777c2fbe659d35e25c08e15be7fc30b638325cbf857fc39ac497ab2bf871db70f9b826dc12ee1d77053b85edcf787659d218e56f0e3d4e0b670b8b82f9c11ce15e70b0b8345c2fce1fe732ce96ce4da8555c3abb494b643bc20c16bce1c26a410d21fa9396c9a7742ad6247735a15070e3d4e0ad73fa1891dc474259dd34ee8335caed252d90b878267c3b7e1ebf0bdf82fbc3f520c172a6182054a90651fd061f5530e999217eb05f585e6c9186680327415230e2fca3101160d85a24b882))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa010aca82e2c55420d34ae1dd30ec2d4e5372a61dc5c3c9cb5743baa6d9624cd6f21f1b044d82a6c13d61deb040d8316c19b615bb0ebd8241c3a8e161b0f6d82cec15767f2b0ac487bb43ac61f6d0436831b4a15608130464821642b4a34f91a388fedc3e120b090bce87a44eb360a14a4edc30042b1208830be887a442b227e4b04648568417420b6d1a7c82834154a15a50f8185adc3dba0a19165558b6e10020a2b049582b4c3fa61d730be989cc2a9b7158935e285c243dd60beb04f585fac3e36165b0f2397cac2b121d630be88564411925f811bf559d6e15d24f6b0ecc8abdc16556b5b8400826543e8608630535825ac15a60bd3051587dcc10965f730acc89dec1a69795bb2a28574c2b56176b19d48218c14d6096b056982f4c1456387aa72dd196c10ed765b85a8859043d2217d0a32dc267c2f7e7c5aad2dc200414d6096b264d82b4c17a652f304c05f16e2b121eed0eb19966cb1266b79234d87c6c113609d904f5877ac18b60cdb0ebd8241c3a8e161b0f6d82cecfe5608593e4d821b418da081304648569473f23fb71a3887c2416121e910bce9dd04eb3730b1127585892cb3715890eb19af143dc20ce105f585fac2cb61e473e4d821b418da081314b0823242b4a0cd133d551a6eb1266b790f8d827ac18b615bb0ebd8751cfe566c9abe4dc5624b5661d62b64dd42ac185d4c9b8535825ac15a60bd3051587dcc8c96091cb44dc59842d4e6feb0ed1830b4c54209770edb875dc14ee1f37044b8325c136e0c770f5b921ac8fd64e1b1d038da9c6b4e1561066985b4c13a617d311d082b4c3da615d30fe982434106a1d73069587aac16660bf30bb5824ace1d54e1bbd88823d4d6f258930f8d827ac6b4e17610ab08316c2b761d7b0ea38334c2da609d30be99bcac15a61ed30ae987f4c196e1d73069587aac16660bf30bb5824ac91d630f4b7f5c77bcf7d61553069b82dfc8fd77bf1136d5efae19ae73eb053f929ac3bfd73eba1f58323c94d60c4ea1f5db7ac12fe4a6b0bff5b7aeabd60b9f253587d7aabd779eb32f5c7fbc94d60b1ebcf5d27ac13ae4a6b059b527aeb4d60b7f0bbf82ddc2f9a0abf277590d2c127d4eeb9ad38558419a616d304e985f4c15a61ed30ae987f4c3ae60d2b0f5582ccc17e6176b04959752cf6d61eb904dc834bc159e68eb9490923ae106a70eba7b5943ae123a25210f0c87a0c77721659121753dae2ac60cfd389c87a0c158630f0bdb5c558cf6226b792c49831643e3609eb062d856ec3af61d473f95979ac19fa0995057487a0c2aba1e990bfe82b0c18321de338a58580c1a5d5e6b8ab18758c10da50ab0409834bc3d2625211c6d569ae2d7e4a6ab535df1acc4d54a6ba9359f1ac6b4d526b9ad3989ae2fa634b9175d5f1ae19a617d3056987f4c3d560a6b049587e8c10c6202f042e89d6290d7434b0bdb5c1ae2fe21def2fd5581ae10020ce905748d502bf570b0f3bd55beae3d72248f047b5deae2b7e16a7299559eae180216410af5877ac3b760b7b05a390eac68e215d4a1d5c7db416ea1ff4aed5c5d44eb5609eb26555d6ae180215890f8d85f443d2215910ec89f92c17421da13d558591c128e15470ef58206c14361ddb056d8256c98e57aab8eb187db410da0b75040987fd4134a17030fbd82ce4143617daa655c316c2b761d7b05238751ca15578ab8b039c1cc10361e91054d85f42a15715890eb187db4d5257f2b8ac497cae16a231c0b795c56243ac617510fb6821b418da081304648569468e234b11cfc54cae177e632bada5994ac15bd7d2b8fe8820c43d2215913a95c300466fe1588b295d40ac3c5a16d704eb8323c3fde0b9f053f825fc16fe15530fb09632c147e702b0f5c82eb42ea261930f48856443b22162d0600856242bf61dfb04f585fac3dd60c5b066d8576c7d3e1641046487e643b425472b815c86ac145d502b8edf95f2c9f9647cb0407823bc8b954fcb8b4b8315c8b9557cb862782c7c8b9547cb8aa998f2c4be23c171a5c9b32c1a1a30c6b1e5d632c187e5d130f5f82b5c2f7e099f0b8782fbc8d9545cb8fb09632c187e0cd70f4f93b2c3f7e5d130f5f82b5c2f7e099f236553b2e2aa61fbebb65c200414021e4130c551b2e2aa6222b36658a2ec1802621305d69b52c105e1e2113159864ad9970cd31a5c82b4c6ed20a6b0431827b473b158cb8eda98dcad197080104c485a0414621631069b93ee4ef720cb304d98e6bc15a61fd30515855ac47615b4b8ed182f3419ae16bf0f4f9f52cc295434b86869ed52fa971f61056f5752e121a4a5cb6a5c2004e5e60980baa5c7ae413720d3f3789830bc2e9e3f311faf9474ae2970cdb0aed9b5a2c2974e4b2f2582b7afc9728ab06005792ee1266373041f5392e3b6a0adf069f9bc4cee65464b858c85662f497081518809db942fa14a4b8f069d474a4971e0d37529ae143d5615ab05698574ce89715b30b5985dccff85444b85b289b6c3ad6176b05698574c19661d7304e997ab2ff171e0d35c257e2e3f9a4138b7c5c5ef411694f8b911585f3aef17431d35bc55e2e18021eed0b239c8943bd61d6905b48776cf789538b8b588e714ab1608630fa182d0c123a269f12625562e14561e2b05698574c19660bb314625262e3ffe177312558a03ac3171dd53b4589b6c3ad648f30bb553a2e2ea27d72bb45c200413121563350587ae41372428b31b98753c3f9e7cf3298550a2e3b6a7cf323858768cd1160bad0400826242ac60b4f2985820bad11768b324599524c6c0d508b860082984174234f90ac882f42de171eed0eb18220c187a797329a451c2eb416080104c48558c159e0d2f2985c33a461f62adb0ecc8849c3ae60b7304798d62415a61ed30fe98fbf43c121df304c5827cc18961f310fa085b0479020d3504a48778c19aa16290f0c8ca02b417222b06175a82ee5e616e5046982d4c3ea6537305f7830042b121d6304cf9402c2c221e110fa48319c3cce17d13b728204aa0171dbf0f5f82b5ccbe57ff38600856243ac60c4f0bff90acc10260a470b238791c2a8e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2c5b04fb5125e95827686bc4bc33843dc21eed0eb18220c862e089d0f4e85bdc189e09f7061698d742fd61f070fc387ef412c61e630be182a8c10267e17052350c5e1802164105f5996742fd617092a6d833942da20c6d1bf55645e3ebe0c2d2b0b5245e3b0a0876b88bc30042b426e172de28dfaafc2f09eb0403999cadc2f0c010ad0876843e095617860087bb43e2a0895203d5685ee876659d259d5285e2d4e6216b90bc2054cace3100b10bc7a9c15ae4de6be0bcdc7cb4b665a6b60bc265c3b225416ba0bc7914151154178ba89405c2fa14417a5ae85fac13761f8727f382f44a02f1f1b054d827ac10360a470b038d23a9fcf63e70ef58301c691e0bad052397bec13d6097b06439ebec3ee963e78abd82a1cf5f61f7505d697bea9bcf0ab92af35d79ebb566672aaf3c7afc3bde75270b2985b94102a08d305a987d4cd9ce166135738315ccbd56ee78ac48291c2a8e252b04f58286c3e36095b3e395ab9ecace716710409f39c94d61dff21595f39e3fae163718805b39e3ac65aa733b385a5c18ae09570feb858dc10260a470f23827ac2fd61f1b05f59624cd78a0897346582eb411ad6767b8b39f19c17de17bf0f768758ccace31010ace855f43afa58930f8d827ac18b61d7b3b535959e148e154704f58286c3e36095b3b9d5c59e180215890f768758c3e2a089506778797c16be08130b238551c3bd60a1b05bd8256c18da0ced046482d443fe97c678ac48758cb0ce0b1f0bff877fcffe608130f488fe42b0cf0bef3ad39b69c15da17bf0600856243ac60c6d05d6833b4fb4e58a30409823242c8e0b510ef59e92c3ab61e910f5485684fc957da784bb9744c3e7d6da7860087604a01575a7a2d385c3cd78965a7b15d8218a8b4f1eed0eb1857ac17d61deb0bf582dec2cb61e470bdf8204c2afa1d7d3b53c562418da0ced046482d4418195aa78b6b8323c3fde0b9f053f825fc41020b7f05238591c3c8e154704f5877ac2fd60a1b0f8d8756c17d6095b0ac49ade48e4e6bc505b6831dc1192702b0ac885d44f4954727860085624d6f26bc5063b9c0ac2ea217d10f48856442c8208c90ad087aa2ea4f16bf2dc385984f70e7fc7062b85fdc19de60270fb0855846b4e09b7066985b4c13a617d3056987b4c2ba61fd30eb9834ac3d560b3305f985dac125626db353582c7c3c8a68bb0f5c826e42b9e1e4f11d0820d4a1d64f6b05d6857bac04f090d35d293f1aff8f0c010f769361caf8d4fc79ad391994b78d57c78f7691b1c2b3a1fd729e356f1e2fa660710fe98200c6d7553c78ab08d69c19a616d304e985f4c175a0ad30f698574c3fa61f3f0eb9834ac3d560b3305f985dac125626db2ea59ccec3d7209b90f179a3ac199d46c7860087bb411060cd720a3875a416d21f8f044e87a74c6ba745d0bf587c1c3f0e1f611ad387ef43e6e0cd30b698274c2fa60ad30f698574c3fa60d2b0f9585dac125626db35358313ccce658a30f228581c12c61e63040d8250c2c460a9b3b9d9e61c13720cf70fbb88e842faa0835389c824744a421e19041e5051ef48e733b0ef287d846b4e1d773f439061c2aa66a6abd23d967411ea6673399d87794ed0e1f610bb0855846b4e7d071b538334c2da609d30be98c3d415a61ed30ae987f4c106a1d73069587aac16660bf30bb5824ac4db60bad387587edaf70f706b344d56e1ecf760cd7254382fbcc70d53878f5c95922c70f4ac1060087bb4d30e458726c3c7c54112a1e5f05af901ea8b0f170f2cc35e61e3d725972acc3d261c96756987b0ae85622930f1de53f439061c3b7e7686a0c3d41442ffd7e878bc3827ac3dd66bc5262e5da1e2b12659d2c518a8c4d78a15912f7c82322950f0bef223d916ecac0e0b65136d875ac2ed608eb05698574c3fa60cb30eb98274c2f6650872f56825daa10f4d0705d69bc1c3aee6f13065f5bc1ecb3a667304038301c13d61deb066d87b6cbd5a7d0704ec8216482f62adb1b535f41e196e3a07295d8c2ba9a0f0c010f76855a42ed21f8f0f9b8313cc6ba6f130f04824248aca17eb068785cc42dee0a3b0b229fdcaac0f4afb0672877943d72170f060085624adf609770ebb8e81c16ee659d31ae9628ccce6765d0bf58201c2c0e159b0fc3827ac1036168705238751c153655fb337d87a442b220ad10b208232469f2508b04f882db43ae20a0d0b5b9bc2c143209250f318e01c2c460a04aafdc30043ac616d10436831b4877208131a7c8d1c42b4253490551877c2bdf70c010f7685f04a1d21d54ab7dddb2cd5f566fb8ac497cac17a17afb9f508c4c466c16afb85d69d52a95f71dbf06009a3ec3f1e1d8105c098d74b14666730bf58581c1a36081b054d82f84ee7568fbb99d903ec3aee0bad3b99832fa81f70801060085624cb3a58a333399d974100e0c070b0394aec13d61deb040d8336c2d0e1edb054d82164a8f60cb705d687edcf4f6417b0eb982b4c19a60981063687884ecb608c8a0bdc56643b3228a10f0c87da4ff52606b055b9124c116d7a7b8600879042b2a16410aa885f4493b61d9132a2822dc2ba62adb0ad599d6aa8f70bad2b39591ee7a560830a23dc30043dda1f15044a8797c16be1db73835901ee542215892c519d974119277bb85a882db43fe967bb860087bb42aa66a6b3c5d82fbc8b7679bb0f8a8225412ae1e5f05af85e043b6e3c5b0f5c93a2a8b77706b043b5e6ee2e1e61bb0f5c826e419ae0bad2a9d586eeed76733aa0ddc201c2c0e09eb040d82a6cfa5576bb85d68335c10ee222b2e89832fc105e1f3f333994aee2ea278aab15ddc11411861743134f8f87c7c5e1e83056987664115620debc5dc5fc417de6f3ab45ddfd94c1761f3b17c09af12c1777f650f9d832ecd3ca0abab79dc76fc175a573abb9dcc5142b11573bb69d970ec133e17bf32ce85c3c96776bc5399dc5624b1267071063687c6c16da3d90b69dc7ae413720cd72a9ddc694121a693b35ad9e56c105d693bad2d87e8c10c60d3f04008558c16860c2f0ba789a7c55b61de30f1187c942b26091d32d498b6c15a6) (ReplayFast.packedGroup 6 0xa6b199287e8c123a09dd14c45b2be2b12165b050398912a95f0d130bb2592be2d6a5a2f055a5e2bef96e170f38575a2be19d248afb51892f32e15f0cd705df8267cf05e1de5056f85634aa1e672ebb97c28ac2ee65d04b397d3324557e17eb05f587eece25e732f8600856243ac6707105b6875b410260a6d04648316c13d60b1b0f8d820c43fa24e413f415c4be180255b7323d584be2b121d63383882db43ada0c2f0ba88204c3fa20a6d11a05e8bea46e7d04ad17c30043dda0ad53f1c5c8be2b321d99048c83464ff517c2f858885722b85f0c010f7697e2c9db20ad50b6a93ce42d69782fb4db82ae4961e602f0b6f8ce54e9d9602fade79ef3c15bd7fcf8515878ac15a615d30659875cc17667fc2a3e7d4aecebcd7bcf8ac6988e2b79f6b4f04a985994c79e468f057758f3eb69e55cf274787ae4ce1d6dcf8be78237c3d726336aae7c27648d1e15890eb19112c176e2d953c7697be4a3ae49790bf5826e419be179b05dd87e1ced0e154f0f4485a2411be17312410875c411920c5b052d8796c12b609eb0ef58206c14360bfb040382dec3d0e1e7b0aa385bb42b6a291b0b36879b4de160893252c94774b0d217910aea82032b69f468f0aef5ad3e2ac6670f04f287ae41372754f0af18577c6b56693730db5d53eac9e160d3b8e82b7a8a9f0cd304e985f4c43f60ad30ae987f4c174a172505ec87bcc1766176b04958be1aac9f09890ab19513c2a8a1d450ba285e243f121f63057182bbc139e164f30db9643c4136597caa27dea3c9d1e23a123479da3c2a9e17f1135d9a5145b2a78ed0f55826ac2b5649793b4397be42fd60ad30f698574c19be08df0bcd8292c2a9616330bb987bf43d1209b524108562411920c5b04f582fec100e16ed0f96859b43ada0a75060996814172a4178a747d1a3c2f9d768fa3478553c89fa0bb6a347c5634ee397a8fbb879623ce91e1e0311d08760cc51f1eab0ad582b4c2ba60a2b0bb98a1eae91f17cf065b85634a49651fd0fe75623ede1e158d1b9394ce4c36e17eb31ae8b6ec94961fceb787c5f3c5b760bb6bb87c5fc4c36e0adeb387dcc3415bd470f8400824842e4215f4b587de514bb894b0fb68782b7ae61f08010ba0825043ae9430faaeb9d75c685e4ee4b687c56342d7e650f2a87dfd548639650f8ef79783a8a1f1f4b24878232ab21f1eab0ad59243e15a615d30669828ac2ee67e0fb36c8a1eabc1f660f0aa9857fc8896560fa00782ddacc1f420f0fdf5183e2ac61efd057e823f417321de3048e8786476ed420fa6078d6acd26e400f0f3b5303ed4d645f7047a9fd54f1da498b0bf585e6c3f764ff72007970f42f6d400fae92833943d726df7287b53fde3ffe6937336c876642b3273f7058682e0c14ba5924b9fbc7d2c11960ad30ae9856cc2d667fc2b6fbd9674c6ba17eb0bcd87eeced4545f78eda965dc89ee61f72e92833943d7250f6b0fbdfd54d9ee69372b7b8a2ec557e75e3069f55bde3ac61f4305a189a7c3d061efd1b038aafce0e21d6d0ba7830bc6d7e0812b67bc32dc740e175110ef89afc3fa144f784ec923dc10ee68f79c73888aa91ef5d250672943de18021d633faa9e3b42fd6179b046d826ec3f760b870b4487a24f57241e337f49c78c2b0217b105109bf244a2e0c5b044c827ac519e0bfb0f5182f8c2cd959778431829ac2cd61e6b04b5855ac8a860ad30f698574c17a61fd30ad9833cc3be60a2b0eb5827cc16560aeb0ad587dcc13667fc33adb87ae4185e287b223b97edc6d4d44778ab187bf43d06160312908778ce2720ae90ee285ed43eb15fb784009fd54f1da17eb0bcd826ec3f7616893d5c9bfa43c822c1704c087a6412421f2d25e68b3bc174a49e8badbd5c7410ed55b7863685dd43d223a3122ee832d2d36f1d8505c282a14130a5eb6b0dbc5634a7da6239215b57ade8d6e0b770fef82ebc16de1de12a5b51ade151a4ab7311c90354176d4ab7a15b94fb410de54b70f9750adeee3a0bb6be5bc7754177e4d36b65bca8c4c6ba1e913634552de89da2380b25bda3a4da6e6d58bc5bcc40411a60a470f238551c17fe09eb0bf58286c2f0a15850ecd82fac12b615770ad798e5ccd395b37855285624abae75d70fd688e42c66f098d32ce8c2bafa6f098d0ec8991eada6f0a8d28eb534de2b7e6636ba9bc2004148a08450f57825bc906e1d98b49bc7aac2b560ad30ae98334ce8954137a06a9475afc6f4e371f9885e9471f54e3786749724c18ca1d98b31bd5f5cd79146378f0c85864123a606b178a828aae46f35a7321b548de3ae61f73056982f4c12d608630fd18348c1246252eb21bdf05c3ee63e2f05e985d0c422d4837a1c685662e06f15630eb985dcc15a615d30515856ac405e36ef048e55f5e10d20a8d216b9cb5c2d4e434b061f52f5e180215890ba885f443f5a15c1046485904174277babaebcc47c3ac555d78ac48291c2a8e09eb050d8201c12b655e30b765475e2b120c2d34749fb4458363e412e6c85fac3e520beb309c82322f5af2abf3af156b5e2b120c9b0b2d8b1bae5af09a7051f83434e1a942d78600856243b6a4a1704429b55c18820a410498834c416621d4905a4830dc126e1d6305c287614150a0b37064b87e5c11a60c2d05448766c10b609eb050d858ec148e0c473a34821b45bb66dc8b6abc2fbc2b121eed0eb19495c133a159d0ff18319cccae46570469826143b0a0a8504d7825dc2ade0c2d3aee88e02ccaf7a57232bc2e143bfd7a5784699295c3b0a0976a52bc30b4d30e6bc4a92bc7bb43ac648570ece82e742fc61e67342b8234cf0ae1d850ebb5e15e185a7e8728285a15e170a17fea42bd765c11a60b530fa997e5c170a1f5eafcbc30042b121d633ecb8204c3c8e17eb05f59ce5c2c221e113d255ce5ee42e7d5131cbdaf14170a0c4ebecbc2e142efd5d9790759245c130a0b850542830042b1262970fc0821042c221e1104888209c3f8e156706169105c3ac609b90fe285f443e360a9b04f58206c148e0abb04368b3aac52f59170f769e25c892e089d0f4e85bdc189e))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbb3109382b4c2ba61d730f1585665e402091cc580c56fdfa01f30184009f8dc7e6208cf0f608230413727d3737f87f407b0021d990acc85afdda0308010ab1b5004c3faa2017900824741456162b0f1582b4c3da615d30659859cc3e16168b05c587aac2ae6158b0b5585dac17068e01049a87a85d4020981066a82b04140608090ef182fe4a95d8e0184008558c3d820981042a98b6c15427f8b0f7e8240c10120be905c999273d40308010f50833543c061718f900c200414ba095d04f489decd639a20184009fa143b064e310f559643c15a60973051585c64123a1ea104ae824d3a80308010eee87f74163260712718824d43d820980ec00c75cc16e617730fb9823cc15a61ed30ae982f4c3fa615b3063985fcc2e16098b051582aac3ad608730f458322c2b561eb3062582e0c3b0616bf27d78ea84bbfe72ff3f7f577fe100209890ab19e1fc12060c5d05c98764c126a1765066a832842d42080905948c012fdff08010ab1827b42bba1ffd20e29fc94126a0d130b6085d945cc208a4b97fc20042ac66f7f353f87ee413da0d190aee856e4838a7f251567824d41a2609130b60833042b9150ff8669981c47d8e7f7f85698777466896f7f8400826242ac6588532379fa1498fe1d7305b985dcc3ee608f3056987b4c2ba60bd30fe98262c14560aab043987a2c191615ab0f598312c94a23aa105c19a9fc13da15dd20e29fc94126a0d13048985b0419822e611b0d5a9fe2ac6787f048183174172609933542824d43ee20cd4a63fc76642b320d19048c9fea4195d787f8eb985dcc15a615d30515856ac6b56091ca03fc7754d37e5bbeafdfdf8dc119d6fbf840085914188a1eaf21c6825ba8f7f0d1f046992efab77f3a610fdf92efe111a75beb9dfc7f147e22725cb1dfdb6fc9b8943bfbe8299b64165e6dbf8ecc9f2fc2b3175bfb65798a742fd61fbb0683970bab37f17eb25ce5a6fe3b460ab93b5f5c6fe86de1562a8dfc26242ac60ba50b9287c9412927d1d0ef15dafe2b7e0bbf066b99de4c57d7abf85c18fd0411fa0afd31b45cafe102e635f0bb358afe111a7f3f060b5f2fe8bb20800ae5fc2b4c2ba61df3051585dccc1bd64bf84008a1ec3c06460f23879cc3c130170bf847485b143d32405d13c75fcfec53a78ed0bf587eecb67e7b3f396c9037c8ebd7b3f85d6904fab67f50df05d685afc187e1def3f1f58cfe18021eed0b2a879542f3a1641046891882aa7f1d730bb982b4c2ba60cf30ef9828ac3ad615ab23078c99a827f475f043b5f8feabae732f0f5c8c69c185e1efd22879643cdbbe1e832fef8580c807e454f056999b64fc1e1ef30acc98b6c3bb24e36aa1fc2c4c2ae9643fbf0785b4c13a61ed30ae982fcc18d60af30bb592f7a807f0cd305159f83abfbf1d730fb982b4c17a60cf30ef9828ac10d61d6b04b592f7e8c1e1e8312908580c180633a9045185e8adbbf1563050c82494b10a3589296f875cc16e61773056987b4c2ba60cd30679877cc14561d6b05758322ccdb2460f0bb287a0c2c061de331f182f14688d52df921785664cdb21ff1066985b4c3ba60ad30f6982f4c3e16090b040585d94edb208790adc5437e2fe272d8b06fdb40cba0940dfb1ae996742fd61fbb389787794dbee72d8b3afc2054da49475fb14e9e3b4801e17eb0ef287eec557e732eb1afc5f9462020a470f238551c13d617eb050d99d52cabf536f0b2985b942bca17e5040a8c40411a60a470b238791c2a8e09eb0ef585fac14361f1b0ecd85eec2e0e1d5b0f1d82fac1a0e095b208f85834e8be0be73e5b989bae8bf785f0b4b8759cd03e6b78bc2fc2ae42b12539f05fb8323c2b1e178f04738313cf96e0a0f2bc5833dcd3de08310fe882e14e3de2c1b0b449ce7e3b927d20a9cfdede42cc2499f3ccf9d67c3e2e0a17254f5d67ef96e431d0fef85b7cc33d799f858b9f2dc863a0bdea4cfc245cf96e431d0aef5867e953e7cb7218e9af1415de0bb705c293e2cd4d651af3fe79e8bcb63e086ea54fc300413ce5f1f0bb396ce42fce5a59068682e14d4d672370b739c27c2c820bc11080831b44ed5709f860085624134215a1383782a22be3f178511159a9aca35e0ae73fe79e8bc3dce5b1fae8f8d6242b6621270569875cc14d66a6f0acc5747e3dda6daf0f0497ab43f4608630eb8875cc2c460ad30f82875ac3e325999381b5047e2ac6581f0fc18210c2dc61ee3051b85e3c3abe0bff05d1829ac15a615b3058b9f2dcf16e0bdf218e9e3bc2b1a33df0abb824bc6b1208b936d75607e19ae501eb40fc759cf96e431d05ab5407e2d7e15bf055c983bcafde0be73e5b94e14c4dd57efa8f78239c189e7cb7050785634af160cf711d08d68448ee69ef05c292354a35e7fc334ee9df8c3e6e0d0f16bf85bdad3df1de105c29c7bed1ee1f36a8f7d4bbc2cc276ef218e96ce43e2e50ef0bb35dbbef5de4d370f8b82e14ecc97aef8fef85f9cd78a0bb73ea8941baa5df58ef0bf899a749dca74ef3e5b9e3bc9edd74ef8f8b85b9c102e15852b915e3be2b1a4da2ac77d23bcd6f21766a477d43bcd6f21f16a877c5e14a0dd60ef85fb87dbc13ce7cb73bc582bba9edf0a0f05db87f7cdf92669d2772821bc3e5e0cdf064295c8aa6df78af060b58dbe13d60b1aa1b7c56cc2f666505056987f4c3d5608eb2448595be2e1a093ea2b7c334c13a617d3323882b4c2ba61fd30f5585dac1256515caf37c758c3dce79e30b735d9be2b121eeb18438c75413d608a926b45a9be10c61fa30f2e85f741239626f860087bb4110617150f8a87c742d3a6f8b0f8f591be3ad6176b05698574c3ae609d334d75c1be3f622beaa837da9ac501e51af304e9ff0abf5f739d219c93b629f5f74dd0ec15debe11fa31412ad482e0a8f5f0d070fc394ae2b75f78c5048e5aebe19760a070b76856243ac64d1d1d488314c701d6daf8535825ac2ad60ad305e987f4c19a61f733eee5a6be3c565d04a4d7c554c8a8669dca8d7c32cc136639af056987f4c2ad608631357894baad5f098904848782419620b7104a4856cc15a6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3e773b74ae38414e280613a958d43df241b8e18f768758d7cc256e90bce8204c194608ed109d6c38616da1d6d53b0b5d843d11a0e18587b7d842fca1e455fb0c56f574c1df61fbb08c4043c8e17eb05f5a3d86d78a0c16fbb0ead84182db761955585623aec3179b0bf5823b4c571a7618ac4821c414e2167104648316c13d6169b2f826ad86d78a1ee1067087bac2bd60beb0ff58306c13d61deb0bf58206c14361d9b0b7d85e1c3ab60b470b2d8791cc5720afb058387b442ba20b8d5cb0856f5b4c1b9618ac487bb43ac6ee610684af9842f3a5869733085eb4c88a50690409823b43cc61f2913a86f9863dda1fc3307485d33dcc315893a0b821c4119217ad0476968a43eca1ea8f330fa9842b11a661abeb8345b8cc30b852fcc61986afae15e6fd30d5f5c2e2dba61860bb6986f96eaa6149307a9862de232aad530c76fd64c20c4f206a82ddb64c3170f206a8f5fb24c3170f5e30876fd5f421553775082ddb78c30b853ea8877fddd41ec618f158a1eb58c316cd269b73186159a49aec630c554c159a68f6da30c7cf4137a0c630bff791862b121eeb05f5827ac2fd61f1b0b2d87f44e73e0830d430c7bac4f4261dcc430c5624188e4051050d8216cce21e061b02e82b7c1a1adaa0c030c30042b121eeb062d9c6e33f432f6b159f7be862f1a5722d7d0c335d9741cfa18eee857742b3209350eb982dcc2ee60a95056987b4c2ba60a2b0eb587a2c2b567f2505c172e8772421def05df8558c15bea1a1063e859f43cfa15ed0ff68d6ac3cee787f0f55826ac2b560ad30f698574c19a609f30aa58d69cea6e1d9978d08245d534299a1846998d7caed1a9a1c4d08d3ecc96d89a1f9808245be343160d06868245c3c7e675f3b43686862d7eed2173508768c10eeeea1060b67a86c51e7abef750f5a843bca0a8d3c7685fad0a425768eb50dade4ebc65768f350f92842c1a0d0d75508779410eedaa1861f9da1c182deaa1843baca843c8a1f177950dccec127db2a1b0529475c182d92a1bfc587aac2b560ad30ae9825cc145617732e82856643b32d4010b8c824743eaa1695049a652862f1a09ccf250f6c843bcae8a11d0388e846d4e35a73587b0283d14380a111d08d69cc51e7abf60508305c13720a8d3b438753b814326bb34a2602871e4235a77b9087ae46c0e0a8d3b43a60843f9d8f21a2b78841bee4335a71083a6084f28a1fe7209285c34a78a1d990474979bbb643bd2104ec88e846b4e087731479eafd86421e450f8b824fccade733ae190da3a4182e6e79387c6f486182e0a8d35bc984bbda43081518808234c3f7e08cd6a906d486c51e20a8ea90dade4e57d95218f018760c3d565cbf0ad5614862f36430efc90c2e443ba1b92185dfa9084cdb21f61066985b4c13a617d30bf385b7c2bbe0aef056987b4c2ba61fd30eb987d2c3d560a6b05f982bcc2ed6092b611087f7c11a6dc2116dd8583574421e0d71606e8862ac61d630fff82c348c1e1e830b018778c8a9e0c130aa7826e4557e6324e110c2b3419be675f6610b70862f9e6dcf3752858354081cc218fff8b6ed28420b0d36ef990fb28431e0d05d68237b4843f821056f85b343f7df8218ed18234c3bdea820cc10c7bf4d61e0b82d410ffe042c1a15bf68107c08669f609b92fdf7408755820ccd068682f543faaefc1061f8305ca70e0bad04177bf06b21e16bf3259bc7043f3a65450ae982bcc1916176b6ae0856643ae60b73056987b4df0820b2b053787bb4188ae3c1219c89eed4781e3c1d6e09696347831eed219c98d754b82179d0bf5878f43f0e1e62d6e0e8704f1da71390bf58250c66c1d5c1860c82864187ea5c18f7690ce4c6ba179d0bf5829bc188a16a319b08edecb66e61c4f8e0efb048c6e0c171dbd8c69cf5ada1c1ad2c820fc3a9e09b93d6b6fb062b321d730bb99e1fc15a615d30601833cc3be6172b0435875ac19161e83041ebe1043e461f251dbb889242ec9aac18b6fa0b0413da90410f0c85664aa7ee2c1846f95674175a0cdec160ecd04f0fe091d0ecc856641456162b0f1582b4c3da615d3065987c2c12961f4b0f5582ccc17e60bb305798592c6b129041040098b6c51420a19231b82304158216e90f60937142a9e0b99040487cbc3f8afb410641826242fce09b910ad9f4dc142a08df0f1287834e925fb418ab187ffc71261e830f0185f64136a17652a1f82c3366831f9d4ea0876643dd21f2f0b229b2bc2fd633610611a5a033a8308010ab187ffc3ae60b730bb987dcc15a61ed30ae982f4c19a60d330ad9833cc3be60a2b0eb5827cc16560aeb06458232c2b561eb31ac4a41042fcef8410437831155482161904c0827a5f4821e830b018780c2fb21de3058685d942f2a1e130aae7e90611fa0cfd046f8553c13727d36d520fc9043efa0cfd198f7c9062ac61fff0f4185ff42c061e030ef182c3418265d1d1d1d85fac66c2094328df911dc2a9e0b991f53826e451ce0a51155f830a449ddf8418ab182864124a176558208778c589e1603112487a0b60832b810ee28f09b208317cf0bf3a81063d722abf3af1a5a03ff03e8810b6f8577dcd0261fd4cc09e5142a9e9b810eb985dcc15a615d30515875ac2b563aa105c1aba042fcd9b818400876642b324d0514d587da414ba1ee904378260417064dc50f978586415421eab0ad587f142f9e0ad30ae985ae4194a15b30b598cbf4142a3589040485cc43df20c232d6c666062ac6787f048e8566414561e2b05698574c3e161eab05d982e0c3b0635890bf3aba044f8a17d92a576ba062f9e6dcf0f5c87bf42a9e77e54b40d567419bde68184f6ab2043b0660710f55856acb21e6b0f05698574c2f9e154f051585dcc2d721d990acc9f414f97e086f0bf3937143e5e0ca50fe297b9359031ddd0601856643ae6177305698574c2b660a2b0ad58d624838a0b83057e9b73c2fcde8818666a2c048c72e0810b5f8d624ed0a7f7f0ad9782061312156330feb1c046b12092d069682cb42ec60ce3050b96ebcf28a1f4f04dc9f4dc147e16953bd771c062b66) (ReplayFast.packedGroup 6 0x16c704bb8325d95621f4d2beb85d9b95633d7f32af62ac63d4e0ad70bdf85a9c133e82b10fa6b0ac6afae0c16c158c5c3c3b7e655f060bb6984620299a132928791b19638a5104a77d2c62d9a7b1cda58fb245f1627e85189385a543d2acfa13c3f7e2c68d0a0b830ec1823f42bba2aa13c3f8a3eb116315630ee59a50c1795d0b18bf38205c2ece0ccd21a5702c63ffedf3104df7fcc6d792cf116f98c21a4182d9f31860087f441062e7310aa88316c2c8209eb0fe094f8bce630c010ac487f4410620b510aa88ffabb66315d304e999b63d6633dbb065e828ac2c561e2b049582b4c3da615d30fe9832cc3ae61f0b048582ecc2ed617d31ac489b6ccdb2b931040487dc42ee27fa911e0b14c62d321ec505fc85d937263080104c482ac41162098104a482464724e0a790b4c744c618020b050682831841131c131db18bb8c59c6208d35de8a78c617caff10f718c289c11deba30e718fef442ebe09675d186d8c63bee088f5318bef44109da6318469aef45f6220be52cdf6e8c7d0620bef691882214170af2310469ae0c3e4637d510fd49bf73a463ebd166188779417cabbd17de885dfdf622659d0bf587eede6a21f16e618ee0c5f7a2177f05bbbec443f5217eb3b3785e6c3f768dd10f8b6e0c641d64b9d0bf5bec43d0631d8505f7bff4390631eb3040487dc42ee2098104a485ba43d8a17650afc875e3ffa3ebd163e882f94c68617eb05f587eec1a0e1f8724ec91a743e7a1fbf0aa9ab7438fa3bbd10fdfbef462aa693d0dde8c56243ac6172d2fd77af462ca60c150469a4f442efe435d0f9eb3c4327a309bd56e878f463e16490f064570f46137a1dfec1e8c7bac9c9216890f44aa184102ae460d6e8c7afc3d3ef5d0c6e8d178de6a1f5d18587826242ac616bf6f68825142a8a1d4506138215c14ae0bf70fb7a27455aa209e6c4e8f47443d6e1fa94848747462f0ae09104d482ae42eca40fd05d682b3413ddded1cd688349c12ae1d5706778597c3abe86d10edb85e141572d8d105d685a7b0da317f10fd482ae4170a9e50cd68c2e1549a20a67051b878dc2f1e1e1f3b34829ac12d6156b056982f4c3fa60cd30ad987dcc1366e4d1704887ea42aee0ab9229e82eb4117de4d1d6a882c5b49a30bef055c85c3da6a20ad7686876346159a51af353582004cdb27fcf29c5b35441301d0d18b53b824413520ae505f2821a43f5263430bf5824ec1a0e0bad73a885f5c6b561e770b9f82b34d26de7518eb385d9c102e8c61056682b9ca35e6a6b2f5699b64a46e5d1f0f737cd46ddce3101389774d462cc2c3510463ab5442e8dc351dea8820dd5aa20916dea8c2b5d5aa21d6705d6b15435aa308693de173546ad5e1da90ad48d624c9a615b31d9c82b4c42e1c5518400a8544135208690fd48205c2ece0acd29c5946bcd4d61e09048482604196264d2d0a8d957ccb3ada51218e85d9c159a0816cf28d957d34a29651064f92d75eca317eb0fdd87c1cc4dd9651e3288783c893ae090e328d9675b4a20bad2b718343bb4a35b397048669462f6e0bad396c6a94615be082d043b629463baa8f910587820043ffede910b0a87854122a09270f2b8203c3b3e1f9f052f830043bcec6610b0683434113ef5910adb85e1543221661069a888ac109630eb0ee782f4c8f9e096b0b7285f9462027a4b0fd18791c2b221e910b118248c2fd61faf05f59c45c2c818f918fffb9e44131e0a5f5330823fbcf2308010ab187ffd7d2216150f0a824543c3a09270f2b8203c3b3e1f9f040ea56442c1a1de706868227deb2215b742c885e15432216fd0b308778c52760d34fac8f9644b42e4fe335e265647dd229e90f2c8c3434113e72172d0b616462b6e17853d8e858341a1a090d044fa86442cc20d351795888ac1716769d0f4168646ddce41bb33af98cac691dbe918587b7a46f96e0c16cf48c95fc1001ee918ab182e2c4c361f8ac748c75ac16d6176b056987b4c2ba61d730ab9878ac3b321599183dbdc442e31ea91da90a4a83552309890f588d624101217710fb882524ff521ec50fbc70a4618021589049887a24192ddc918b9f833343cedec918400876642b324d052e82b500412326cf90515858ac13020ad30f6987b041716158b049a83354ff1617b706668d625da01d09184dea4246170ae091b4df9957b412308d3302e7024615d20ce92cec7fc473e224b9cdf88c2fac7a0e9f118bf598d0bde231fc30ee085d339e23407f32af63c463d7aac60fb88c20043d420b19049a825741239a7118f318258cc88a3b7afd88d8d0cc6b9bb118f8582a2c15a60bd30515875ac3b56715cf988c30042d6a0ab505109d523c623178d0b5382fbc3b7ea0e131afb30442b7acd110587afd839a231e4524bc91f954a22161d0beb943558821a5118400b484414d216690f34857dc3e1e1d8f0f0087d9c131a160f2eda830d5fc220985054282bdd95c21ef6ff08dbeac836a68e929f2875cc16e61773697082b4c3da615d30f448292c3ad609330aa587f2c2b5617310b3889b6c15ee71e90ec182e0c3d8a5548e908c200558220a8d0bb08558413ce0a170eb382604dd4a0bad0ff36b046151a0b16e608c2c3d7ec21e4524bc82a342b7a655f058ba10438823775d0ab161046175ac7e10b4487a243ae208710538859c500c209eb0bc394aa42f5a0b4d0b11961a4f7521e9305519a1a55f42095304328245c100209894af0878c4698217972e34830138fc308830ecd82e6c2f361f9b042da1b8413d61deb0bf58206c1436155b047d8751c3df60887062382e3561c2531d5bb087eb47cee27510fdeaf98414e280613b2865786110616890f44875c410e20a710b38a018413d617070bc394aa42f5a0b4d0b11961a412c67ba90fde82a8c3f3a686957d0821955dc209e753706bb86155e166f3917875cc15a61e0b05159f1441409a6e1936d991bc3dcd86e18ecd8216c13d60a1b04838291c188e6c44e570d4524154623810bf594c73a5c315890ecd82e6c10b609eb0ef58286c18b608fb04838291c3a8e171b062382324171a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d67058b8245d8591cac98fff832343c2df2c984c29c2fb65931f1b064d827ac2fd60a474df870b263d7e82c985f7b2d23f99316bf04deb6343b99308010b5fa7a84f57e0a19049287aac135615ab056987b4c2ba60cf30ef98292c14561d6b0f458552c2ee6460f406487a64128248aee864c5fac140e16ed0f3687cb4c97d80c98b5f823d4136aa748efa4c2004131216bf04a085c441302094925b482c842e4a4bcd0f4c69d26100216bf0f3a85d041302efa1059087e5412ba1e98e5a4f36256692088d38346cd27c09217f15ea482b7bc69308090bb887dc412927fa962986f5263b0a95497bc48305417ca086931a185fac973a7cd97f98655262cc2df310b5fb21243b4608d347f8831142c8ac64957249957caa1e1ee70b739b2bd981217eb1ac48341d2a129449276c82b9c3d62ebf1040b6b9262d7e3dbb0f158574c17663589061f829bde8120caee324c26242ac616bf56a887b9c2dcecc0905d68d624102e1eb14a248f6ec197a0a2b0f1582b4c2ba60cb3060587c2c2ed60809554885dc42d8609490ef187b14933994498400826242d7eaa7139179f28c16e61f730f6982f4c1416c830e424c7efc137a655f060b90c747d5672d8f024edac55f120adf5fc49127410edbf89e848ae8c43f7ea0910bdb6be263b6adb895bc4bde27a1225bbedbc4f1e2417d617eb0f238c405f711c789a18e96ce42ecdfb89a24e9543c2ecddb8985db85f9dbb121fdf046987915e3e209b9206a925e510c2bd890f9ebf025d2128908dec4da6ddd361dd898ed1826f51d61ed898f9ea6624d95dcd898aa9aa6231b131eed0eb1855f416fa1e2f3aa18345b4b1316bf136da3bc5b662176adcc4c7c5c2b7a4d36ccc4d8a742fd6f5b0d4c4c5afc2ca60965136d875ac2ed60ad30ae9875cc17161dcb04e9878adb1121dff0bff87d7d15121f1704348f6edcd128d090fef79a262b1aea89693899cbc2cc21de105bb9f414c77dea898ef2b52242cc2b888c544c58342d069289043487c5b2513655f0f8bb9225a912f4892a8787f7c1a1a093f2d0b91f3c16ee7e0f06977d2272f62672f0fef752263d72287b0697792262cc216350fefae2243bca672edc44d9b64ac1dd8898edfa222331131589064d8596c40820bd0c444c5efc7b76f309538499b64fc1e7d0536df876642b3265c54584a5c24420e17e705f387b9c2dceaff11cfb9c9732e1308691b03b27c34e1325f12674974143b3215993f0799715161221076f98b27c31613c09104007cc261002ed095b588d69c99d25d050ecc8566450f665c564f8b0244420ded098fffadac42b9a655ec684c5afc6b4e15992e82ab3c32a130925050cb8f44570252df0bb2875cc2d8a0ad35f787a4262fd60a070f2388c1b12130c010ac48758c17d6179b35e287a242d12c609470482f442e5217a10b2085ec4112630dac704c56243ac6089b0ef585fec112617c90b3671826180247110fe0a0184c6de0b90cd04c5afc188a16450fcb82e5de8123dbb21df991bc2ee626db0ae9856adbde1fc0984b1afc44d78a8860ce04c5afc2fa621bb375273026176643852c427d0261456162b0f15824ac15a61ed30ae987f4c19661fb30eb98772c12160bb30be98200413121fff0b5f9fe75726208090bb887dc4129209810f66832b43d8a7c2ed7f8c870593e1cff1a03c87bab1fe31ea76bf88234cd791d7f1b5e482fbc182e158d7df871fc756e2982110837efc610d26238ddf8c31142c8a43becdf8db6749739ebf1e1f882f944382634304ad85fac14360d0723d7a66c4a991c3f1860087bb4c53a62b92aeb85facebae1fbb067d827ec1a0e080704f5831ec3af615b5319f822d417420ad50b2082e35d4e1e9f1e93882efd93e30b0f0f4fbc7c61572b1f18ef78267c2e1e81f0f0f8c220c2e0e17872654607c76de2670f060b6fbc62d7e2b1eef78c5afc3b060b83047e82bf483898ef18b5f82594de25b6f18eeab85c575e216a77d788305c151a4136fd78fd9c53ce1baf1cd38b33c42b7e16a7043b87d8419ae15bd0b5f8305c3b0ae9b1287f89b6c3ad6646f0569875cc171615995678e8dc43b31ccf18b308305c2d4e0a8d35d785fac17d60cfb04fd8341c3f0e9e710b5f856fd86e208970ade82e34abae75d704038581c3c0e09eb040d8286c18b60c7b0ebd82a6c2d760bad0bdb856d4dd4a4bd7065baadc4130a0a85055b85adc18465b3719b0828547a36be60d5b8c5afd3d4226db0eb585dac15a615d30eb9bb18346e3d401474870dc62d7e55d73aeba46c4100e16070f9e827ac10360c5b063d875ec15360bad0ada92f5c187e6ea50b5f8335c185e1d854f5089b6c3ad6176b05698574c3ae61e2b3f07785c62c1a0d0d35d785fac17d6d6717738a79c62b7a655ef738c28d51ce28f615950639c76ce2f6719dbd821db6ce30bad061f759c62f4e08a70ba3856f4b42e57d7056383334175a0ca6cd38c5fc5a361ea71f78885e7354e31f0b064582b4c2ba60cd33b97749c728e2170f0fdfa71c43d3edc70c138c20041902a9b10b93771c753620adece38c775518e253857b289aebb18e30c170ac690c7459f26baeca38c5c3c161e9bb17dd8afec42ede0c5f04af8779c2ebe171f0aa987af4157290713052856db20e316cd0b5fbd2c519620d0d3e9b8227b7f63b7b10aa9aa6c42e4e17e7055c82e144f62e9b0dbd8c259d4f621f16cbd8c58341a1af2a0d3d8c9ec5ad42655ec3d8ebe84cabdfbb18b0a87c7d53621f5ecdd8c7755fb62d5b161d8a4ec547620ac72b8e85d1b27630b772b8e87c5b47631553684870ec63bce571d0adb7f6c62fe21fbf0aa985a9dab62f9b10ef385634ce5df5b18fdd8341cc95dd5b1860087bb42e2a1f1505f394e1466b5f9b1bea8826f5c121d9b18edab04c33363154732227a6c75f4278aed4d8c7755c361c9b18bd99c6fc3fa608eb136d746c62f9ae310c8d8c7d354e21e1b18ed187af4161e0bbf0adfb3ac42b121d630b96a3ac4d791ceb1c7888305b1d630adf4b58adac610d21fa90bb365ac617de0ab9455882b1c3aee) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d630fffa66642fc60aff046987f354152b6990ebb87914b672cff120c3666676332e2195b4cb26663ffee1990f22859db63331fff063fb88642efde1998fdf87ffd96d2eb690fe6859db7d33099f616477a663ffe09df0f8f8777c3dbe17570befac2636d3316bf2225baa64d79217bf5c4c877553532f89904cfa0b2335330b1f5e4c7aa663ffe1da3614c833bc183e091f0af3ae264f96e1fcd7b3470a663ffedc99057faf2675932e498ee4cfb26589326bc8f64cdaf255933086905b385c5c3e2e0be75c4c87755c431e4998fdf85efd8933655f0fe6ae263f133fcc915ef6e267a1321ddf0b7787b7c2e4e17e70434afc64cabdb099df8ca0b23a13357d7433085d1d4cc216175f8cb02c4cabdbf198fa682b7d85627cb7048b6bc6617de16bf0fdfaa62411a65ca54458bcc642fe225f16058a6c6563e21d8563f866c66110a0c450b5fbaa4569620a6ef98cedac5c6321fff4a50bd9c3c6331e456e8c8305c6b4eab714c10a5c23ba330a8504c2b346481aa0c16e68cc305c14de78ed0bf588e04195d951984cf8335c2d7ef6e922a182b5d803208d30edf830042b1216bf590c858443c2209110ba487d243cce1f274ef487f35415235890b3087d1d4d9208690ec2aadc530428ff10be38841c188a16450be88209c3f8e1f1b4a24827ac3d621d7b05239e794154db219d10c875fc3dbee2198fe6b0b2344331eed0eb185afd4032f66965a4a05a418860a430b2185f7c2cc283e91ac485c5c863a1eeb0ec2827ac2df6178728288318c188a16450f9a875bc3b5e94490b9887ac42e9a0cbed00cc7d3516d1c019e7f487c9c3bbe17df0f6f87f7d8592c369475873fa63f7e95e94ef4b1fa43cfe1d7f73f4c29dc105ac2c8e3f4fefa43e9a8368fdf4c7bb43ac6f66941f4855f43afa0b1d064e825dc3f52c3e90446b05a57952e668e1f4c77841a2d83e9e5a4a82a43aee1de10b8b677a62b121f4906338799c2d8e082d6054877843e8d95e98bc2b0da43d4e1eed0eb1bd9a42f7ec2c904be855f416fa1fe3068b821a42b1afee95e54aa5a43d721e2f336caadc3fdd31661218e82fac2fd6ab714c10878bc420e40e4fb74c5afc2ca615530b328259416ca26db0eb585dac3ed60ad30ae982f4c3ae61ef304a587aac3c5616f30f25bb3a4166e15670fefb6da43e9a5b9d52c489cfbd9d315890b5fa03a416920c37049b85d5c3f9aa0a90b3082d9c10d21de1064bb172556e2646f0ecc85664db7e15970fcba2c2490da0b975074c3294e77e0996c074c5afdaed21f276db487d34185a3bdb05e6b42c410d20a8d3bd575da62b121fcd6db487d2418ce1e67505493ab51fe1db69fb34b39a59b11eb698eea828b596d38ff1505462da706d2d5693e5bb0da43f7e1fcd0ec296d2b86d317856cb460da62d7ef56956b4aa6c53f420b8534ee6b5a616ee5b9d0416ae623ead316bf3daa8ef6baad316bf7cb4877343f9a081774b487c5bf2d316bf3daa85f9bb2d316bf6630890fbd2d3178566306a5a6d7921dbf44b4c83ad02d2a9b105f787efc2f7e08d374f8705a61a2e8169e164a82a42fbdbe698fff823fc15fe0c7f60548277b9cd31e7f0ebfb0b23ecd31fff060f8587c123ee1c8f334c25dd07a216bf4e04bdaa4102a1eb904dca21843c5e0ccf0f7eb56a43bfef4690f9e85af47b76096305158250c15a61eab06758560c4f8a1dc50f9685c4be8d316bf38df9eafc4d76bb110f55826ac2b560ad30f698574c19e61df3052582d2c3ad609f30aa582bac2ee6a7a904c282a14135e156f11c085fac140e16ed0f96823d4136a72293a22a6224192a0bf5134d69ea62d7eab716fa4ab6a5e59209af79d4826d52a42156f686488e03e75308010ab185afc3cea09750ba0826042c3209210f4c92f3459de161328df6b6a610021fa5053287d64153268aeead4c5afc3b4609bd05c296575f5527abf135daadc42fd61eab04d5856ac140e0ad30f698574c2dda0cf30ef98292c16961d6b0aa585dcc3e5a1e6d6fa4976a4c97e09b4fb54d00b43b4609bd05c2beaa42fd6caa97954878bbf55308830bcd87eec3e0e1e897e5485a2395530c9b0b2d88bdbe5535ad76e64a7cc42fd6156f0f8d85e6c5a824e9cfe54c5ef5e621bca984428779411caa4a904bb87914108a1fbf0ab7a7024137adcc946c4692a62d7e9c09336cb42a43bfe0c450b22855bc135ecc091ac4bd0247b76e0a8e854c5afc137ae0a9cf50a3623415317bf6054c7ffd0d92972904a28309c2c4e0a570afb85dbc103ed72951d891efbae53086904f365ca6177e1fff7194828742c3a17a70433820dc143e1f7f59948554da1220869048b6cca62bfe08d34f1892efbc6531fff0b5fbd7242ca61e5304a98554c10ca166504b28759416ca26db0eb582dac2ed60ad30f698574c19661d730f798302c3b9617ab04858274c3c56a12905138789c2caee1c9060f684a6d7929fc97a1482c3db852fc291edd85a9c3f7e080104c4ac8a4146216310f188331dd3e2605d062285914112e17970ecb90ba410121ff93fdc9b8e41385b229860085625111216112756acb2410621f46fe14c2c9c977e175eee14c2f9410d21f1725ce85fac3e8e6342fa14c30c4118e1e970aab82cdd0852086905b3610a67b76a8290622859143c8a43bf064b6a0a71d923d473f0799b64fa0a15970ecc85664db7e1f97458482e5c194a3ef704cb67f263fca1de556e4a1f24186208c70aaba3b247b767e0f0acb87ae416cd87c9ede482c9ceb7e175eede4c30042b12d3c90b08878442aceb2c905e887d1ba793d9b17d64826e507920cd7416460f26100209890ff083044114e3f270ee36b7262b8e1e973adf8213beb9381c9055c87a9c2d4e6bc952e4c2b5df391c5c9ce0499b653411f9c9f0e4a4724161e1e9f59a4bc72411a6d091069b7c727d3e2088576c4b3c43239308697d647872618ae1df70477b0b2303931f390b5382b5c19ae0b0f35e487a9c3d3ec2c8c764c56243ffe1d4905ebb0a44654e0b36d364c56343e8efac8c364c22359591fac98fb38779c2e8e) (ReplayFast.packedGroup 5 0x7cb70f55826ac2b561f4d056987b4c2ba60cd304f985dcc2b321d9937dfbc08563e1f939cc9c87a7db27315bd4f1c664e619aee93984cfb78e415be1e9f4164b88643e9a1dcd0416a04e4137a0b76c09cef8e598b21fbedf1cc554d20b1de398f4fa78e63d4ef639060b6b8e76332155342ec638e62aa6cc58fb1cc30042b121fff0b5fa57642ca6155304b289b6c3ad6176b05698574c3ae60b8b0ee58274c3c56efd90520830c43a920b49046387a5c17ae0c37049b82cdc10d2d4390fa687f34f96ede98ea1cec0e42eaec0a90b309b6fcc8de287b0acc87664172e4dc50fcb8565d16121eb950746c0e66b4e287b4684856643b3215970b068343516121eb9360b87d5bdfb3c7d905879f2dc3e9a6bc90fdf85a9c19ae0bef0f5fb62238fb31fff51ec823fc15fe0ba70eeb85a3c10be0c7f04ef85bfd9332e3d90fa6a6663c7b3bbf165b468f66836a16a70f76ab764133a1fd70eefb5da43bfdadd9866bad765bd321fcd0fdf6d767b6d20b5f5f4c6576619ae0ad70edf87afdb3b185d98f6fbb16598b2b198ececf2b6516b2088505879af2410d216a74d6cb7a655362e3990fa68267c17de1fbf046985efd6de21d850542a5b6413a2d6d91518bd963adb340d5536c65b67f5b286d9536cfc3641a1a17b6c36cf818522b1fad985d6bd9c4d96e0a6ecd6cc7754170a1d856bcc72b662c1a16a75dac82214161e6bc9043485634131aa75954d8b8e643e9a099f466c8247dc2b21eeec66cc7efc11a61eed0eb1b23642ba2c9f1052185c74153ae1f104f5876143dd66bc50ebb72367a1b21d85786cc75ddc2b217b6e86cc30fc3dda1d630b5f9ba9512d2e319067287ae414861e430b8e82a75c3e20a8504f5875bc3eb6163b689869d662d7e08df64d89ba952a31bb598fffbd565536292590b4785634181d8b59d9ac82c3d5ab1b359840087ffc3e020a27069382e9c3f4ee55954d8b316504e2c25905636b56619ae92590edfbd567a4b20cd70b8782fbdcab36bc904348267c2f7e16a70f4fad964161eb8995f8ca29643f7e08d34f2cb056522b30c3f70acc5afcdd4ab258e0acd9675ecb216bf0bf89af15c9419e59c3d883434187e659d35e2bd966175af670db2cc20042d7e1dd5452c829a42cd21e6904b48213ce86a1fcd57cca97242cc26fd4c52cefa643e9acb98d92cf26c55e31d25985469af2324b31e9f54d8a896615aefc58e12cc20b43bc2a0a8fe2cdaf243b7ecc595528b4163d8b31d7f702c87b7b98b31fff0bc2a61642b4e088f0bcf831fc2cfe1d7f0f6fb0b243b9afcc9059f661662b7e0b0f35e4826f42d4eb6990fa6b41662f7ebe98c82ce9624157de0598ad387b5c2fde8f98c02cc7ffc2d7e1645062285abdd6621e6ed7ccc77543f9acb68c7ccc7ffc2baee7e9063f75e663dda1fbf046987f3557321d9d20c3875dd4152178717c096ce35733099f710c72e663ffec3990eeab8e6417ae9399abeb82d9bc7336bc97d30ae263873316a7066b85c3dbd320ad704cf876fc3f7e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xb2b8c93cc5c3c18021fff5a3c829042aae0bd7041b878dd90f20c97455c85d5d84b20b66da3cc7ffd10f21f7f067f87e7c10bec8790b3b8785d15721fff5f348778413bdc8798bf8b7ee310f31ea70bdfafee360f3155f5fdc741e63ffe17e104638271c174e1fa70b33afee615729f38efdcc30042b1292b9044285f942e1e85b9052082d24106e0c3704c485afc15729e390ade826f4197a3dbb0bab82cdc1456162b0f15824ad41520c450b2282b4c3da615d30fe9859843f2e0b970659875cc3e16090b05d985dac2fa6b9311ac489b6dc69185b98f53a26e43b7ec9b90b0b85efc1572bb38e4dcc7ffc3c2d89b98fffacae583721f7f055ca78e500b242d8e0dcc76fd7d720b5f795c6fae7f5721eed0eb1877554152431d0f75827ac2f0ef2b906218290c3dfeb461055ca78e3f573eab90aef85f7c1572e938f55ce2ae43dfe0ab9445c62ae61572d938f95cc2ae58e71b2b98f3f82ae5b17192b9855c85c3c2b7e9e39216c82b5c3b7ed8b90adf830053c72d4b904208799c2b7adf38ea5cc7ffd89720aff042fa12e3897317bf4f9c612e62b7a1fff65b48277bb1731fff0ed38575c18fe1d7f4f9c622e62ac61fff063e829f43cfa0867041b8287c2bda1fed6d9c87dfbbe73cb690f9367ce78e7215a70f6b8223c3b3e179f0b3f855fd3c7215bd571c87b7b8e730b0f05df85a9d767315bf7c9c76ce7536215ff04698245c10d2a3390686878fc2b7a7cb705d6b7243467315bd0fb0876141306) (ReplayFast.packedGroup 2 0x1e376cbc877543f9a0b370aa982ae544b1d9798bab856f52731e9798fffa99e562f217835fdc833fb62f31fff04dfac1e55cf281790adfa2ae302f30ab94f9c85f7c3aee1fcd471c85ffb5cf30c2d0416a59e42bbe17df13d8ae2632cf3a9b10bffafee34cf31fff043e8297c13fe08ff055ca78e515721ddf0fe6b0f4314f3d0790edfa49e4151e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xc690ae387a5c2bee168f04c782e3d7f71cb7984c487ffdfaf20c3106248331c2d2e1dd70feb858dd7f71fd798ef7a29e43e9a170f0f5387ffdd2f208c70aab82f5c106e) (ReplayFast.packedGroup 0 0x7ffd96f2))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 20 ||| neg 32 ||| pos 43 ||| neg 49 ||| neg 56 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 107 ||| neg 110 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 20 ||| neg 32 ||| pos 43 ||| neg 49 ||| neg 56 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 107 ||| neg 110) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 20 ||| neg 32 ||| pos 43 ||| neg 49 ||| neg 56 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 107 ||| neg 110)) (b8 : f 8 = false) (b20 : f 20 = true) (b32 : f 32 = true) (b43 : f 43 = false) (b49 : f 49 = true) (b56 : f 56 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = true) (b107 : f 107 = false) (b110 : f 110 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 41, 65, 86, 99, 113, 168, 193, 207, 214, 221] := by
    by_contra hno
    have : (pos 8 ||| neg 20 ||| neg 32 ||| pos 43 ||| neg 49 ||| neg 56 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 107 ||| neg 110).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 41 ||| 2 ^ 65 ||| 2 ^ 86 ||| 2 ^ 99 ||| 2 ^ 113 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 214 ||| 2 ^ 221).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h221 : (2 ^ 221 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h41, h65, h86, h99, h113, h168, h193, h207, h214, h221]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek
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
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b110 : CertH5.Sinz.extAssign p w 110 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (110 : Nat) = CertH5.slot 45 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (45, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 45 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b20 b32 b43 b49 b56 b84 b96 b103 b107 b110


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xa9c029d0e4e832701274313b004e0f8e83c740e38363a0b1dc06383a3a0d1d028e0c8e82476011c1e1d070e818706877828700874383a0c1c041d0c0ec1038003a1fed07f603f687ff70df607fe82fb407d83bda0ded81ff017b433da09ec01edf0f76077681bb435d815da02ed873b033b409da18ec08ed0076e1f6c0f6d03b686db02db43adb06b602b6865b412d802dbc3cd81cda066d0d360536809b61c6c0c6d0236861b021b700360fd683eb437f817fa07ad86eb00ff43bfa0bac03adf876b036b40b5a19ac09ad00d6c3d581d5a06ad0d56055680ab70e560656812b43158115a00ad837f07cb41e5a072c1b2de0b2c1d2d0696814b064b4125b009602fe878b41c580c5a19fdc3458145a09fd00fe0116870b60c2c042d0c1687bf03bf7c1058005a1fcd07e603e686f360bcc03cd0ee6837301734339b8273007340dfa1afc1ecd0766c0d98359a0acd01660e66f0666057e813343198119a00cd87d303d340e9a1b4c0b4dc069805fa1d4d06a602a686536094c014d0f26839301937f0d260526809343898189a044d861302134009a1f8c0f8d03c6e1b8c0b8d01c68763036340b1b0cc604c6806343d181d1bc0d18351a0a8d01460e4683236048c188d0446802307c341e1b81c306c34161a030c1d0d0686c0a18321a090d00860f06f838301834341a0a0c020d0e06c1818081a180d0406000687fd707fa03fa86fd417e807ea1df5837d017d433ea09f401f5e1ef40ef5037a86bd02bd405eb0e7e0e7a833d409e831eb823d003d43eea0f7407750dbac16e806ea1d7506ba02bafc32e812ea01750f3a073a819d61a740a75013a871d031d408eb861d021d400ea1fb40fb503dac376819fa0bb501da0edaf06da02da866d41368036a1eb583ad01ad4356a02b404fd0e5ae0cb404b50c5a822d002d43e6b079a039a86cd41668066be18fc1d35069a814d064d4026b0f1a071a818d43468146a0235c3868186a08fd007e0fbe83df604341835041a800d07f5783f501f5437aa077c0bd501eac3ba81baa05d50dbe04eae01d41ed5036a86b502b5405ab05be0e6a8335409a831abfc11a801aa037d0daa05aa80d561d540d5502aa8655025543cab8395019543afa1a540a550e2ac18a808aa1855042a002af0fca0dca835f41728072a1d95836501654332a057c09950cbee01940e95034a86a502a54052b0e4a064a825f43128112be00941f15078a81c506c5402fb058a018a874543cf81a2a0515c3228122a0e7d033e0d3e829f601141e15070a818506857828500854382a0c1404150c0ac102804fa00150ff207f2e07e41be505f280f9077941bcb02f20e3e807943dc81dcbf03720d7282b9405c839ca0ce581390639411ca00e41f6507b2e07641b6505b280d9075941acb02b20cb2831f412c802cbc3cc81cca06650d320532809961c640c65023286190219400cb87e903e940f4a1ba40ba501d2c3b480b4a19a504d200d2f87a903a940d4a1aa40aa50152c3948194a04a50c520452802970f92079281c943648164a03258749034940a4a19240925e01241e250712818906894144b01120e12830940848304b811f02094004a0fc407c50de2c078830fa1dc506e202e2fe19c409c500e287b103b140d8b0d62056280b143988198a04c5c3188118a00c50fa207a281d161b440b4501a2875103517815106514128a0144087d0f22c1c880c8a1a45052201228711706220c228211400883f0a0f8581e106e14170a03841d85f06c202c2866141308030a1e8583a101a14350a0a8402850e42e0c84007d0242862102214010b0f82078281c1436083f7bc1f783a0a05050c820482804161e040e05030286810281701020e02830140f78377a04058201000143ff20ff807f9f86fe02fe407f21df80df905dec0bf033f209f900fc0f7c83be7037c0d7c80ef415f005f21cf9833e013e431f208f81f79e0f7807790dbc82de00de43af306bc02bc865e412f002f3876f036f40b7a19bc1e79073cc0cf034f20a7904de013cf871e031e408f2087800790fdcc1f700f721bb905dc01dc876e706dc02dc866e403783d7a09b9806e07ae41d7206b81ab9e0ab802b90e5c832e012e43173045c005c87ce41e700e7386ce02ce406721d380d39029cc327012720ebd0f1c035eff86af038e40c721a380a39011cc3870187204390c1c041c800e70fec07ec81f6437b017b203d98776037640bb219d809d9e01d81ed9076c86b600b6439b3055e066c8136431b011b200d9c3eb01eb207590dac05ac80d661d580d5902ac865602567c02b03cb202bd072c032c869660a5802590e2c83160116430b38216001643f320f98079905ccc07303b320d9902cc0cccf04cc00cc87a641d300d321a9982a600a6439320c980499c3130397a0899004c0f8c83c6607181b19058c832f00c67e04bc18bd045e802f07cf41e7b048c008c878640e78367a0619c343000321fe907f403f486fa60be803e90ef482cf00cf7867a074f413d201e81ee90774c0dd035d20ae901740e74833a702740c74823a401d03ed20f6981da06da416d20d3c053df01b40c9e824f402783c7a0e3d815a065a412d201681e690734e06680a690134871a031a408d30c340434801a43f501f53c0f5037520ba901d40ed4836a605a819a904d4806a07aa7031e0d1e828f4047835521c3d830f010f4155202a81ca9fc1950307a04a90c540454820f6003c00a90fee83f701f740e5386ca02ca406521d280d290294c3250125201290dee0f14f07140314868a4145004521c29830a010a43052082800290fe4e0fc807c90de4877201724339304e400e487b241d900d93e1ac80ac905ee80b207324199302640c6480f7411903bba0dddc01900e921b4902ee05a480d2619dc1d4906a48152065278252005243c920e48064904eec3490149202490e240624e044818490424801207e241f1303c40dc482e2407103b13f06c402c486624131003121e8983a201a2435120a8802890e44e0c8801dd0244862207b74111300440f8483c240e103613c161006121d09068402848642609080edd00848782038240c13868202824041206dc1c090604c081035ba180904040004f87fc03fc40fe21bf00bf101f8c3be015ba0df102f80cf8827c700f80f7883bc40de035e20af180bc073c419e204f018f1e08f000f10fb883dc01dc436e305b801b8875c40ae032e3825c079c405ba0e7006710d38c14e004e21c7102380438ff00380e6e83ec40f6019ba1bb1813702ec407621db00db102d8e19b001b10f5883ac01ac4356305580158872c419600963c3160116200b10f98079881cc61b300b310198874c063741a63814c064c4126201301e310718c0c6034620a3101180e18f830c010c43062083000310fe8c1fa00fa208dd0de805e880f470ee806e88174433a013a201d187b403b440da21ad00ad1e02d01cd10668803707d7409a30c6807ae81d7411a001a387d403d440ea21b500b510daec1aa00aa2195105ae04a8fc02a03ca20e5103280d288294602501c51062881140614410a3801407e441f2207901b9105c8c07203b220d9102c80cc8f04c800c887a441d200d221a9182a400a4406ba1c900c910248e18901d5d06ae8224002440abb0d88058880c4432b83a23e0d1005110c8882440257402230f08030886844142004221c11c18200822181104080008805761e5c1fe107f081f806f8782f800f843bc20de005e1072ec0cb813c201e10f700770e06e01ae1057080b80738419c30d2e02708297431c011c3f87d803d840ec21b600b6101b0c3ac01ac205610cb004b080587012e0e2e879841cc018ba066186980298404c21c600c61e04601861022e8218061743f4307d003d086e84174007421da1c10b81b4205a10cd0002e8268601a01ea1075081a806a87c154005420ca102500450802861f200f210d9082c800c843a43834801484324209201f9d0090c3c401c4206210d1007cef03ce0dce82e74073814420221870803084084218200821c00403b3a1fc107e003e086f060bc00d9d01e0877003707e05c019c104e08167066743d8304ce076081b043580158202c1c3980198204c10c600460803061f400f4103a086d002d07806700d043a820540194104a0c02803c820e4103200d20e0a4002410e20831001104308300200fc087a740f003703e0b800e9d01c08760036040b030cc004c0806043d001d020681c3500150202810e40024086206088000810f8083c001c0786c002c040d3a1a9c03010e80c1a000a02190104800080e1e000e01030086800280404030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fd3060548ca611ae35289e94c7c0c2b1a0c429a94c20043f123289117885c243e1239c90fe985e2c3c560b6b0f4e8ff243cd6096b0ab5830cc2c66093305758262c3c9622489fe4c200415c61d6305ae8237439861e130b8185e0c2b5616330b258dfc2739308010fc482b8c1116168b062587aac2f56166b15048758c18921ca50e7885b943d0214f90b4987ac439820c250411872d4116a09fd0ac685f542f061f8b0b81830cc2ed61e129ca4c2b8c18e616730f3987f4c2c661d330f55859ac2a5614eb15b848926521214c90e7887a04398238498e5a822d42b1a17d49024c7ce47f1314d904ac4be26100214b1055887a042aaa08a1045a48e2666121d031cc44b6263d021cc1045a496262b1a17f49cc4c2b8c3b6617b3043987f4c2c661d3305b5856ac3ad62f089944c7e2414d20c690a644b22615c60c730f3987f4c3a661eab0b35853ac5e1317831b84c558c3ac60aa31584c324c3c2533098ed98f74410e625710e9982d743ad61d629484c7e2415c60bc90be485b94154a1e130e618b442541308010ed985a2c3b160c4b0b358758c57e216330425854ac3d3a08dd1bf8c72d44fe308b50ac68c6c257e308010fc482b8c2ce61f6b0a64829a43e120bc90a5882ac42dca1e810552822843c2608b50e618555245e308010530825843d0134f1857185f4c146615330fe9858cc3a661eab0b3587dac3a562b718eb187a7446e30b5d0e618b5c62f0635718b818784a4ae30ae30ed985ecc10e61fd30b19874cc3c560b6b0ad5875ac3d3a17830eb185c0c68e31cc30f09491c63f121db30b3585c243ac60a690f61853243d3a167315d8c58cc2a5533b1850e8ea84190639d096d8c7f4c2c661e2b05b5856ac4a4131b1845085f5243630a1d05ee89cc25d63087d0fde820fa4d631fb31d58c24cc3c952ab18f4e87b0c3ac522b1850e85b8c7a621fe50fdc875647662155d1a1887c4c3ffa09f51398c7f7410a53b31850e82a0c2d1a09bd04dc4f4c6143a1d15189882a0c2d1a09bd0f5c4c4c618020a1d0b718557468621f131de88549439aa1d590f2082e8439713431860085a0c2d1a17a10b1a4c0c618061e190fec4ff4610020a330b7989f4674421e809de8c5b8c3f2609f499e8c78ac3d3923d185a6877327ba31e9d16e8c7f4c3c5535d18bc1897465e22096a9ce8c5af411a529d18e84858cc2f6521d18fca87a727da336d10f354bb463fa6166a9b68c30cc2f9526d18b718260c4d412ad185018214a65a317550fea87ad279a316331668c5bcc2cb134d1844d8206c180e0c1c9468c30047ca22781060e85fac3ff60c0705f582e6c3bd6081b0aad8226c125208710f2085d842fa215a105c44f946180232510bb08538453221e409528c296c13913251842489e445682081d05c485fec180e09eb040d8216c11362f9184e487aa42fa1279184248ce445723219104e44ce4610920ba90ad485f4417121f1b1cc8c5fac1735299185f58c6462fd6278090c8c216c7d2309eb0bfd830726d2308490bd487454552315bb060e8286c140d3c918a5a8b2462b5616330b25492462dda1fa89c48c7a743dfa0a429848c796414863f118b798bc462c6615aa9b88c5fec4e23384104e44ec4615da1f129588c74fc2b2208ce9188c5fac7a231ebb0e8a4b4462dfa1d929a88c21242dc60b1b044d827ac1036085b04238301c13921f130f7682072642314b51108c596412961d3304f94d0462f4a1f129208c3004143a0a950f4a87a7c7fc30c1d1dd082bd26fc31deb0ebd49f8613821e409df0c7d4c3e252be191f08212267c317eb040348f862ff60c070503827ac10360a1b042d8226c2b7609c90fe8876a43a2926e198808307275c30a1d048382e1c2aba3ce1847187cf439c534e184f587f6a49c30bd31eb04e38610921f1b052d8838666021fd09fb0c20143c76153b04f585fac3db617db05ac82f627ac30c01050e830742ff61ffb0403827ac3bd617eb0b0387bec170e1ce3047187cf42aba0a9504ca8773268c31f890b72822a41211286184008328411421e049fd0c2f4c18fd2fa185718e9045f820a429dd0ca8843af52ba185b587f4c39e60a589ed0c30cc14160b389ad0c20e42fba0bd89cd0c54ac2c661f6a98d0c545462020bed04238da8613d617fa9350c2e4c2c053aa185768320c2d1932a1857185b8c3c0617030b468784c15da08930f894c28615c617d31d908ef025e430ae306398c70476431fd30abe875f473012321850e85b743bba1ce29a90c2a94167125219d208f08272431e9d0bea8c9041255212184008d0043f112e218f2387c4a6c430959046c8796274430b190b2c4a8863bd61ffa9910c77ac127522218f758790278430ae31410875f46f8236410f094a08615c61f830621855f45f830ad30f094df0615c61d7d14604ef0615c617d30519854cc3fa616330e9987aac3ed61d2b1e604c70615c60c730b39879cc3fa616330e9987aac2a5614eb1e60ce9043c260ad31b208310c51831d030f4e4c30616b208389060c5bb413913f418424859a43cd209c893a0c7e2472820ae295a0c566c173609eb0bf58211c100e25419880820727283081306098532262831f89057182d242e921e129b20c2b4c2dfa0a429d20c734c2e060c429920c30cc3f1522418f38879027883178d060e4b106186609aa9a20c2564167124418f2887a02708309eb042d4a1063d3a1e810e95874cc2a652f818f7e855d26f031efd0fc149e06148e31011ac04ae0618020beb05cd8790417e20b889ac0c201c1839258184f587baa73031eab0fc14a606108a1fbd0f2c48606178a1e850b724ba0618020beb05cd82e242f120bf11140c59c43c813c818edc874e259030ae305dc8dc042b8a1e130b6c855647e030aa50b81822e26e031dfd0fe28776276030a5b04188cc0639a209c89180c27242ea21e409680c2ee42db135018ad687fbc3cfe1d7f1880cc0042dc52101860082fac2c76153b0f20825e42ce20bf89900c20043f12172f05578d0063d0214c90519858cc2ce5300184e98774c3e25) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x30d492bac7e2410920ae3166a82714586a32350a9483124516a22b512da830cc29661ff30be585dac5d6a17110f09827642d260bc50ac98313c299a172f063c856446a6a099f1854830c24b6b0bb30635879ac3a121563057882e8a5d6b0ae30fb985dac3c261fc505e285862456b1f890b818bca42f061f2914e8856aa516b1f890571822c4546a0c330bb58d4d4189e1fc50f098bca43ac21f29172c4d4d610920c790ac8830c41636171b04f5877ac10b6155b1d1ac24a413912a3585258c352646b1f8915ea8f0d6179214c8961ac2b8c18e61e730fe9874cc3d56166b0a7585e0c3ac627d58b8185a4c3c252bd596ea830cc17661d610f844b7563f120ae3053985f2c3f56176b0a6487714104a0c290f09873342e0608230bc1897443ac52cd598aa8d3562dca098b1c6ac58cc2c9630d58eb0822d241ab0c0104248a55413d60b1b0618820c42d221cd10468827246aab1e41052d8e5562fd60bea94aacd454109131558eb0822d42c96094b0b19874cc2b5609f3192ac5e0c44ab15390b2c4f15662021d14962ac252c3a6609f30f2c4e15617461562942ac200451ca0b690bb487da4138e08970ebb87c3c151e1d01044e8bb942ac61d63198a8c254792a17830f5587f4c1816086b059c82a943e4a0ba2914ac55542e693c9585718324c3c260aa5059c8f4541815309585b585dac3fa60c330f5582acc14163d2916724cc563e063c151e8ac7f4c39e60c589a8ac216c2eb609c9148ac5bb439a21fa8908ac264412513e158b32831a465120a73061982acc14161d511e404f0563f121cb304d9831cc181632890eb0897942e123be51e4089f963e521d509df2c729457cb1f2504f84cf9671c217eb0e7d827ec6bcb0b4d0416497966dca1fb29cf2c52cc2ae61ff3051487b643e212ee58ab58db9612661ef3062c4eb963f121ca50632853242f921d929672c7e242e720b390e548754251cb08010fc4881e478ca17e10ff082f1c18ce27a919b2c740c72ca166b0fe98302c2e3217389cb2c2b8c2ac61d630a9e82a8c2e720c0b050587f4c18662d790bb58ac2278cb08010fc482b8c3ffe25c505308ef14517238251178858c43c6209490f4b88e243a061d090b328fc942cd6096b0fe9858cc396615f30605858ac16d616eb0ad58f4a42f061d51045c87ce42a7a09590efe853b42aa61e129f92c7ffc2ac61d630a9e82a8c127a2e250fe9872cc1816154b0a65858ac11721db50e76896243aa12e25857187aac5af23d2906498784c2ed60c3305598282c3aa208b89c12c2b8c2fa60a330fe9858cc2cd62d790fb58dc22778b0ae30f21820dc3ac622f10b3587f4c2fa525c585718ad146d8a28b90f21820dc718a1d629b62c20043f12171d1662858c43d2e3cc591c482c22598b3745051e8558c718b166b0eb587f4c3a660c7304398ed126e8b2c891cc48ed166512170895a2c20043f121e3116428a2e4780a161d1c2287f4c3b661d8b0625859ac2ac61d63051e824f4591208b5194487c24398208cd0aaa4e11615c617d3063982dac2dd63289157c8e6243e1237090fc482b8c3cd6096b0ab5830cc2c66093305c58262c3c962f890a64822a4295216e504c988a163c260aa30aa94b21610020ae30f21824742e3a1e2f0eb1859ac3cd6096b0ab5875ac3fa60c330b19824cc3a6617d3063985e2c171615ab0f25821cc65123d290f848be244e821cf10bea8b622780b1f8905718a2e42c3a297916bc87f4c2fa60c7319448abe42f06398904d5856ac3b561f090619858cc12660b8b0b25825ac2b162f890eb1853242d263af9845485b9255f308010fc4858f4147a15630f35855ac3ad60c330499874cc17161e4b0439822d43e121cc117c488de63d021cf10a644b5e63d56166b0bc1828f42ac5297985718c9e42f060a3d04818558c4cf31e130b358a9e63fa60b6a993cc2b8c3d5615ab0fe9858cc16d6096b0f0982a8c2ac520798fc482b8c2afa1d7d0bbe82e9c3bae1e1d051785e0c3d5609ab0ad587f4c186616330be9831cc18160b8b0bd98592c45e232890b8487c245f1214c904548e2e63e521f38945cc2b8c4f520bc70f4b89da453b21d630b35825ac2ad61d6b0fe9858cc12661d330be9831cc2f160aab05b58262c2b561e4b043988bc4651217090f848c0e46fb21e130441856346c813039840085e0c1886175d13f84df6610021f89057182c0c12a616e505e48532439e21e810e60897a253b3080105718730c16ba08dd0a6e8270c76b222f1172c885643d0208a1045a8312c2c961e4b0fe9858cc12660b6b0ad5855ac72b13b59857185f4c14661fd30b1987aac2cd61f6b1cacc5e0c52b3156305298784a42b3080105008a6625cb30ae317cc87f4c18e60b6b19448784c2e1217b30439858cc3a6615ab0eb585e0c14a6156297ccc2b8c3b661eab0b3585c242f06156319448294c3ce61e130e99853aa53330ae31b0c8ec6469321fd3062587aac2cd61cb5045a85e0c2ac6158d19f44d2663f120c730bc58ca24299208a90b728262c2c66164b1c244ec6615c60a690a5887c243b6617b30fe9858cc16d6098b0ad58784c2dca09530bc14d8663f121d65120c82f243f921f090b6082ecc18661732920cc2b8c75d217830521856344bd21fd30625859ac116a156319f4c294c2faa1e130fc5830cc2ed525e9857185e2c15560883052985f542ac608b51d58855aa75d308010f55826ac2b561fd30619858cc2be61ff3064585ecc2ab20c250f8485d0413b12769840087e2415c61e9d0f15854ac3a561fd30b19874cc3b66168b0ec58312c2f56166b0b39854cc3ac63289117885c243e122f890a64822a439e216e50f4085a4c29f21eb1041149ea6729223891a78896a267531f9511d4c5f5411693da9855285c0c635135a991b882b8a4b530aa711944e6a63d8609c30fd84c6a63e720c0b050587f4c18661eab0b35824ac2f0622a98eb18f2a616ba1e9c9654c5c3415e934a9857182d7439862f290f094c2a616361d7113884fca6132209c89794c2a942e0617830f9c87aac6653) (ReplayFast.packedGroup 6 0x17f30b60893f4112133e38be98868c10653de3843987c225bc70c330fa54d78e2b1a3d291648872d253c71eeb05f5827ac2fd6095b1c70875c42c4a09289571c20042fa61cb3060585e2c10d61e8110b18558c3ac60b5d0a6e8958c62c60b0905d9830cc2e6614b30ff985b043db2089092b1c74e416721f030ea84c58e2c0a0ba290b1c25ac2ad6163304998e2f24cc708010fc48d3c4729233091a9485f843fc216010a80829247b5226a30f848599463521f0314d18d2a43ac6166b0ab587f4c1266178b0f2588ea253470b6b0bb58868e3fa60c33062587e2c475126a39e5187f4c554716b30b358e6a43ac53ca3857185e2c16d634a90f098758c2dfa1e6b04b5855ac18661633049987acc14560aeb0ad58792c7a5233a91c91c7ffc3f621d6d1091c2f143b253e239b118e59463513623857185c0c6f8239a10f094c88e18161e2b1be087ce2584709bf12114d08e3fa637029211c283c4f8538238fe987aaa5047166b0eb587f4c3a660c7304398d60a4f870ae319e18584c40f133c384008fd0c398222830fe985f4c18161e2b0f408df043d3a16991c618dd14770638450eb185e0c119a09ab0aaa830cc171538c38fc482b8c3e8a14c5059c4fd0e3f120ae3162185d143e8a08c50a62859242a921de30ff18e07451ba1fd30e798312c3d56166b1e948558c423a1d030ac189c0c724214b49621c9da43a063d829221c20043f120c810b18878c4169217490eeb820dc79893b838b358960c3fa60c7319444f60e591239891ac1cca243e1125838b35825ac3fa6163306398e1142b562af90bc149a0e11ba175d1541c758c4ba20a429141c762c2cd6155504668758a490708171bbe826fc635930838ab182cf42cd61fd30f954dc0e39e616589381c2004140239fc9581c30044f0217eb05f5879042d220c31058d8226c13d6081b04238301c4dc136038fd9824cc3de61e589501c57ac3bd61e9a9101c30cc15e61e589601c20c418621cd11f944e00e3cb216f304f9858cc3a6615ab04a58a4f24ffb2781061685fac13f533fd8f1c8596247fb08d10f204f7f617d61e4096fec24cc3de6165892fec7f4c39e539fd8f4e878ac12561fd30619876cc3b16166b0635855542ac61d63046682c2469fb16f105d1493f6100209d90f6c85d043aca1f089fbec7f4c3b652f7d84f885c226efb1f89057187ffc168a17450fa282314298a0a270f1387e5c18ae1cf70b7b87dbc11de17ef040f8287c2c3e151f0e8f859242a921de30ff182b3c2ad2269d146e8baf4703a1fd3062587aac5af23d290f4e824ac3a560c330e998282c3f16153311788947411692ebd8b0e8bf743ac230bd155ec59ac12d6156b0fe9858cc1266178b1c5ec56ac3c96293c985ec20043ac614c30f618537413de3fdd0fe985f4c2f161e81109e830cc149609ab149ec22d47a5217d4909ec5ccc29661ff30f6c87e3c11220c790ac885b04186208b1058d85c6c13d61deb0a7d87bec6bc93fdd8e79879625fbb08010500829847dba0c0b0b0587f4c2c660c4b0b3587c2c14d608b50ab18a18417453edd84008e474116a0a4b0f25830cc12661eb30fd9855ac3ac609c30f618d97251bb0801132e823743f2a1cdd062a8758c2cd61e6b0eb587f4c18661d330be98302c3d661d0b043988bc43d020af91b2ec7ec44b39265d84008e0743fa61db30a858762c3d5617ab0b358b5e414861d630f4e874d412561d2b0619874cc1416153318ce87a042aaa08cd12cec2c243a421f210e9c4c67610021cc105608215439f20822934ec2bf445da3ded1c0e87f4c39e60c4b0f55859ac7a521563108e8740c6f8215830495874ac18661d33050587e2c2a6622f10a5a894762faa391d840085c8419421d38908ec200418861d35120e87a746352092b061982acc14161d511a0ec2c841671241d8a9e85962703b1cb30605878ac3d3a37c10f9c82ce42d32153d0ea88558c4ba23d289ef6cc5b43fa617d30605878ac45e2256d0f4e8df04116a0b390f25854f41266156b0ab148bb616ba09fd0fae8758c3f1e1e6b063c8564418660c310e8582c6c2e360af904f5877ac3a5e1edb05ed828946181256d8f4e8df043a7a0b3898b6c200418961eab0b358f4a42ac61d6305ae8eeb4127a1e9d0495874ac18661d330559854cc45e21cb50ac18c6a42e421d509dd6c22d42e6a0a6111788560c10660c3305598282c3aa21f3898d6c20043ffe28550b8a87c54192a169d0a9382c9c2cae09570a7787e7c14be1e5f04af8757c16be09010580854743e3a1ecf0ab48f1347e9a3dcd131682bf44dea2d750571831cc16d632890f0982a9469a9262d9aba87f4c18e63289166a488b6154a17030bc187aac3b561fd30499831cc2b1632890b724bf3615c615f305f987f4c12661eab04758b5c27b9b1f8912a689334586a14c90be28771417920c2904ac8b7542be60c330fe9879ac179617ab0eb187334104524cd8a6c825642ffa15f30fe9852aa7e9b0c690e528d3544a9a234d057e8536475e9234d9b2685c0c2f0638d50ad54953615c616930fe28c5363ac609590b3587f4c2be5364d95c682b8a4c9b0c311d26c24a42e361deb0aad489362d861e129e26c7e2466ea0afd19fa854a418920c690e528d35415c609c504c98f634571b1e1316ba82daa471b09eb058d4f63618a617031d86822c4751a0c330e558f2342ffa099f0ae28e2342e5d3a8d8fc482ecc141638b90e844f2363ffe17cb051585db43999388d842485b8c3ae209c90f2d8a03414360b2317104ec36109216e31a9a8313c2b8a172f1e068272410b61e5b1406827ac143615fb0bfd8791c62021f13059188836135a0c1c9e06c2644125209f50ead8206c16f5280d8b718216c3cb609eb050d8251c3c8e3bf598808214c3e2533f58fc482b8c546a0c330539872ac2ed632890a6489bd43c2617fd0be28d3d24deb1dfd1d7ac313c18f215910618827d459eb37e10b8d4d3d6154a17030b7285a2c2b161fd30499872cc18161dab0f9c8f4a43aa1337592ba8ca2418e62d758fe98d5d61896))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1569063c8289441aa159114aa8a78c7ec209eb0ae082c6c3c8208d10fe84a11e2dca168b0fe9872cc181625629bc3c7e2415c60c6505e4820943e123e070ed94b61e3f1222870eb1859ac3ad61fd30e99831cc181608730a6485c24394a1f290e9c48a1e3f120ae30a618f41c3e121db30bd987f4c2c660c73060582dac131614c90e5282ce44faa16e49e83c2b8c1162217b1fbd8271418ca14f91d038f81e3fa60c0b05b58d5c416713a078fc482b8c3b66088b0f5585c24184a2bfb0f0985dac29d60c330e998282c3ce61d390f948532257f71f89042485b8c18a617030bc182ce415fa0bfd050585fdc1866280d05398fd042992152904e487d9c1322092904ad82d6c13d60a1b042382d1c77e93f7b85718f5ec3c260aa50b8185b94167233290b454f5ee3f120b6b0a7587f4c3a66168b0f398ac6a42f70ae3056185a4c2d86309b0fd84e9ee10021f8905718b22c537608810bf087f84174e0a490f4e88e247b521e2b0a9587c243fa616330b59859ac3ed61d630f0982b0c737716c30fd84a6ee10021f8905718c0ec3e2a23db045a8312c1496164b0f258252c3fa60c330b19824cc3a660c7304358322c3f56098b0ad587ecc2ad609f30b8487c242ac61d63191d85324394a0af10b7282e8c2d2614f90b818309461d61782991dc7e2415c60ab10e5882f24104616e506498c55260770801057187a042fa634f10fe9855f43afa1eab0bc148f6e10021f89057187ffc112a0c9505938255c29de1f9f052f8797c12be0b5f064f8f8ac5b5614c310cd8996c6f161fd305b58784c154a295b0b7282f243b8a17c50f8482ecc3f660c33049987dcc3de6395b8b0c8796252b71e8b04c5830cc2c661fab0bd98ee2a4cb70ae306498209415860a9304cf87cb467361f890458877247916169f0fba87d2c18660af30f45826ac6335339b8f8485ecc3f66163304998262c2b561ef318cdcc9542dc9219b8fc482b8c46360ac30b4985b0c61361fb10f84876cc2f661fd30b19831cc13162b1a984dc7e242d661eb30fe9830cc18e61e8b158dc5324394a16e4918dc7e2415c63a1b0f0982dac29d61fd30e99876cc2cd61e730b848eb2c2ac53a1b8fc487ffc154a17031d7587c243b660bb30bd987ecc3fa60c330b19824cc18e615f306058322c131616cb0ad587bcc299216e50bc18fe243e72095105c68796417fa08f906124ebae41d61fd30e798222c2d161eab0b7285e0c29f20c251875c73643cb120eb8fc4831cc2be60c0b0a64885ac445a1783172c856ac3e5216330f9c85bcc12b21f590f2c485ae3f122c6b0b728262c2c6617b30b7985c243e5236210f9c4b1ae3f121fff0a7c8fe243e721f2904a885c24176617b30619858cc191616cb061282ff417192dab8fc482b8c3ac6166b0f35825ac3ad628230fe9830cc2c661d3304d9831cc2be60c0b05b587acc2f96098b0ad5821cc2e12292b0a64872943e5216e516958784c2e0620490bc14b4ae15c6159305e2853343f61292b8fc483124179232d29f15c2b8c4f961d630b35825ac2ad61fd30b19824cc16d6098b0ad587bcc14860c431d208784c132622550b7249f2e3f120ae30a6188e2c6c9632cb0fe9876cc3d56166b0b848e9042ac61e130a75874cc3ce63acb8a6482bc457a532cb8fc482b8c18e60c0b05b5853243c261ca50b818e904135615ab0ed5830cc2c660933064585ecc2de6158b0b8487c242dca1f290a7c87ce43cb21f5906124d92e3f120ae31bc587f4c16d61e1305528e9042b561dab0b19824cc2f66158b0f8482f242dc9378b8ed985eac77171f090558872c41045238b857182b0c15260c9304cf8290c3e5a09ab0ad5830cc2c661f4b0bd9855d43e12169f04588f22e3aaa2b529645c7ffc3d1a2e0b1b858822c5e160a5e9045c200461421e809785c2134193d370b8571872d454260c4b0b258792c2afa1fd30b19824cc16d615ab0ab58e90456121d629705c7ffc3b4e260b85268231a7417161d0f0e824742a3a1d1d1221826fc661234f10b8487c245f6622f3040087e242a0216f1105982f246de61d630b35879ac12d61fd30619858cc16d60aeb04c58a4226de71cc305ae8b54c445a2bd30ab148bce10021f890f408994c17c217e10ff08204414923da91eb98270c3d8634a90fd882dac3fa616b29eb9c2b8c3ffe1d630b35879ac12d61fd30619858cc3c560b6b0f5987d2c2d9615ab1e108784c2dfa21530bc187c0c171a1f751039c29b42fd21fb097d9c2b8c3ffe08dd0bae89a0c3ac6166b0f35825ac3fa60c330b1982dac3d660a2b05758262c2d9615ab148485e0c3e0617030f098e2cc171a1f951c914e2ce14aa0875109187ec2416708010a80873c45b2537338f7582fac13d617eb0bfd8291c4a813d3384ac8f2025a6708010fc482b8c661217090f84852c429822d930f9482bc448660b5d0b7e8ce4c78671d631ed4899e268672a790f09490ce7da61cc316a98558c57a617030bc18df4e2b5627d38b198ef4e2de61e5895e9c2b8c3c260ba30bb58b74e18660c6a9ae9c216c14b609eb0bf585bec39f623d09f69c20043ac621530eb5853043a663de29969caf942dc922d394698fd044f0217eb0e7d827ec4ea528d3842d8296c13d617eb0b7d873ec4ea70b4d05e64ed4e29862b53861689ff42df638411fa04b54e2cd6096b0fe9858cc16d615ab1ad44854e3ac60add0f35830cc2e5526538fc48d78c4b262c530fa4823244cc52c5394c98a14c100233e30f404a14e100214c11ec985e2c70052f9384248296c11f609c90e688323267270b5d04fe8c5327b271fd31fee4b64e3f1239490a644964e3b1a1efd15094a64e10021f8919f187a04652615490ea4831a466121f089949caaf415c61d630e6182d7429ba2a130ec68844c3b6617b30fe9858cc16d615ab0bc185c0c5a2609bf0f094b44e3f120ae30ba287d14298a164915714844e3e120b090b328759414d209bf11094a84e396a321396488290a44271f8905718e04c298a39491a944e04e15c62fe30fe98d2643fc62ae297f1c2ccc1166) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x155b0603879046202223f04e4856943be22914911fc21c4687d3c3f8e8a876943e25343f8b71824a43fda1d251d884c0fe3be209c8901fc2b443d9d3fdf842485b8c10da0c5f0f3785abc17da164519f08ba025bbf0aad0a5682b7a4bbf0c0104248211c148e1e4704f585fac1436159b05f58796c3c8209c90b38877c43b1134df84248ba042fd60a5b04038291c139231010b76820724ebf1caf051f8589418e23c0c91afc21243dd60beb04f585fac16363b0094afcad041711315f992f8200242bf080105718302c3c561e9d1be085df464bf341d0f9c4897e15c6157d0ebe85e0a68bf160d04c6876d270bf1ec30b664a17e3fd21e58982fc58cc2de5205f84df8dc7a7f3f3c9105214be7e3b661f089bcfc7a7468461e2a9dcfc2e342c6616ca99cfc30043b823d9f8f2087bac13d61e1b04f04e67e10360c0694cfc7ffc2b560bab0b19874cc2c961ecb154f4ea7e3a7a2ce4954fc22d41719329f86008211c148e09eb0bf582c6c17d60c31184fc5a443c81209f840087c843a423c809b8fc20043f120ae31bc7821a42cca1d650534831a4589e206f044082f842fc21fe1040882e9c2c02150111c48bfbc483e161d05ae85bf47865241f85718c88c3fa6166b0eb18324c7c452fef9794887bc64461fd30bb9873cc2fe61eab0b35857642f061d631b1185b0c72b521ef85718587463521f03173787f4c13660c0b05b5874e43c2634a90eb18be9c3cd6096b0619858cc3d660a2b057585b2c2b560a4316b78746413e12d6f85848a5bc10ea1f4d1c914a5be3ffe21531329881cc17192e6f8fff85d2c15960c2b0f55859ac14861d630e6187b0c11ba0b6d0fba8994c1719206f9944831cc14e616730f3987f4c186616330e99822cc2d661db30e7985fcc1896174b056587aac2cd60ab30505854ac29d615630eb18328c298638af0f0e8d6a2715f0ae31397855f419261e1305518767c3d39272f840082b8c3ffe222d0bc18290c3afa1e030f818df043d1a1e13058a85c543e2a089505938255c2bee14ef0fcf8297c12be0b5f048082c042bce0893056182a4c2d8608b50ea88267c3f62320105c68327c3e5a0b090fda87dd429e20b1119fe8bb3a7d9f0aed040e4bb3e18021d390f6c854642c0a1ee90fd782914429e0b710eb888d3c150a0b3b0b9d877ac2fd615eb0f3d879042f6a083517c948d3e109216e30ad28769413921f130f2d8286c3c8d214f8b718f13c150a1ee50ed2820143e261e3b1127c27ac108d3c4f98c885cea589f08010bb487da4138e1d011f0a8ca243e063da105394de3e10023d8f0f00874043a3a089d184b4f63e15c62e0f19878923c441e1d7d0bbe87874163a1783101b87aac2b561fd30b1985ecc2e121f090a588955a491f08010fc485f843fc20ba70b0085404741630970e818d74472c9330f840087e2415c6157d110785f843fc216010a808e82c66ca30969707c20042e2a09010580854743e3a3a7a9107c2004471217090f848f3dc29623a0b101b8740c704a1e810f90822843a42308305518abdc73ee1fd306058fbdc2e7139f78571859ac3ac60c931bc54fbde15c615f305b58256475ef1dfd0f094abde2f0615ab0b198ff4279ef080105718bcdc7f6e29771ebd888b43c2636570e61885ec2e8214c119ab857cc3c5609591be08d5de3bb217831cbbcb1043fe52977840087e244a9a2c3514bc8ed645f9a14c910598256415e21e810fac87304486638779b1187a742f0638230f154fede15c633931cdb8264c29b23f890af987f4c1116166b0612853e43ac539b78fc482b8c7af63d370fe9831cc2be60c0b0f1585bac299209590f4e8df04394a1f290a54877f411721e130a9e8554a5e6f2dd7189b8f5ec7a6e1fd312ab85bf47fad3d37857185a2c2cd616e50eb182a9456113137840082b8c13263fd70fe985eac2cd61d630a7c82d74104636230f58880dc704a39650e9087a02406f2857181d4ff5e3f120ae3063982dac4aae14c90f09858743e523da896ebc20043f1220d7161a8532439e21f2905788bca459ae1fd30be98955c3d02161d0e608b4ca59af0ae30b358b5e42ac61d630b498af4a41af0ae31ebd888b43c2636570e618955c66af1fd30b458b5e42dca1ca516c94955e3f120c730605878ac299237c10e528e2e26caf1d630b35879ac12d61fd30619858cc18e60aeb04c58eb942dc92857840082b8c3a020b0110cb855f43afa0be30bc187aac2b561fd30b19821ac2f66096b0b848d3f42ac52197840087a7447121e2b049585c243fa60c330f9085bc43a42166b0505831ac7e023854984bc20043ffe26a70b8a856545c2e303b0bb487da42b8e0a97057b8243c161e1f0f044785a3c5b0e378711f34b85e10021f89057187c042fc21fe105d3829243d3a23891ed4878ac2a561f090fe9858cc2d66166b0fb58758c3c2608cd1cdd48f9e10021f89057187ffc60760b690bb487da4152e090f058787c3c2d1e2d8706248a11c154a2d6718738758c19261e13153c8de2a61cf0ae30b35879ac50461fd3061982ac416d60b8b11b3c784c2bfa155496b3cc24415c61e8d1a338a08c3e121d630ed982ecc3fa60c3305b582e2c3c260ac3054988f1c12a934678fc4822c4156217c904078be9c298635a697d3c2b8c3ac6166b0f3587f4c18660b6b05758764c3c2535a790d385fdc3b1a0955110182e2a434f1fb515a987cb458461df69353c20043f121fff1d3d85a043ad20b690bb487da4138e15c7054b82bdc13ee090f058787c3c111e168f16c3831242b923787142385c94154a1f25047b8f64c15c609b30aa582dac3c2638270eb1875ac3a66087317be4d09e3e5a1d5511694e09e15c614c3064982b0c152616c3040785ddc148a3dc719e3cd80c3e1123c78ec68e7927b8f1f890458877246fa6178310e38d80c2e1121c78a788f31a7d8f1e3b049d827ac3bd6085b042385aec7e823c549e63c7c0c176a2b471b858290c3bee09ab0f968213418663c8b0fa587dd42fed2b47860087a3477a6163304058232c3db21f750fb3825dc2fee) (ReplayFast.packedGroup 6 0x5c119a3887a72d8231d630ab18270c15461e9cb208c7f4c186657e10e858771439621cf8b808c2b8c3d56166b0eb18558c29860a53042982bf42f0557e18fc4831cc161660210a6456f862dc61ebb05239b5843a2953e18b1d85cec3cf20884bef0c7c4c3f4a1d14b6f0c9c4415754de18571831cc3ce61fd30e9987aac2cd614eb14ac8310ae3c34d6105715478615c609930b498aa0afdc3156312e88310addc320c1040e53b861092219104e482e946d2248a0bd70d4b8418015ae185298310ad5c30ae3060582dacab4152e18418830c43ea2309ebe70c2dacb9c3382306215b386eb420b6aa670c290c72ee1ed8aa70c7e242cd628230fe9872c4828168e1855e87a0a91c308d1184f5c386180208313e9087d443c817f6185d2853443a2a40a104185dd8611a61f12abb0c2b8cd4420c590e7982bcc3fa60c33060582dac3fe665a10f0987f14f7816d618a9287c4a9ac31eab0b358290c19261d62a2b0c7aac148579618571873cc2de61ef30fe9858cc12660b6b0ad5855ac18864e6185218758c2ac60a531584519862d461e12bd30c21c41252091105c8876442fee09770ae28b40417fa1ff316208290ae8c317eb052d5518611620c710bbb85e14ef415861851a856642da21fa0b830c21243e360a5b107f50186144a1d14bfd0c742c18660af3062c53e8618660af2bbd0c570c3ac61ef90f35830cc3a155ba186008212410620c310fa885344797d43a18600820c4186215a105e087902eb431fd30a85556863c2665a18b818d4828b430c010526820c4186208d1064887902a3430c0105c485e242be22280af50c212413520b893b50c2e6c2fd666a1840385fb28d430a3d0f4e5ea863c2639a10f4e5aa862cd62db104b55ca86106216b91a7082c6a854316910f7a8b3d418616ca191909328611463ae0ba50c21244f0217eb05cd82e242b5209a92450c20743a2a0a07050d856ea814309bb040d8226abe43084505c285eba9e430a1d0ada9ec842dba155ca390c56a410397b21850e87ad4117a15b4a590c55ac3ac573219c128d3c2a6431e130b8187ce286433e910f755f48615220c30ae90c212410b63abf04e4830c410e23a4ca290c21243dd60beb04f585fac16360a5b061887a4413917e2196bf82002bc431f890e9c85b94413e16511e1a824228c4337c10bc15e8861002156136a05a8863ece0c7904bb5c886129e0c79040b588862ac6166b0fe98782c16160a7904825d0862be60c0b1e9959086166e0c790bb35e086e0420b9aac10c2ff42bb168218f1e87a7290430c7b3810c5fac100e6e80b010c2bc4114a1e04bfe0c21f43e695fc18639859cc3fa616330e79854ac9e021e58bde0c77f43db15bc18a8187a72d7836c4122e087f4c39e616590ec193c041256152b0619858cc14161df31a20517062be60c0b0f05821ac12b20a79059c824143a0617030ad157b063ed621feb760c78f418854ec18be9828cc2a661fd30b19874cc39e61eab0fb5874ac3cb221ff2160c7a743eba0a42ae60c5f4c146615330fe9858cc3a661eab0fb5874ac43fe3890a460c56ec14360a073740583063f12165933c0873cc15e21fd320a05dd063f120ae30fff8784c29921dfd0f6c8290c2f0615d90ef4874443d3a150305c65b5062cc21e80a6a0c21243a6e16ad30008272410b60c5b04f5877ac2b361e9b040482e2282830c730a645f90610021f19044c87a042fa615330fe9874cc39e61d2b278096602948362410a7387ee439cd6241843c831e4171d7c418bb3821e42e6d6c41858585c2c3fa60c330e79824ac9e021658ac20c20042de20af10f40884842fa60a6930c05fe062fa60a330fe9858cc3b6616731da259e062cb225fd0f0582c2c14f21e04a5c0c2b8c2fa60a330fe9858cc2d161eab0b3987dac651221ff3340596063c2e087905175e606d5020800acc0d6a043cb169818f8c8596293031db316e89b202a3030879040b586063fa60ab117cf5fa0619421e80af40c78b4167d6e818e56830729d030c7d053e85572ad0309230aae59a062dca17830fe28d5c2b5031de90f4e5aa062fa6215f0f405ca0618e616730fe9858cc39e60a333c405b2063b661fb30fe9824cc2fa644818f799e2062cb25881840085c6474421e9d142f87a02c10308630aae50206399a16cd054985db2de0309fd0f4e53c063b7a4800bb80c200418c21e610f408822c2a666b018ede82ef4e6031d332980c74ac3d3963018571878ac2a561fd30b1987aac3ed63a411d7b8be828a033a210f2c964062bd21e80b480c21e42f9d49018f588215471fd51018e8a82aec137609eb040d8eafc11360c30bb00c5db43d9956018e5a852d418867a018bae858f43d396a01842a87a0294032a7906255c8063fa60c72a900c59643c262a790e795f00670460c72ae00c28742dc61fa3043187c4c2aba0a470bf58241ab0033d7f13c05a006449e087aa400c2ef43d3970018e7885c22a00317eb0523580063a6e0c710bc4897fc64421d9a93ffc5ab4395a1eb695ffc291c3e2608071f674f7fe18160b6b1f808784a4bff0c01050e853a42dd20bf890ffc2b8c39a62fc0977fc2dac3ed61fd30b19873cc7fa215e90f2c4f3fe3fa616ea967fc73c43d0134ff847182c142ff138ff8e5a89ac43e1130ff8aea87a0241ff09c90a68820c25eff399f044d4ddfe13061d7b0f838dafa56ff0991057a4cdfe4f021eb51ebfc5fac18f52d7f8f3083184607638250f404a5fe6e3e09ce98bfca08c16121d630ed98cc243fa629d919e84a9fe109216ad10c88bafc2f120b8906388c0fa70ff0bfd0ad58290a60ff27bf0e8a88d3c2e0a1623047149efe2dc61e250efc87c4c3f4608e29edfc2d4c3e252dbf8514853226b7f1fd30b1982dac2b561e130efe8290a7d7f1789175fce6444f0136bf8b01873d24d7f235f0f204eafe180208490f758216c797f1e41064882722697f1d99051a87e82717f1d230ffe8214a617f0849052d8236c5e7f249104e44dcfe18020849061882c6c2e36089b04f5877ac10361eeb042d85d6c108e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5829a0b88784ad05308490b1485e24183a33e105cd500a69992161504f285f94e5921d8f0f3b8233c29be09452364957243d220c310b8d8226c3bd6081b0aad8301c183a0989049455726d392168911af97dc4471a2954b4e4c21246b0217eb05f582a6c173652c90600820c4fa421e410478856842b1146c98a568d6042fd60beb1a6897dc2e5931d450edb54b261636089b04f58206c10b60c07377053326143a16e33fa491524168617430b3b85ffc17a616ad1ac08238c2fd60b86bfa4c2124143a165d0f2e877fc18ee0bd30b568d6042fd60beb05cd82e242f1243a12f0482c6c113609eb040d8216c180e472104e45152610927f093e449f9242d6e14df0acf82f4ced126488bf24d092417a631010f3b87afc108e0a470a56827ac2fd63ebf058d8566c17d66249a1d082e2284934c490f3b87afc295a4608a624dda244f0217eb05f582e6c2c76173b38249f9c4166d7049860097a243dca152504928289469a27e71043e981c43cf2553104189f4842a6e14b7043b85c5c2d8e0bb7055b829dc2e6e0a510f20876e4614215a10ed087c14116e1f2504c287464f442165912fe9d082bd1366890f48978244c997689845685ab42b6d6689842490a242b6e08ad1a688aa4410621d150ed48ae42851316ad2bb85f22610921d8f0607874dc17a614ad3244c9e047d7e17eb053882e6c69a2219105c4820c481131ea904e45fc261802174d34b89b4242b0217810ec7874dc17a616ad13c08fafc2fd65e09054d823c4e9422a7f26a05b4263b6e084927048537c17a616ad13c08aa447d7e17eb0e8a82e6c171209a915c897826109216293b2853826e41208cf05e985ab48c1327813d04cfafc2fd60beb05cd979c2e4130c010424940246202084705238791c13d617eb050d82c6c17d61e5b0418830c4fa421e91118054026afe21e9106188226c10360c07060e9dfc62d5a0c7eabf8c3004109216e32bb885ab4e5e26ef104189f484b3e21f1326f887454b9620abaa6f8c21242dc61da90fa982724a4a2085aacf8c2124108e1e4704f58286c15761e5b0e8a876a413916ef1842485b8c1636089b04f58206c10b6084704dd9f784139172f18424828742dc6098304899ddc446be5f71058d827ac10b6167b0bbd8221c139217b53fb085bb439a20a8d347082232bee30c0104189f48447f977718fda975c2aee3084913c08fafce94217eb04e4914841736085b05c490dc613d60b1b21d0575c610922b1106188af84163609eb042d9e5c6139216ed0ff65a5c6102a4e710ec78233c29be5070a0b8c57f414857e719f5f979c6171234d121d0539c618020849343885ab44f022a913d988fafc2fd61e29054d8266c17360b8705c48d34410620c310f548568417820809183f823c2d0e30b370b5b874dca0e315253158581c618020849050e85b8c3b1a09b70ac89d64446be20d51c70830c43e2617eb058d85c6c11360aed0fdd8241c170e09eb0ef58206c10b61edb0fed85dec2e8e0bdb0ebd8551c137609c90e688cec44562155d05ac8c0c418061e410fec85e842bba083d0b468754c3ec562b18b719d6448aa243d0ae58c27acd9631eeb042d88c02e963152d0edb552c612e214ad1f5f512c62e2a1f150b9a562c699a20c42b458c20043f121dd90f6c82f842ab140b1bfb087454a20209bb0fa88206c92a15731850e852f42f3147318ef5857aaf6633e91042356cc63fa616330f15856ac14860c430f7e96f02fa631f2d0e5687afada631eb70f96856daea6369310b6f554c64f0217eb05f593f4418395931ac4885c5ad2631f2d059f524c6108e0a470f23827ac2fd60a1b058d82fac3cb65ba0bb18c2b4410620b1b044d827ac1036084706038c404c7a152318fc487ffc2b8a16e50a529af442d4a16790ae1853242ada1cb1051482b6439f1483184f485ff2e06316330b398ca22c0630801141185c24a9c216b1167f53f462ff60c0704f58206c10b6089b2dd056f463aaa1cf4b5e8c7e2418ca14a50b5294d42c7a316e321e8c7c4c15da1fecaee8c5a8c14dd6dd1a668987443fa61eab0b3585e0c3ac60afd0a619474293a30aed0b4182a32a3a31d250429587463f120ae30639878ac16d616eb0a6487a743c2616a505518554c3eda1feca568c7c6ce0c252d184c8830c2c5a31f890b6c827e42b621dc90b885334615c650d10f0982dac3ed61fd30b19859ac2a5646a10ab15434615c60903052987a74e8a21562b7a8de8842fd21e58bba8c2fa43d01575184ac9ab82cea30a6d0ec951d4615c60c0b05b58784c2e060aa50f9c54d462cf214c90e5885be2faa30ae30f1582dacf2214d51840087e242c6209310b7c51546180e7151040d8234492a3089b04185c5462ff60c0704f58206c11360831061887344757d76519a68830c2aca30aa30f09599461862373f058d82fc411a209eb0b0d8d2faa4a309eb0bfd87fb284a30c010b48826444d7d6c518bc28558a98a33dff05715d1465da21e2aaa28c20042fa615f30605878ac3d3a0a19060c87a0412b2315ea028c21242dc61f130ed282bb411a66a110fa3827ac3bd60b1b0af58316c8b4209c8a9c8c30047d7e27810bf58ae0413020bc11b9f5d6461092084705238791c13d617eb050d82c6c17d61e5b30c8c20c48b423300bf48c7e2415c608c50b3c53a462d8609f8bb48c7e243a523af8b348c21cc73121d33051e875ac2ac54a918fff859d42ed952918571876cc2f6608730fe9858cc3a661e2b0ad5875ac9c221562bc48cd344f5c15891840087e242c621e310e845424613fa09d8b048c20042cd6156b0fe9824cc2fa61ef33d8855c4615c61e2b05b597042f6231e810f308a602d62308010fc4858c412621cf8b188c2b8c39e61ef30fe9824cc3c560b6b0ab59e442ca231ff504415144612aa1d74bc88db0443c2559118571873cc3de61fd3049982dac2ad61d6329088558adc2317b9062c5384614a60aa31e5485e0acc230ae306498730c8d421782b508c5b8c108e17473bb0548462d864660b108cd60472aa70e0be08c73043e11) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4c0585b587dac3fa616330f55854ac8d420c42b402c28743dd60c1b04f58286c2b0e150727408538adff309a32dfc53fe62a9a2780bbfcc2e1c9cf20c7d0a7151fe63e4a08b8bdfcc21c413915bf9857187a74c7f21e2b052997382c7f31e9d0ad18b74c12555df98f51826fcbcf14df9840087e2415c616850ea285914128a6d790f4e878ac12561d2b0fe9830cc3a6608b30e798762c2e9614ab0f55859ac15661f8b0e6585aac18d6153305218310c14a615a32f3c8758ce3c21dad05d687eb43d4e1e490ea482abc2cde15c32dbc8280417d20c5914c087464f4421551044182f543fe95b79840087a043e320c590b2c827a4f44217fd058891442daf30a3d062187aac2b561fd30b1982dac12d60c7f057187a8c15461d630b37889342a5d5e79a13c82b8adcf317eb1ac0539e6143a090705c3999e62aba14e30f6e8238ab4f3155d04f58581a94f317a10f205c9e6160669d8a93cc27ac2b3562798ac28781284f349d90f719aba2b8f308490b719c6e4398a0ac50f628589c3c3e089f0e8a85b4c2d761deb05ed82114df72161d25dc5bee615c649d90f719aba4f7725ee926ec5eee615fa1efd04fe976e2977308453b74956e415fa15fd0efe976e63dde084f041c8564413cd55b98521856ac2c66096b0ab1824f4bdd23f9eb8dcc20043f1251d905f085f8410221d2705d385e9c14ce16010a808259c2da64d390b0e902e4148609ab0ad5830cc2c660b8b0fa58592c12d6084505719dba42ac61d630549824f415861775114a502e615c608c704229dba43dc608930afe8324ce3c208a70eb187f4c129a096b0f1582dac2c6615ab1e109d8c4178d4d39bd1c8290c3d5615ab0fe9858cc2f1614cb0f158592c12d61e9d042282b8c4d0649d90ab185cd414a61653060685f52f4730afd0463950e43dfa09fd04538771c129a1591061882c6c13d60847241c550e63d3a1e2b0fe987aac1886084536ec520e6180216e30eae87bf413fa08a70ee3856441862171b0ef582f6c17761d7b04229276418a61f130a9294fa413ea0c39051085b52dbb371e126685376614862a130f5587f4c3c561e9d0fca95a62d3b315fd0f0952766aed270e8b8ecc7dac3c2551d985df90762c3b30b750a9f5076618fe16d33bcc93d648db276d98fb5858cc14667a20a36cd6b6485b17ad98bc297ba2b5b30ae33e6c828f412061e1306499036285b35cd93e6cd8664f4415cd9857192364e9b14cd9a2a883072e9b31e9d0f1587f4c2cd65f98bc6cc2b8c19261e930f66523662dfa0b5d0f098294c81b31e630b3587f4c2fa67a20a7acdc864dcb25a593eac87a743c561fd30f5585eac2cd60c433a0c82114e3c17d5985719e564efd20c430a5a826ac2b56093d300c5e56615c6163d051e8240c296a1e130f258324c1266156b0f315b96616d61f6b0fe9858cc18961eab0a9595802b4b30ae33a2c852d418961e4b3bf487f4c12661e2b0ab59f6643d3974598400921643baa163d3bf498664d4021cb4a42cc7a743c561fd30f55859ac18865f99a7cc9706415c54f99842293342ef337599052187aac2b561fd30b19878ac2c967a210e5a95a64bd3221d0beccc240c147a1e1305618798aeb3317d3051987f4c2c661eab2f608290ad3331f130f918ab42e3330a4d22a882072c33317d3340c828cafd337a210a5a57a6610023f9f150987754d4015699840087e2415c61fff0b698290c7f3e2a130f55826ac2b561fd30619858cc2fa61cb304d9831cc3ae615f30605858ac3c56086b0f59855cc3fe60a2b0fd5825ace2321e9d0e6e82374172a0c5513418798c3d021f65053282594188a17850ec282284194217210bd89fea41746156d26288594c2ab26068b88cc20043baa093d0f408558cd8a208c10e6082b043eca0a6504b2831143b0a1dd904ac90da2e43316fd0bae82d74396a4a693bf4570663dc671e10ec2985a2e8330ae30f099334414a6178504118798ad0331fd30b1987aac3ed66be8b00cc30cc2c661fab04b58798cd8a26868bbf4c312c2c961fd30b1982dac2b566be990ff8310a97d31e210f405cfa62a821e80a9f4c212418620b1b0b8d8226c13d61deb040d8216c108e155b0ebd8301c13ea1fed060e85bb4139a41e99a1f82722fdd30a4d230457ba62da656e91c129e882edd332792c5855ba615c65769387487b8ca5d26ae98f4e93344b9c21e2aa974c20044d0648e905ae8758c2cd6156b2dd487f4c1266178b0f2585cd42a4217d4a474ced64f44170e985718784ce3c21fd30f1595c443d3a1d6312e88d902aed30b6b0fb587f4c2c661eab0b35854ac45520a42a9b4cd60473220b88a1b4c7e2415c61fff0b0e82754127a256d0f788798c16a20823054987b8c145208ed2034585a615c67a690f4e824ac2a560c330b19831ac3ed60ba33a345e9a62dfa0b5d15e98798a94d30ae306258792c3fa6093305b5855ac3c260a530f315d1a656121e62aa34c2b8c2ab208830b6c87b8c2ff9686986498208a90d32f7f04185c1a62a060b0337d4581a673ca40698b5485322ff530ae30f7182e8adf535da90f0953ea63f0a08450f3b55ea6396a7a010a5a51ea63d3a09030f0956ea62cd6096b0fe9858cc3c560b6b0ad592aa418855da985b587dac3fa616330f55854ac712145a98b7685fb2f3530a1d0b7182d0c3e8617ccb8d4c2d3418020a1d0be682f343fba66a9049487f0429ea0ad4b354c5b8c2f2616250b9156aa63d3a0903062152aa615c60b030a818784c6c821e9cbe54c22643d395ca984249fca457214ca98a6a82f32e9530a1d339485b8ac95308490ac39eca44e2158a9850e85b8c39c608e30f9e85d0c16a60a62bf94c300417d60b9b05c485e242be22240b394c2d0c2e8608e2bd94c2124170e1f870bf58286c100e1f9b040e856a417115d29860082124143a16e313c085fac15360b9b0b6d82a1c170e6ca105c485e242be215a90ef887aa411e2081d041085fec3ff609eb0ef587b6c3fb6084705ed87c4c3fb20b592a148238c29c61edd0451550a62dc617a30ea985e643d71) (ReplayFast.packedGroup 6 0x1efd05219b8d41356081105da830ccb7521f4b05158758c11ea1ec305b6554d63ffe1e370f8f82ffc3dfe08df175f87a34826a084d2fc2504d6177208cf2a1a82c5adc6b0a4305ba9d8d65bc609aaab1ac2b8c3c560b6b0b7588a143d396a358fff853fc15fe09d7040f8297c14fe643505dc82d3c2c2e54358f48824a2c86b1fff29ea859ac12d61fd30b19878ac2b560a43062195f543dfa09fd049f91754169d57d58b7187ffc82ca37c104498d044185d4bd58b618270c82c953d58eb18558c13865ac4beeac7a345d7e5444b6eac7ffc2c2e0c31041882344757d45d58bc8824a2f3ab1fff0ec6824fca5a21616b8eac7e2410921fff0458821c418e20a710b149b85429fe0aff0ed38275c161e081f052f829fc3dfe1eaf045f85e142b861d630b35879ac12d61fd30619858cc2fa60c730af98782c1616154b0a658272c3c560b6b0b75852cc3fe61d0b05c585f2c14561cab04c585b2c2b5614c92d8a87a34a32a1e9d061e85ee484aa515505e28571452f24a910bfe831d43d9951558fc482b8c3ffe16f93b48859e4114a1ea30b7287414165217290e9e878f468be17830aa99a76417194255840083004143a1fff0ec68585c18620b1b0b8d87c6c113609eb0ef585fac10361eeb0f6d859ec2ef61607042382f6c3af6154705cd8ae0413761e410aae82e2412de1d150b108234429e217a1045287a8c3d021d052a7282a64169e15590ae282064c5a151958eae8287415c616e30fff9ec542bbe509505e2857143c260b4f06298585c18620b1b0b8d87c6c13d61deb0bf58581c108e0bbb06438551c18f6155d0f8987c8cf6422ad10f6a5425610020c010fff827e414320c190f4082d3c2c421e4122908585af62b1f952d7256c563ffe7d150bdc8290c4d0636410f7e9d802fa2b1fff0f4e9e4542bbe17b905218310cf5b27958bc8ac20043c6a17b920b28290ca3c24e910afe9e36415821e54b70ac200496ca5be523f285e14d5ca7c1529f285c54192a099f0ae18758c7da216ccbe0ac2b8c3ffe1e430aa18750c13c60abf0eb1879ac12d60c330b198742c2f960a2b0ad585be42d9a0acd0ab285db410ea1e75052151f963b5e172f29f256f9610020b69047495184101d53e5a6729cd94baca178d04269a7942eca17850e978565c155e1f2f0fe394762d3cb6ae5057387f9c3ace0be70bf38570c3b2a1d630b35879ac3fa60c3304e585f2cb5cb1d4d0b665ab963f120ae30ed685eb42e7e0aaf0ae18758c7da20acca672c7a34bc120816aa72c28746b4216e305ac852e42f4a0c8d0f8985ed44362080304fa5fd96143a16e30f5a826d48aca09dd0f6a87564d6ca0b58adb2d7824162d6b658bd29a66296cb0b1739b2c2934bc11536586219471468661eaabeb2dc1a415c55d6593c085fac17d60b9b0b079f9c4102d4565850e87ad4136a09dd0aae8ea842e7a6724b0b2c2934102d4165bb74979e2fccb17fb0bf65799610921cc933328293411cd56658f3e8538acccb0a1d3fd28566c3f36530504f58286c187a1fdb042387e1c3d3a14e30f15852f42e7a1fd30f558310ced4216e30576824343e260ab9044995c92ff4b08490bc482e2410e216290f14831c414e20c01050e85b8c2f1a0a4d395285fac17d60a8705c3939e43c8208e321e28538c187a14bd0b9e85684172608930f4e878ac3fa61eab05218310c6c4617cf055c87f6c13d61ddb041c8539c17fa17e6b952c30042dc60a5b061d872ec3d7608073442874542fda09130449824343c1a67250f2099c14ea0a09a5061e87a743c561fd30f558310cae4b36230be759c9618020bf105d082ae410c96b25860087bac2d361e4105f89571410c97d258600828742dc6178905c4821c418e20a710f20830744f020bf10bfd85fac13d6099b054382e1c9cf2085b0fed822ec29c643c50b9e9571412260864a512c3004c84a27810bf582a6c173660250bc49fb1413025ca904785909610921e291f5f5e09657220848ac12c2e6c150e0b870bc494b1411c560258600828742dc60beb05cd82a1c170e4e790f2085e2411c6099d0bc99dc12978b1d150add8286c140e17eca1e2c28749b8a08e304ce8228a9b8b4e790bf59a212ab8b0c010bc482e24ce0a49c50ad082ae2938b0c0105d082022a38b0c430aa98f3fc3d557ec5842485e243bf208e30ac3827accd8b1eeb042d9468413915ac58651937e4980a17bf316254b1614e208a2b162d591417ca087f04df9d312d98b17893ca282e22e98b49050adf83004143a1fff2ba2873a42dd2170f05e98c4043b1e0c4733c2877ac29ee0b3b044255d16d28a544505e98c404108e0a470f23827ac2fd60a1b0acd8796c2f120b893ca29151418fd5545a8d0831c413914545b3c2829baf28b084927028ae02d28b1fff28a28fe843b7d5145aa1c828f4127a77e92a2282ab42dbe0aa73f4c5591610fe62450adf826fc3ffe1dbf055685ab4950a16deb122c56fc2c1e6c44be22c5324114a2180b622c7ffce50a64450edf551163ffe1dbeb222c2b8c8f0a1e9d0f15824ac3fa60c330f55831ac18860a5327c257e163efe4a85041f53e16174667852dfc55e165d025f20b3c2c7614bbf14785adc287a8c18fd5b8584df92a1418fe0ae305518784c112616df234299614102e4ff90aa69b212cb0b16e305c48566c173609eb0bf5828ec3a7608470f5d93fe43e2616e70ed2832143a2a15f90f3c51a162f120b9b0bf593fe4102d4a858f1a971e2e50b16632082826fc920a0aa7324285b7ad90b5e091a8885fac17d643a0b242d6fe4147a093d3bf49fa62d10b16e30f5d8201c148e1d151df085fb2fe0b08010ab0872d415821e58bb82c79c42ce208a2b382c3004109209c90404821c43d3647310f2054c16143a159b0fcd827ac143616070fc3999e2ea0b0a1d0f758306c13d60a1b0ac38541cccf149058a99986643a660a3d2980504163ffe77f90bf59d8143b7d4e058ef89efe2ec0b084d13c0558163f366a05050d831f43f0e14e2b502c28742b361f9b04f58286c2c0e1f870aae829f429c5))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xae305b4823a439ee1777200e82be2fb3b16e30b128588c829a1f12bacec28742dc64e4d047185574efda23212696947443e25519d842482874116208710638878a4fb1a155d061e826fc3bde0c01057185b8c3f7e1e1305b585dac3ed61fd30619858cc39e6150b0f5585aac1466152b0e579747429863ae1272685fac2b0e1cbb0f5d8751cd10a09eb0e8a8244c10a61eeb3f1682bf43c8215f50fc182fc411060a39043257476100209f905b49d4763b3e7becaa8ec3004109216e30b038781c120e150704f5877ac2fd60a1b0acd8536c3bb60abb0bfd8561c107614bb0f438276c1836178905c4821c418e21e290b1487904fb1a17ed34428745417e215a10fa9962a417261e0d33928756412320c38a00edb3843c257fed8eeb8565c9aa26ce118a05dfb62dc61d251edf85fb28fdb64253e165efb610026f513d1087a742cb21e59064c9dd4287db16e30fff87a34fada1eff3fb68577ce5da0c710b1285e242b361d9b05cd87e6cac0a09eb0ef585fac14360a3b0423824ec3d761f870e8a85d4ccf6a16230f895cbb699da17890acd82e6c13d617eb0f8d9cab299db08490fff821c43c5216293476830c42c2d68ed858d8226c13d6081b0b03826ec86d97f6d84249d9b416361f1b044d827ac2fd6081b0b0382e6c137617890438831c43c52436dadfa87452fadb64253e168bafcb6ca1788bab6c21242dc67a6d0f14874942f12159b05cd827ac2fd6084704039b9b43e255e6d8f26830c2dcdb1fff2336876faecdb1e8d3cea559b63fba666d84ee8738a8cdb0aed0bf65e9b6a45a6d2d2a229c1b4e4db586d053885e247d7e159b0ecd827ac3bd614fb0aad82eec3df60c8738d4561b618fe16df0b1682cfae0db084d1548830743a2a17fb04f58211c18024aad0bc482e2410e20c71053896ab4a89a17a10ad082874f35a084d13c085fac2f760c7b2ad6c26d43d6a09dd0f6a5e6b62c9a2781060e85fac2ff61ffb0bdd831ec120e0a8704f5877ac3db61fdb045d85dec2a8e7f64ad56cae042fd67604a556c21345d7d72ad8f469b752a55b1f8910458594429917cad85718784c6c467ce0a656c5b0c3b2574ada9b282b8aa95b1d59055c592b615c66f2d04b1859ac12d61fd30b1982dacf65a15ab0f098794c18856f2d857185a8c980a1e12ab96c2b8c3c86094304b15ecb615c61e2b05b585bac3d3a1e1304818554cac6a6ff90bb75b4b6f25a5444a696c5b8c173653050bf585d4c7a21792db0b29f0b2b25b0ae3058582dac2dd61d050f09878f42aa57e2d850e82e24a09a5a790acd5d8b610020a433acc856acf4421e810b19857a477a5722d8bf58ae02a45b7bb52a2285ee4d8597c2da786821c47d7d6c2d860097934130208710bc48566c3b360b9b0fcd827ac3bd617eb050d82b6c3db61fdb045d8581c108e155b049d8551c3d7608070fc3874545d7e1e8d26a6905341252091105c887644cb9a1fbf38e6597363f120ae30ed687eb42c7e59b50aa75c736143a16e30f898224c2fda0929048882e44757e1d910eac9cb342aba1e170ecf82a9cc59972cd861188c8410a562cd861e93934144616230f738235cae9a0ae33b02824343c1a0a4f0e578737cc69a0bfd04f485714bb5209a51abb8784c2e0615ceaba6c7b9c395e090d0f0682e14c69a08632f3285fa4ac99634d850e8219415721ebd2b988538a9a9b0801060085b8c16d21f6920a687c4c12527a610be085ddc2c460804a0a6c5b8c12266884af26d85949e196e4d85268785a9c9b3ce1050e5d9366d421eeaab26c7f9c2f1a17e70eca909343fa617d30f159e8844b261e9ca126c73cc3d561e59052192134f441744d852682f9aa89b0c010f208a80c1011784d840085fa417d22840a426c7bf4e6021532a826c30041712159b05cd827ac2fd61eeb0b0d822ec3d7608070f20874542fda0a35048687e84697e159904325f636143a099d304697fd41846448d0e8a9aa3411c65305273c8561c171217eb04f58296c13b60c3b0e5d8201c3a8e17ed28e88783410061d5935925aa36c81a232104298251c2a8e1d4704f5877ac2fd6085b0b438766cd98a0a62a246c5aec3d761deb0bf58551c170e232128e8582362dc6091326e285d4c16a64bc4a786c3004143a16e334148aa4486421d150f208bafc2f120b890638829c42b420bf113c0830742fd617fb0ffd8736c120e0a8704c3827ac3bd61edb0fed822ec17b6560d04ce939e42ea60a62ab06c28742dc6155d1d708246499420b93061c8244c3ab267250e5e9f492b81b0ae30519986642c660b0338ec59036180215870fc3827ac14361eeb0b4387e6c3c820b8905f88298abfeb16e30f898311c148e1deb0bf587a1c57024174adfac28742dc61fff0f46913d48bea15df3cea9edd43e3617530bf596094133a4e78a2fac28742dc67ef5063e94bd42ea616bd0f899a00413697ef5850e85b8c2aba0a7d297a85d4c3e260c470523877ac2fd61e8715c08298aa5eb0c012b028538cd00a0b890bc3879042f42081b053d826d289eb0c01050e85b8c3ffe09133dba8577cfcea09470aa3827ac3bd61eeb0ec387904ef6a6c750aae5edd618021fff3cea8585c16361f1b04f585fac3dd608bb0bbd82fec2d0e0b9b15c08790417120865046885e8413da168d0541905d614c64e78bf3ac3004143a72750aae831f4d8ea1e410f759a01413d616bd043d826d2e4eb0a7d3bda886c42f0e15b5040d829ead8eb0c01050e830d418fa09b5043d829ec13d6081b0bbd82fec2f36178705c48538c2b421cbd04f685a32ef6b0c23053e8738acf6b17f91a7f825e2f76b71d50bc48566c3b360b9b04f5877ac2fd608470aad8551c3d761d150b929c6d4108a158f2a9a566d617fa0a433b1a85dd2e36b0a0f0fff954d49e6a14ff057f8275c103e0a5f053f85ee4fbaa16e3351a9a2d43e26089320b2858744d0649d90fff824a4e02209110fe98552cae6a093f04c88585ad16b1fff0629876942f4a49d904b7830bc3d460a99311053cd6c2ca2ebebb9ad580414855735840087e243ffe) (ReplayFast.packedGroup 6 0x4da38ad590a8cc10555a38b71830742ff61ffb04f5877ac108e15470f8987494144672cd1d7057a8e39e616f30f7987f4c2c6609330f0582c2c13161fb32dfe85b9412120b79053c50a8e60be4b22be51c31cc2ce61fd30b19873cc1466152b3d915128e109216e304e4823c43cb60a1b0f2387c4c14461dccbf91c212414b60c3b04e482e9429a216b8b391d6f84174a09c8bd91deef4b64716593e5492c8e10021659142f9edf2c6470c7327fe87f4c3dfa4560b691c2614ca466e10ba91ce90470466002b291c2b8c39e616f30fe9858cc161615ab2d7082412c2475e2304c2829bafc474b030bc45788e3b3e08010fc482a9cf60608d7265e87f94ad0615c935618e9042e060aa5179087aac13561dab0a6487f4c186609330af98782c3c561eb30e858562cf3861e9d2ee185b9416526d032628825642eb209fd32a187464fd22152f2a28957f415f20bc31abb85d0417615dc3bf619570c12b21d1935705570e2eb215c532a1872baf3871f892b6185b94fd8609a3054c9d2b415524c50bf61c5b9c18f2178f32a1857142a5d56c38fc485ca4165251c50a9e93142d5871f8927c192904299217590b529e90ce20665432fc185714ed2216e50b94827a4d106080126a187f4c39e617f30a5587aac3cb26e1106218290c1242089905fe87a741256152b0e95830cc2c661d330b55877cc2a6673e92a345350e3c561e9d04d1964b2ca870c01063885e242b361d9b04f5877ac14761d1b0aad824ec12f20bf91f5f824a4149a178d0be082142f48709fd052187aac13561fd30619857cc3fe6155932fe97e0c18e217890acd8766c13d61deb051d8556c1276097905fc87ba41252091104ec57e0e15ce08790a6753e0e18e64ffd0fe9875743d560a430b7182bf413fa1efd334185e34d0520c1d13c08fafc2ff61ffb0bf5829c410e20c7104f5877ac2f760a870423875ec2a8e1f1304fa8214c2daa62fd0f9155a0ef5060816b341c593c3f721dcebd41c2124149a2b912541c5bb439a2295f15a0857c42f120c010526820746e660c070f208206c1782089b0be85a20e2dce08790e675c20e2be61ff334585820e3d5615ab0fe9858cc2fa61e2b0b799e8843d3a08990b2c5ec0e122a31013581dcc0c102d4b03aaa282122e6070a4d3ac854c0e10927f29053882722fa071db705539d40ada073a411c1191d42ea076e032c819b00c102d45038fb3821e43aed5903a8c085f3ad20734df06388fafae207168b0ac587f4c12661e2b0ed596aa2dc073a410b8187aac2b5661990fe9858cc3c5660030f9985bcc3b3e4202b101c2e6cd5f942038f4e8205ca8066c03852694e4298070b690bb483162a8070801391085c64dc2216592628857a4f4421e2105b05800e100217690fb49ab82bffb0a4d266c5bff62f1a2190a7fec31cc2ce61fd30b1987aac2a565aa8adfec52942a096bfdb27e92ff6109a2990b9fec570c12c553fd85cd96bf2c7fb09eb0ac350ff63d5615ab0fe9858ccae22096b04b1557f6b3fa1cf8b2fec27f4183215c52670567f629ba16f8b4fec2394d9f949fd8a8487d94161151fd8ed985ecc3f661fd30b19824cc3c5615ab0f259dcd2cdfb09c90af887902f5fb0c350f2056bf6c9fa6afd8bc4829c4b95172fdb27e98bf2a5fb6ec10b2c58bf690423191387e5f3f62aba1f550f205b3f615ca21ff05b58fdf4b26164fd86008238415c21e40ac7ec7b0cdefa1d62a47ec5face1fb090705c3941f2c1fb31910483503f63bd209fd056e57df686e2085ab7becfb4470bd4f7dabde826d2eefb08990fcc87a74178609f8bdbec7c643d015b7d85718284c2c260ba70eeb8897cf8023288bebec300453226d7d8fb09a9f29afb08010be9823cc16d61e8110ff87ac43e1233c705d985ecc3f6649810619858cc126617cb0e5587eac2b561ef30b2c87ac494f96a7d8e708790294fb0801050082fa450be0ac10af487a643c7a178306219e3643f8617fd0b3a87b32b0fb0be90bf4921f63d02707d864c87a72a0fb0a1d2bde9dfe439c609b50ada85af43fba155cabded3a04143967bd8f9287464c4f17bbd8400831843cc21e80a5ded7a04102e7dbd0b6f58ef6167e43bd8496876dafb7b154d1548576f63f7a0b16b6dec2124c95227810bf582fac15360b9b04c385e2417125ca92e5e83004109216e325129e094a3421df10ad4823c4103a0bc10ffd877ac3e767cbd048985e4c9c9a0a62be5ed74a416495cbd8e8a9d284dbc14cbdbf748205ae97b3cd10ad5552f615c61eab04d587f4c18660b6b05758784c2bfa4cacb05ec200415c617150f8a87dbc2f3e1e5f064f85cd4efd20c4b0b258792c3fa61633049982dac2b56156b2730574f6129a4608b69ec57f482c94d3d8eae85572ea7b154d3d0493fe2ca7b084d13c085fac17d60b9b0bdd831ec120e09870bc482e24b9524a3d3bee859c410926a3d21ee856a4e3320816b51ec8644f2894a3d860082124432209c93662856a4135215f13a50820743c8217fb0ffd82f04184232d104f5877ac9e421eb50631875ec2dea3bd10a869a842efbb0c01050e879042f4255acbdeec784c2d460962b5eec26142edd4bdd85718784cbb520a3eb1eed9b14109143dd8600821241392085b062d827ac3bd60c9b0f4d823c413020808b4eec2124399215c93ab68734c15a616d305b28239439ca43ed2a22993743c6e1f1f05ff857fc2b1e0967046f87dfce9ba083f255685e24109a5b64ba6ec78d4e4da41d8b26ed1fb4109a551d37269ad74c1ba744d130592972c1bb0801064082a04106e31410acb82dac3ed61fd30b198542c2a566d5cb5aec31c42f12159b05cd9057413d617eb04239f672dabb0849050e9ac449aa214c30a6e87a74187a155d20ae85e2410e21e293ec6505762b361d9b05cd87e6c13d61deb0bf58286c108e1547040387e1ceb394a5da8ce85e242b361d9b05cd87e6c13d61deb0bf58286c108e1547040387e1ceb3a14c33ece87efc137e5b9d0e579be743bde21feb7cec2dac3ed61fd30b19873cc1466152b3a8e56e761002)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x684b840087ffc18960a4b0b258252c3fa60c330b19874cc2a9609cb0f1587dcc3e9617cb051587eac2b5609f305da87a7414860c4305fe878f42cb20a59042282e143f8616190bca85304d2164f62a8c5c734c15a608e5057290a2c3bde4e8b840082b8c3c26527305b587dac3fa616330625854ac396a72f30a5a50a2e10021f890fff858743dfa0b950e5a8312c14961e4b04a587f4c186609330e9985f4c11e609cb0f1582dac29661eb30fa585f2c14561fb304f9887fc2c927bed0b2c92c8c3cb2285f2c4087a643bd214dd0f9082c442e1208f50ed89a42e3a9a16cd05b65c42e172a2592a885de9cc18965b310b255f82ea0023100af05c293415a2440aa705c2ed487661e9cab05c293469a26210a305c52b417da17fb04038301ce41709eb0bf58206c3dd60b9b044d989242f114c0b8526902c2e8171efd369e5502e295a59b2b205c893c1635440b842487bac2bd60beb04f5877ac2fd60b1b0fbd8296c12f61fd10bda87a4493a26722b3f9c21242dc6086d041785fb4149a0ad1243454fce3b2a1cb506258792c3fa609330be9831cc3f6666f2b2f9d27cc3e9d45f3842485b8c398a0ac50e8a527ce2fb67f23049287a44107141f38b8487c24bde708010fc4872c42d622378ab79c288c185966f38b84820043f121f0905589240446f172f38bca94bce3d3a1dd50f4050bce2da65cb32c59979e2d9e76d733d10945cae9e71f890571975ccbce61fd30ed985a2c3b161eab05218310c2a060b030f4e854ac3a5616330e99859cc3ed6153319448784c45e21f090b848264ced222f890a64575ceeae66d73ae0685bf4eb3175739178945caaae70c4b0b259dfa43fa616330f1582dac2b564aa8a8b9c2004396a14b5062a8c3fabce714cb0f15956cc3d397673a2399e884172a4272a339d72cc84e57a738400872d4296a0b950bca9eecaa4e775990afe971ca84e758b321b187a72b8e70ae3051997304c332163304819c76288e71cb50b9a9e884b982163d30cc5c1ce15c60c4b0b259dfa43fa616330f1582dac2b5657b3852187bf42bfa47a8bdd9c575413aa2840b5d9c2b8c3d3a163d048188d9c3e6943b38f7e82dd2fb670ae30b0e82d7411060a5304b1556ce2a0609d50406516ce3e260aed38cc566cea6061788b4d9da774ca7949b3b9818c402e36717eb05f59894ac3675e790f1e854f4fdc15eb3bebe9208491fa3580bb59c73cc2de61fd30b19878ac2b5640930f4e52ace18020a47249885fac39c21f611efe572cec9660a431509856ac39ba27d2b259c5d743eba2c550e5a562cee166163d0f1e8c842e1670c433bf4856ac296a16330e9e8b342de670ae30f1e8240c147a16590e7987bcc3fa6093305b5855ac3c260c9304b150cce15a21cb8be99c290c188640930efe8794cf541553384df984cc926616270bd38299cefa5493385f7821fc2f7e57d2b099c2004109216e30fff821b418da09a7056b85fbc2cfe0b7f28298290c18864093057e877f417fa36230f4e93b043c7e1e2b049587f4c18661cf30625853cc2cb25c530f4c832843e6a178d0aca877b477421cf4bbe9c2a9cafa71fff28698235cd7a60aff31e95af4ec7a616670f4785d7c94a563d3a8298290c18860afd0efe82ff43c0645d32a225974e2fd6173aa2e9c200418020849246983044142216110f088789c294e40931b1193b043d3a17c70f15824ac3fa60c330e798312c29e616592e2985464184e1e9904d28328413721f350bc687f6c2b2a09eb0abd85bd291a70b9f0b079294aa1a70c01042482b8c14621d31059885cc418ae0a3728298290c188640930efe8d88c9d821e9d04cb878ac2a561fd30b19873cc2d1616730fb5859643cb25c530f098546413d21cd90bcb8254c3b2e0a4504d285b943e0a08691944874ec3e2e09eb0acd8762294a75713046b87efca8a56253860085d8429c21e40ae29c20042cb21e590f8c96402a8a7505305218310c80a643630f4e95ea43c7a2210a829c7aacc3c63dd0a029c290c18860afd0efe82ff4cf261def204959e4e10020ae30f4e878ac1256152b0e9587f4c186616330e99873cc3b160c4b0e6585aac3a9615330b2c879643b6a09e90af487a04fc82162105908328481c61f350ffa87f8c18a615950aaa858b43c5a6893040b829343b6e0c013a498790429c27d0330915d24e10920beb1b9985fac2dda275f15285a24ea126176f052285ebaa1271e450aa2854ba81270ae305218310c3bfa1e3d048194802ae2708010fc4821a412d215693489858c43c6208370b8b824243b6617b30fd987f4c2c6609330f15856ac3de652fd0f4e5a44ea2267112a489c548ca7c171138afa9c84aa22708010500857a43cb21ee70a8b873cc2de6762d0fe9858cc3bfa1e2b0ad590f8c18857213b60987aacc3c61fd30f158545c3d396c13840082b8c14860c430efe87efc87c61e2b0495854ac3a561fd30619858cc3a661cf30b458732c2d561d4b0a99859643cb20bb50f40878f439b240e304a985b9287c71f89057187a7412061e3d0b2c873cc2de61fd30b1982dac13161e130ba287d142dc961e3840087aac2b561fd30b1985f4c2de616590f2c83264b2017ae38400878ac12561d2b0fe9830cc3a661cf30ba5852ac3d561ccb0b55854cc2cb21e5905218310c3c7a40e30f40857a49ec617fca071c200416420ca1058c994429ec70801056087d043ae967638bc6983f482c57b638b798a17c7fa16b6384fe877a46121736385218310c13fa37c0a1b1c20043c561d2b0fe9874cc39e60c4b0a9985964296a7f053f405a58e6f821e9d062185c64e9796163852689e0282c73c4113c085fec2fd609eb05c38211c29c61ce33d31c28742dc61e230511855742f461f12b131c7aac2b561fd30b19878ac2de67becba31c7e243c56152b0fe9858cc2d16167319448ac6ae0c70a430621857f4fac940638ef385534153d5fa395d893c02df4747a30bdc823dcea4609a50ebb51e8e10020b690bb4823a42f726d22b9d1c5ee43ac20c4330cc9368afb4714e519449f0041885) (ReplayFast.packedGroup 6 0x1d170ef38239c13ce0a17048b82f9c532264fd345d521eeb0da43bd0b708205ac0f708690ab4825a4c77a531b0eb59aa84f97557bb8b538535ccd766aa118509cc6ca63608d72c3690ef42c1e0b9f0bdf856fc10fe0bef04b48205c937609152b1d96b6c147d49bba7fc85fac17d60b9b2f5d91f6c9a755ebb8b0a8c4047d7e0b8921b88211acd770b9f0b079640c917608690ab4825a4c77a531b0eb59f2ee81761d330439964c4d17574bb842485b8c14b608071fa0821b43bd968bbb84d85d9a91770bef285d5c2ee15a272a0a85dc21fcc6760816a05dc2b8c2cd6096b379dc7f4c2c661e2b05b5856acaf660c42bd9dd61b4a636096b0b19856acda760a42b19dc56fc2f7e7303188093362da77740b051f534eed54230a1051f8235cac764cbd0b228251414de1caf39fe87a8cbba24bdd0536857f4178a54bd0521558eee4420bfd318096c6c14861eab04d5856ac3fa60c330b1985cac15d61f330b79920ec18b21de90f4e9500c15861fc533a8520ee10020b190b8c87a043d3a0b410f61903f2dfb708010e8c831648ff21d41122051f6eabb615bf246d9d4f42c8a09450e578570c14de1d1904a7827a4d4363f1137085576e8bb6789104175176e91b6753d0b2282514f1221ccf0a6782e3c2b8609e9350d857143d5609ab3bb587f4c18661dfd384156b6e3fca0c152bad52b6e2fa615330fe9874cc39e61eab0e9590b043cb14cdb860e85fec3ff609eb0ef5853ec2c0e1efb2eb55236e2b220c791a68979b2c1b7168b04c587f4c2c6617d30bd985bccad55575b8ecf82b8c2f7e725b0f218250c18ce083705bf8a6444f0262eb307e85facaf7a0a9b05cd831ec39f609fb05ff975ac2da6084504b182afc2cd6156b0eb587f4c12661d330be9831cc3de6087331cd829dce9361516b92dc2a9c11ae0ae33ecd855f43afa097f0fc18a6444f0262eb307e87aac2b5617eb2bde87f4c2c660a9b05cd831ec39f609fb0aff85f4c18e617b30b79975ac108a14bf31cd821dce9361e16b1cdcca24125a56aabecdc56fc532227813175983f42fd657bd054d82e6c18f61cfb04fd975acb20630a135509ca6c2da60845354d9cc6cf77a1fe7063c8793cc6025b1ab54dc205c9537749b0edb5ca6ed1360b17063c8233cc6025b1b3b80879dce93717891468826442d2208f11f4898f72d1371f85260d879dae1370c453e8d8ca243fce731b0496859ac3ad66ecb0fe9874cc2fa67b1b843995aaab6372eff10ff9ad8cd2c5731b849694c6e3ac60ac30f6190592fa370ae30639829cc2ce61e730fe9830cc2c661d330a5587aac2cd616ab0a95853ac18860a432c0d92aa4ac354e1b8f1582dac9551561bbed985ff43d3a0c93051e8258ad4370ae306218290c3bfa09fd32569bcb412a6267939fe5306e108a08ff18c885a14af0a6bdcbc0dc290cb037481b05715a06e7d22177aa40dd57ac75ed701ba55498662a0370a1d048382e1ceff257bd043195a0439c577eb842485b8c10da15a70f6b8743c18be157f0bbf878fc2f6e164d0ea2877b42ff659eb04035d7ae7d221fdaaaf5c310c1486090337805e7ae3a8a63aaacf5c27ac2fd61eeb327e96baaa3d716390b72587ae3c56152b0e9587f4c2c661d330ed9859cc2a6641f2a375c79dc155a083ead75c31ece1f96aeb8eaa830742b6a3d7f040358bae2c9a60fd13c08a6442fd60c7b24b55d3ae2dc61ce30a718288c7b7d78eb846a87732b1d71d550ee65a3ae2dc615d30f6987c4aa1d709f52fb5855ec449e3100afb5c3074774209f4a7b5c78b42dbd776b857187aac2b561fd30b1982dac12d67bdca5b5c5914d989736b8600875542d6a083513f08d09abad7556b24b55b5ae3fa60aab04415d5ae128a7e22aab5c28743aaa7b210aae82d343dba1dcca4b5c3004143a15b504da82d542eaa7afd0aae5b9ae3ef216e4a735ca644c9f9766b860087784130215e0a335c31cc9bc21fd338f05a9aec9fa164d14c85c9ae149a0c1d13c085fec180e17eb04f58206c13360b9b042d8226c17126cc50be8823441011706ba410956aaa0d70ae30a658732c3fa60c330f5585dacd75577ab862285ef4c17967ab8eb0821f464267fc0add5db5f418016bab86219c9e4148573ab84b68764aa7572bff0b7158eae532272fca1d5c5fec100e09eb0bf58216c1736540aaad5d9b2ce1f965ab84009baac3cb209210f4082d042a827eab0b8c9caac9c157eab8aac85b6494816eab8fcc9c2acb1024a40ab55deef495561658a355c79143a8a0c273d9187b1a955744ab0f2c5caae2e321f031bc087a72855709170aa69fd22b95708b90e9c8df043bd20958aa55c2fa4f6f964ab8aa697aca895708010b8487c243e4214c10f405c2ae17fa1de9341087e0a815745a904e45fcae98060800af95c767c10021fff2765875a416d217690fb4823a42b8e0897054b873dc15ee09f70f078243c161e088f0b4787474825615b9249582394aec24502a495c29642de616331c3f9a88282571f670ab49b0ac2d0a7a2b0ac785b4c2f726ecb052c5e8ae3a8a15450f22854dc2eee08f70bdc8296439e6641105795b0aea8561ce515d0887faa8570ae30bdc8296439e60af30b79827cc3fa60c330b19874cc16d61d0b0fd5856ac12960a430621872d417fa15fd0eca825dcc0061e130407875dc12a66fa305269bb2c2b1e17c305e9822b4bffa5e0b15489894c3a2a153704e2828943f0a0af90bbb5bb2e108a7960a765c26fcb59576cbb12995b2e17d666cb8bf59858a8d97159b0f2d9502ab59717b9046b98b2c3bde52733d1058b2e10020ae328c59c42ca216494b29399c1cc396a14b50eca85e5488961e810fe987754114217210b59825cc3d561e9d05218310c1256152b0afe825d43cea0c330b1993a2c16e616730f298254cece61f890fb2825942d5214c9051487e14170a17b0a4a5c20043f120ae30fa2853142c921de30ff19a12c396a14b50bca9112c3fa61eab05218310caf52163d0495874ac18661d33050585aac2a6608831c8e87a02889708010be9878aca5e5))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9911a1f874943ee216231c5f8ab442aba16d50eac90d9af9af174d222b5735ec1ae4551060e9e35c2e9a08ad3bab9565af1af7f57386b9f59c6f1e1ebeb86bc598cc2ce0b3eb06bd3d5cbeae7f57beb382f3abeaf174d29ab9565a9eaf67573babcde3c18fd5757adab83002ceaf166330b394d5c167d5b578468873443c82339f293354d5e18020849050e8260c115a2991307e830744322681b0f2085fec180e08d10b508268413d6081b04438226c3fa2099104e48a5542dda09e50fd285a3482c6173d0f415295e10920c1d158185fec180e09eb040d8216c113674578418830c42ea23f28a22bc22b4ab2d78578600821242e9a559704568a644ebd60c1d0f2085fec180e1ea10550827ac1036085b0f6d8226c3fa2159104c894e5e3ab209c921cbc2e9439717d97840085634a3fa55733e08872d2ab2f084922f39a25c3d7e092f056898a5c3fda16ed294b87f441636171b04f5877ac10b608470aad82724687e08b10eb88cf1c17d217aea94bc2644992d6297860085fecb7ce09eb0b5088882992f0c01042485bb415da721704e487a846aa9689786009b21c9d0e1e410f5085a841542691705e79851c122215913af38793c3ac615630af48a60439e60af30b7987f4c186616330af9878ac3fe61fab0ad585564cc22509104115a45e2f9e4917842496f9c3fda16ed05769c85c3fa20b1b0b8d827ac3bd6085b04238556c1392343f0eb8872bae42f0849050e85b8c2b22099104e48216c18b60a5b0b2d8796c13d61deb0bf58206c1436157b041d8241c2bb61e470eac87c4c15720b0d05418557411aa7be78ffe873d2b7cf08490bfd8301c13d6081b042d8226c3fa2099104e482e9452a975e784008a08c29826090a2f3dcc0c180245513123830741636171b0f8d827ac3bd617eb0f758216c3db616070aad8551c3bf61e4104689439c135a08490b7187fb42dda0aed04e487c4c2b920991044994fa4dba20afd0b0e8a76418aa3ed2a873c2124143a16e30f5f824bc3fda16ed0576827243e2609911a1f94fa4139a0a030ffe875642aba43678acc9059afacf49010ec699e1cef4d4d678b7182f4c13a61dd30ec785ffceb221f12b4b3c759414d232893a319ca02c2cf44672de35059e13221fd1058d85c6c113609eb0ef58206c3fb61d7b060382ae456fe0b0d0ff65499e10921eeb05f5827ac2fd60b1b0abd85fec14b67fa704e45119e14d232890639859cc3fa6163305e5830ac2b9659a6bfd3c264456fe1fd10b8687fb2ef4f080130d3829a465120c730b3987f4c2c661cf3062582f2c18560a330ae5854acb34e1e810b2c83264194240a70f4e5669e15c61fff0f58821543a9a4080b0d3c2004954e0a010f5887c243b661fb30fe9824cc2fa61e2b26be87bccf6454aa784009449cfe4e1db305d987ecc3fa60c33049985f4c3c561f730f798792c3d021e590b2c9efb4194216192053c7e5411697f27840087e243e12170904d882ac4b082642726be87a0442421fd30f19822a42d6617730e798222c2d160bcb049985b943cb21dcb0612858643a9a1dc30fca8b4aaa24f08010fc49409c3e121709055896104c84e4d7d0f40884843fa615330454873cc2d161eab0e9985b943cb21d2b0e6c87f143bd243e30bc15909e10021f890f90873c42cb214c93900873caa04f08010ed987ecc3fa609330be9878ac3de61e810f2c859643bd2707cade3c20043f120ae3050087ac410aa49010f848d78c3b660bb30bd987ecc3fa60c330b19824cc39660c730af98302c2f1609cb0f1582dac2e6614b30ff98322c2f960a2b0fd58262c2b561e4b045a9bd1c12b25f470f4e9231c299208910e5285b042dca14dd050c830942b261ecca463c7e2418921d5123a8879b43b861eccafa3c58f4753d6f478fc482b8c3ffe17d50ea690d1c2c7a16cd0e66875442f060c93062485db2868f1f89057185f543a9a161d0b1e874f42d9a1ccd0bc18324c95221fc304148206459016147856887f443e36089b0bf58206c3bf60c0711065991e100215d90fa087b62b48f27e50f9c5a91e3d6215e919e35c91e2b220a2505ec5891e186208313e23c234484a15c47851f87634a7e65acb057285394b6f94447840087e2415ca21ff05b587dac29d61fd30b19874cc3b660a330f3987c24bd0e1708b3c3c20043f1245870eb1859ac3ad628230fe9874cc3d620ab10be9831cc10e61e810a648ca24e0014587840087e2415861ec3266889da4704a3d8316448b314bd0f1eb1055888de29d0f1eeb05f58a64413d617eb058d8256c2af615fb0bfd8296c148e31013b83826b2b90f158d2dd45b21e15c6530730f58758cd82216c30f099f5443ed614eb0fe9858cc3a661db30519879cc83e56f07bf0582faa9e0f4bd50eb15dc1e3fda08490b768272413221fd11a1f85c34139a2b7ea983c59ac3ad654e10fe9874cc18d217d30439980c2aa0f159b0bc45941e3f1216c305e2857f43b26096d3e225c41e182a49faa883c7ffcb0da43bd0b0782e7c29ae16a70edf85efc2b7e087f05f7825a497fa64fd040b97bec97f61caf0ae183004a00e0a6f0b2285e2417126bfb05f8824543fca1e4105e08a342a00f7ffb060a85854bff97ffb8bc4822c4d7f60879391085f3c2b8a09e90e8c9fe8413f16bfbaf5d9d4f297f709450bc482e242ce20c7131ee827ac16360c9b0edd821eca3f617eb05f590e84efba49fb848a87f94e93551fb852d8291cead63101219057beecd960b9ab77dc5f4c2a661fd30e99873cc3a561e590b2c85fa4f9514afb8f2d8864414361e47188050bee3ffe0aa7287d953ecb0da084d0edf553eea63640bb347d821342f1a7b3ab47dc7ffc127e1f8d0b0b543ee3ffe1dbf2bdd82184c0f608d7243d94c6cf2c2466b0b35825ac2ad61d6b3550902ec3fa616330499874cc2fa61e2b0ad58792c10e60c43052195ea4f8f6567b0b7082d5c3e4e0a9f05fb85bbc13be0bdf0fef8a644c4a5567b8b6f969ec3d8e1f17353d569ee651256aab53dc5adc3a6e1cb7063b859dc2f6e7d7cbe3dc5a9c16ce) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc310b4882644cfdf0c01365882122f7df606f0ad68735c2dae150f0ff78217c3cfe1d7f0fbf85b4c3ac26dcf0b1f9f3bc10f262ef05689851c2d2209910ac8826b4180208490afd877ec13d617eb0f758216c3db61fdb25688790413921d590f5090e5ac5df69b72e779e5baf9df205f0fe7573be15a244ef0fe885a44a52e62970ff6513be18020849050e85b8c1636171b044d827ac3bd6081b042d8581c108e155b0ebd8551c180e1fed0b7682bb413921f130e9282644687e50cf0ab8857342aba1e41156882a0c2b3248cebcb7c300410920a1d0b719891c8aa27303058d85c6c3fda09eb0ef585bb415da085b0f6d87f6c2c0e155b0ebd8551c3e2609c90e9282644687e53e92867855c4139a0a030aae8790449061d590541823442b320ab8b037c5efccf5e77af3dd7857dc29de79aebbd7c325c10ae79aeb3d7c763c113e79aebdd7c5b4c875e22f139908e094995e1d8d2e6050ebedb9e0a3f33c3856fc29ae087f05cf8583c17de7aaebcd7c7584db9e0a3f046b8767ced5e0c7f33c3856fc29ae087f05cf9eabaed5f16d3063f55abe10020a0104a09963af55f16d33597932bcd2020c012743962bcf99e0bcf0b108c27cc28d4caf8be98e0943fa627690b359c8bc3ac558afa9179d8bc1162652f391792cbc3ac67f810b35855ac3ad61fd30499874cc18e61ef30439969ead65f0a391b8f52cbe29e20a0936438883c2f9e722f05688758c922e156b0a8c8b7f2ca5f0c0113b48e094598a7ccf1dc185884c84e1d630f2085724298616910ee08cf92ec5f478f14119fe3c2ac61d63391787a74147a3d82b917c587453b1522f860082124143a16e322a89cc0cc48e1fed058d85c6c2dda0aed04f5877ac3e26161b042d8581c2ab61d7b0aa38224c139215c90e9282644dba20929286785874116215710aae8c5fc3c8228e50a7896182db9f1fb52c9b5373e10021f890540858c43c621e3734fe927f43b660873334887f4c3a661e2b0eb58aac2dd9f166304568235c137e1d9f31679033af59f0ae30b7285f14104a0959299054b3e3b1a5acab167c75842dbd42cf8ac69c06af99f08010f4082504af6d4ccf843c831e4167e44470be78253c7fa2703128935233e3db61fdb2a565433e43621ffd04fa5033eee9e6f4f0b6f57d3e7b3e0c00b7a7d711cb26e0c3ebba7c7ed42dbe0b3f22239de9af69f08490f148d0fad69f6297301b52d3e19321658b9a7c24546202640b0fe850d3e18e617b30b79969eada9f0ae510ff82dac3ed61fd30b19876cc39e60a332b555253e131a7062b8a7c224c139215c936e85053e395a4f7cbf27d5ef492d55e4fa42796f42dc9f0c1d0bfd87fec100e09eb0ef585fac3dd614fb0b0387bec18f65bab2eb55093e13222410be27c59f42d695c4f9b8f8573ad89f5bab39815313e18020a1d062392acc3bd61ce90574820ec8665484f8ebd9c13e54420c1ca827c7ac45046478f37c75fe3e930272811ac15be3e3ac61ec3056187a7499a23d82a3c7c78ac2a561fd30b19876cc2ce63582a9c7c7cb44f0229910bf596eacdb1f0c7b266d5363e3ffe16f31dcf9e582cb1f1e3538c7887fc16d655b70fb55263e15a25136b8c7c20043f120ae32cbb824542bca1fe5060a821e418f24a8f2c9b8593c3b9e6bb7387b52a3e109216e30fda9aedcc9ee166331fb96fdc115a0c1d0bfd87fec100e0c0704f5877ac2fd6081b0f7585dec110e093b0f7d8246c170e089b3a549843caa1e760f0b6285b3c109e49810af497f0465121f09045885ac4165e15230bfc5543e18020a1d054a87a54132a155f05ce877341446377eb087c300410920c11050882e0413c217d0bb07c3004143a16e33e078797411fa14fd0b8987f5c3c8208d1397b83232f81f0c01042485b8c1306400f0436831b43dae1d0f0e898790411a2700f854682234146a1e82a007c300410925df70520874c43e621697365b857a4bf823288adfbc20043f120ae30f279c3dc179d63f7b0b39119cd48e6240aefbc22b4788217fb04038301c13d617eb040d87bac10b6177b044382e1c113674a90b0797bde1802084933b18790411a25cf7397b85a342dda0aed2ad182722e5ef0c010bd08268452aa09910be8573de143a16e304c185cf4cc6e4e78b27bde5dc10021f8905718233c125e70f78af4926045dfe1e592fe0873cc15e609f3194487f4c18661d3319e385c241816178b0ff98252c296217410e608dc04116a14c90f0985f543e5217191f805e5de6e3e17ceacbbd5edc17ca0bd304e98774cf26e0bef0600821242dc60b9f393b8304414221ec904338799c3fa2640b0f895c9de2f7e15bf0a6b8583c10fe0c01042485b8c3e264e8704238311c3c8e73030f20827ac3bd60a1b046885a8416361f5b0f2d87f4413222f3eabdbc5efcb76d67b78f1587bcc3c966ab6addbc5a9cbb6d6bb78ac69f65cfb4655730a5a877d417ea74f2aedbd72dc65120c730b39956de3fa616330e798312c2a566ab6b4dbc7bac17d609eb0bf582c6c12b6157b0bfd8296c148e7706bb5bc548c3ff156b7845697ff4788253572bab98a5ad56f0801142f879642cb21e9d0560874f411695cb78a6b9bcdad96f0a1d045689e042fd609fb048385f342a461e230ecb85574c3d616b1061e87a74143233c6b79bc3004109216e3329b821b418da1d0f062f87fb42ff60c0704f58206c3dd6177b044d8790411a2083104d082232ca6f0bef349b9e4de147e59378ec697caad26f1fb505cf958dae26f15910b01544de183a2781340d96f9c2fd6088d04cd85bb43fe156378b079c8dacc6f1d530f41518de15a21cb90fe887b9413224ee0b91bc21fca86d523784c1822b4183a08070bf582c1c170e1e7d0bb1550deb9ae0a39056891f5cf0ae70373eb39565ae06f1663281bdde9c167d6037842487bac17d609eb0bf582c6c14b657d78fe882644f2e147d786009891c8aa27303256882c6c2e360c1d0bf5827ac3bd60beb054d85eec3bf60907042d87b6c2ab615470f209f35c135a0849050e85b8c3fda16ed0576827243e26) (ReplayFast.packedGroup 6 0xde410b9b919fd0e02647f2bab8758c13821dc11da97790618020849050e9f33c2c421e4119cfa61042d221fd12fb5873443bba66a904e47e906180208495120831ddc4821737233fa1c04aeae1cd10f68827047469e24185689827b44830c0104249f33cec5e16210458879042d2209291070731062cee79a904589d8bb6883626304e185b0c99a27d51318885e0c3fa61e590a55920c330837ccf3b17858841162339f15a97c10618120bef6fc0741068be6c041055d89604c4a5c041a2f982aec3d76720b04dd77e062f7eb380cfc0c30742ff61ffb04038301c13d61deb0bf58206c3dd6085b0ebd82e6c113662530e7a87bd4a81614d504c883054cfde0830d9c0fc604295a0c1d0bfd87fec100e09eb0ef585fac3dd6085b0ebd87bec3e0e0b9b62c08583d2b01d5819601821232b0362532a05830548aa1c581860082874152a1e9504ca82e7439ea0af50ee6856444da1f181c0c0b0a04173e087f14c88583d830362532ffe6060610f20c79046bb7a068ce6158d47409bdfc8cfe0bcec740d91fc2ac61d63059f8200415c60ac30be78253c99a22eff0f0982a8c154a16530f4e958d5ba021fd305008215418963921045a70a07f9020aa73c9b7f2063f6a160f6b807720618020849050e85b8d2202624722a89cc0c1636171b044d827ac3bd6081b0f758586c10b608bb0b038556c3af6154704dd87fb4f2be0aed0b76855743e2609c90e9282644687e0c8904c4821c4cca21d150f209618410c9d701a8ff927fd7802fc015a80876db0e030c0104248260c3fa2169104c897d3c139216a104d085bb452aa168d0ad287e943d0608b7061e874646f3ddd018400878ac3a561fd30e99873cc2a6627d0da80c5ab429be17ff48809891c8aa273034b0082c6c2e36092f04f5877ac9ffe085b0aad875ec2a8e795ec880c2124c4a61e890f7582fac13d617eb058d8256c2ff60a5b0523b580439a21ed120f475806afae0848cb00c2004c48e45513981900a41636171b04f5877ac10b616070aad875ec2a8e755f0f15874ac3fa61d330e79854cc8a01fc018eaea7003780316c70b568259b38031db70b56852b43d7e14df0bff87e549ffe092f3db1858cc2b561f6b4000900a4562262530a7087bac17d609eb0bf582c6c3b76157b0bfd8e3842daa7fa6c000c77a4b9be1e5927d085caa9fff0c01050e82b44d9fe62472568900a4163617eb0bac827ac17d609070f6d87f6c2aba1d59054182ae4e17615990f7282e94ba421e40a4ffc78dc2d5a1716a8ffc20043f121663372f82a9cd8fe1d5d24bf852b495fe16310a9887d5c3f2a58fca57fd19fcdefe159f0b5f82f3c15a274ff367fd894c29c26b4eba7fc2874c48e4551398192b441636171b0bf5827ac3bd60907042d8556cfafe155cb7bfc20043f2a1ec30eb1859ac2ad61fd30499878ac3de61e4b355b85964fd0208b4bebfc21243fda16ed04e482644687e0c713328852bc18de591137a8525fe2d6e16770b8b919fc2e6e0ad1202f9407cc48e4ad10bf582faca8bd467fbdb1858cc2b561f6b1ad48758c2cd6156b0fe9824cc3c564480b63fc235c3b6e0b9f043f941fac8ff08010b35855accb7e1fd3049999edc3d01507fa3df9894c3dd60beb04f585fac2ff60947052d8291cfb7d47bfb12391544e6060b1b0b8d827ac3bd6085b0aa39f6fe3fda08490b7182bb42dda714f0f89596fe2cd6156b0fe9824cc3c561ef325a787a72a37f086105539f0fc2cc616ad04569da2418ee16b70b3b85edc3a6e17170f8b872dc176e14b7322f950fc8e7e7c4132109e8842cc217d30419828cc2a6630a10fe9830cc2c661d330ac6874d439e60b2b0f5582acc14161f6b0e959ab7a8e7f40290afa91544e6066247058d85c6c3e3609eb0ef585facf44215610b308216c3db61fdb0b038556c17761d7b0aa382e1c2fa608330519854cca23e1fd30619858cc3a6617370e7982cac3d560ab3050587dac3a565adf10455f0fe3bde643f0b69878dc3efe543fbb6c887fac87f08d7341f879fc9cbe1dfeb41fd40fc2a1e4e5f0ec7540feffbe1d7f272f85ffaffbf4fdf042f9397c29bd4fdfb3ef9df7e3fde4e5f044f59f7eb7be16d7272f824dab7bf5e5f0fbf823fc3cee14ad0f5f9777ca59e1d3eaeefde8842cc217d30419828cc2a661fd30619858cc3a661cf3059587aac15660a0b0fb5874ac859e64df043c831e4125e08cf3d6fcef04b5bf1d35356fd737c95bf1e9d1be085c642f062ce5046c9b842b9bf0ae304fe903f42f061dc31ab85937e15c6402922a89cc0cc48e1759058d85c6c13d61deb0f758216c2c0e155b0ebd8551cda3e755f04fe87e543bd21783056e831643c061dc30a8c8784c919e170304975d57e143a1e9d061e85574f2bf08490b7187fb415da16ed0f898272413227b4f28675797e137e4e5eb72fda97cf4bd4e5fa32f9a97cf441565f8418923841861465fbd109e97e2a66382539805a97e2fa615330fe9874cc3d56166b0e958558c3ac6661105ae8ed62a8bf44ef04d65917ea59e09b6a22fc30243bde705eac2fc20042bd21de914205c17e141e505f85df82a9cd03d405f842482b44c13e4b9f04f587bac10b65cef0ff69627c2dda3f2930a352e7e18020849058d855ec128e1fd10b48826442b225f4f0f509fa7c188e16470f23877ac10360a1b041d8576c3cb65396bf4fc2124143a16e30ff682bb42dda1f1304e48316c14b6165b0ef585fac1036083b04838576c3ab20ab90e5c82c3415061ee50aae886c4f7cd589f842d87b6c3fb61607042393c7ac13f0c07314b8206c2d22089b0fe853c7e10921fed0b768272413221fd10b8d87c6c3bd617eb0aad82eec3af6154705c39847ada3f0c0104248734411a27c4704e487904f69e092906108b2a43fd9511f85689847e18020849050e85b8c3fda0aed0b7687c4c13921d2504c8824a4a19e155d05419f07c13ea0c210b6a5f07e143a16e305c98280c3ab248cf0b5c852f43d7a09e50fb15a07e3f7e481fb7679efbc2dbd501f8afd877ec13d617eb0f8d9bfbe1062))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16e3257d87c4c634208470b76827ac1392095b04c89cd3c125208d104e097d3bf5230c010ac09c9dbb52314e165488583cc4a5aa91da208758b95230a1d0b7187bac17d609eb0bf5876ec2af617fb052d8291c10fe1f130fbe853f42b3a1cf55a48852b42da9b491842482fb43dea16ed1f9469246acbe0c00e248c31dcd65e70bb0b176e24639ae150f0ff78217c3cfe1d7f1a8087dfc108e0c4705238791c13d61deb0bf58286c16361f5b05f58796c1092730343889894c2dda0bb704e49f3bc13220ad139a761c461802084939819894c176e7cef056887f442d2209910f20827242d421fa8f188c26fd89c208615270a984410ae1ef70e778247c2e3e96110eb085984f4421cb70be9820cc146615330fe9830cc2c661d330e7982cac3d560ab3050587dac3a5621ff372f8227c3a8ad041043c831e42d9e084f1850874d495be1d5d207e9737c298624e10af7658462b1a55737d086984618020a1d7870b6843f4237a213679ac843b4230a1d0b71ac0443cba1f7d0a7e82f5d4421b2118a999866524231d330a8194c0344231d610b309e88418ee17d30419828cc2a669f810fe9830cc2c661d330e5f873cc16561eab05598282c3ed61d2b10ff90b3cbffa0879063c858bcf5be1f4ed808c3004143a0983046bae78439d20ae904c785e7414ba27813af585fac160e0b870eb09e8843cfa1d370be9820cc146615330fe9830cc2c661d330595822ac3ed61d2b10ff9b97c3b1e0c1d257d87514180e1ce30a718206c29860ca3044db560541c20c7905bb855dc614215350e9a903f43d3a37c10b8c82cf373c3f1e12ffe83054f442af6177b085b4cdcbdf1e194c889e042fd60b870afa8307495f6681b2ffe85fec3ff60c070af287f94182a0879063c827ac3bd6081b67b08221c2ab61f07044d875842ac216613d10a6984c84217d30419828cc2a66208b0fe9830cc2c661d330e9a873cc16561eab05598282c3ed61d2b10ff9b97c3ceec1a1356f856db49c3445f28df71387c38208d753b082fbd31c1d8e1843c9336331c377f10600828748642e0e17870c5a543d2a155f0fafaa703c1c3160f60706838610f24636e070f06043fca0c1557b0bbd842f7ecf60f7b0dd2a42ffdaf61b73c82e1b9ec3084914c892bec51a2625304c892a0c1391a76185f7a97058d82f4610572887fc16d61f6b0a7587f4c2c661d330ed9873cc14661e7341b095aac18ed8361e530a7585d2c256ab0f3b675879ac21677222385afb9ac32991060e85fec3ff609eb0ef587b6c17b656ab4d30828e416b2b121177f99083d2c33c410bfd87fec100e0c0704f5877ac2fd6081b0f758216c2ef6160704438211c2ab61d7b0f7d87c1c170e089b2b55859dd34c20a396d30857943fca0c15063cbb683b4c38bc12ffe669862e6e7c4171209e24394c30c01050e853a42dd2098f0e9b8763c4f0244470b8487c24bde617eb0607822c43eee153b0aa29dadbe8c3e0a10af287f94182a0879063c8583c1802084946d0831dc2cee7c410f3b8a6444f024afb060e9a06c2fd617fb0ffd8301c2f760b8704f5877ac103608870aad87c1c113696a176d0b0e85bd42169104c8827443c8209c914aa9cbdc2fe216ed0a7885a34116e5cf70e8c87c9429c66c4106518741387431dd12fb583004143a1dc12b3685b53db435ef760d085a45d1418da1ab5785efd95424ccf1e2085fec3ff608070603827ac3bd617eb040d87bac10b6177b04438556c3e0e0b87044db06854d42092ee0d0dd2a52d425ef70b48b7a86180208490be88734411a209c90f20824a4184250eacb50c8c844da23ae0d350d2605ba027f8f3940822c4651217090a788845452a9caa18ee89333c788217fb0ffd8201c180e09eb0ef585fac10361eeb042d85dec110e155b0f8382e1c1136e8a1049792605ba027f8f3940822c4651209290b84853c452a9e8a186009d2a4bdee1dc104e097dac56a623211368782862f7e0c014b908263c2b02178113c092bec183a17eb06038246c1036089b04f0b56032e430a1d0b7197ff516420b430ba18767410ba16770bff948dcef4e16bec590ca6444f0260fd257d83074d03617eb0bfd87fec180ee24104fd827ac3bd6081b0f6d8221c108e155b05ed875ec3e0e089b05acb10843cee173745e0856ddbc42b1210e7987f4c2fa68620d890c59643cb23a210b8c87ba4f09a585f0f9b9c91c166dde2186008250410aa1e41046887f450e0215913db182cdc2c662eff0ad5a00030c43080106008212413063fd16e8087a042c6616211d1082c642b561e410e7985a443b8209c10fe997dac3fa20afd0528873442f064c5104e48df04112609290eae824942c05c421ab57940dc1002174d45e0824bc93023fd16e80858ccff1e69670ef98582c13161f6b0b84853c51f821e813213874842b927acf0b928a5531f831f890be9820cc3fa60c330b59873cc2b6616590f2c8e8843a32171904f89e13418921fb0c5e0c300410920a1d04c194d5c2d2214d504e097dac3fa20af515a995bcc3bba1cd10b8687c34f4c66a110b01827243dca45d4d2e0c3004143a16950f4a8557c3ebe16b7222faa706849e0849257d9a06c1392d1c18e6885bb41119e1c18600828742cc616d3372fbc10417dec6c1436085a543d2a1e570aaf87d7c3f0216b714bf821e4931dc6c1a22f876db0d83160f55a08579410f20c79046bb7a042e9a0c1d0bfd87fec180e09eb0ef58206c3dd6177b0423875ec3df61f07044db310511820801060082874ad5e6b2f3b1787a042c5e08b10b10879042d2214d515a9827d43bba26d0c460c200418020ae3063b85cdcc842467f177f9414cc8fe1d635a208530c3e6e9b410f208588411a21e81397b857a465421e590bc182bcc19260c330fd58208b36830b710a6a830b3568393412ffe72d062ff60c0704f58206c11366feec9a0f750411ae1db7359799e1c179ee241060e77506183a17fb0ffd8301c13d61deb040d87bac10b6177b04438556c3df60c87044d8235d9882fa417120bc50418ee6b2f0b177c5061802) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd2f18fd48272325e34e1b062178bc63dfa2f813b1a8290b05e37ae30f4e7f3c62cd6156b0eb587f4c12661d330be987bccf635f4f18a9596c8b69e316d3205d94c6b29e31db3043999a443fa61d330eb58758ca5225710cc78c7e243e1217090558873c429920c730fe9859ac554615630f4e828f45911ff7184c985b937ee30c01050e82a542d2a1eb5054f73dc70362160f6bb87ddc62bd2b771a5f4972abaee308d70fdf82e7d8ee1a7718b708cdfb8ee3bd71060a85b7dace25ffcedb8c78ac2de65b22f5b8e42c4f645ab718b2c879643e3208993c266cdc62a220a28e9b8c3004143a414f2bde87f54106a7cfd0ada6f5c7cb6217b97738b39c3dae31e2b0a9587f4c2c661db30e79859ccb4f59571f120aad43cae3154d3ebe695c62b9e1cdf043cb8ac3f2e317d30519854cc97021fd30b19874cc18ca1ca5049c85fcc2ce61f6b0e959dd0382e31eab0ad587f4c2c661e2b0b799e203dce364ab0b6f6b9c6d6c65052e738c5b7c2a9a09bf4b38b59c6ad965baacb38c77bd94e1e6718565be9c42d95c6718f55856adf4e31fd30b1985f4c3c5616f35538deef4f101ca71c93885b4c2bfe6d4f6938f21c43ced9271f638831fbc4e30ae305fe857f43dfa09590f0987a742e3265a0f638fd1c444be8cb16438821dbe8e36e5f43d8857d4c2c64d8f0bf582a6c1736f0716438826dcdc9e5ffd0ff292a6b90e369b36bd8a0ec3e0e31fff46589eef43cb216595fd882e3414861f5d30d96fec6159616cb0fe9858cc18e617b32d3d63ec64f0217eb05f594ff3af636e4f13c085fac15360b9b24fd61ec63f6adbb1348097ff3b76383b10edbbaec6fc426b2ed5d8c2b8c17fa17830b818df043c2640fd0ef487f1414ea1dd8c1d8c3004ad966163254185fac173617bb063d82e242f125afd3bee82f04e4d5e5b18fc282114130a0b8564d8879dc107e17af0bb785b855d61c9b18526b46c4fafa76cb0f5b746c7836263ab0437abac43e5dc1b1b83587adb03631e350fdfbf2c37d63094d13c077ac651a227810b489c8b35d6366cb174073ac662020bd304238291c3c8e0bff04f585fac14360c450bc28566c17d61e5b053b876bd6062756ac558c56943b4a0849060e9568c6e21e2b184a68a644f121c2b184a685644eca1fcb185dfba2c37963080104a285914135e156f5b988796319631eab0ad587f4c2c6617d321a7792c6ed969d30d258f274581a1c4b1dc588ff4414ca7980dc58c57a4cc8e09650f2c7a2c736625444d458c5c6416321e9d2c2f8f64c3c55d0b1bd10bbcc321631cf30f7987f4c1266156b0eb18558c3d4616a32b887bcc75ea21ef33188824cc2d864b20db98d52ac2cb1d7318571873cc2de61fd30b19878ac2b5666112b2887a73366315690526ba4c572620aa72967828fb66630c01042482b4493a21fd12ad187b0413921e4104d0b47033a6308490b569a774a6d23ebf13c09b6f42fd609a905f597df41391c531842487c6c14b66190dc98c7a9c2c7e1d8d27657a4c6180208490fdabfd442d0ace310e9882cc4159216c90feb858dc108a1f85049b87c5c2d5a2ebf0ec4738c617de0a1d6118859743cba08674518bc8c417a60b850fc2826142b5e0c770eb785ab594636e791740628c76462f2318422877fb64630bd3711887e1418ede2318b56a88c686426252e118f30c558620bd34e1887e142ced9c318b56abd84e951ac31842285ffb9863e03105e98274c3ba6e43104228537bc8630c01042485b8d20621f13052385fac17d68831060882844e69d8831dfa893ea56063625304228763b20630845047f780c6109216e343e8821b42b4e1d0f062f87fb42ff609eb0f75adf443f0a17b6dbe8d894c170a084504c2823fc2d5a3fdec3e8ff344170a084504c2830041092c5d104208310418220a110f088309c104e15670b56b9d442dc60c79051287f441636171b044d827ac3bd6081b0423875ec13769b511e1f7174785a289d174e887ddc3b1e2a7f0a7b7a746efe25d3d64e8c7f959ec189d18bb085384143a16e304c1a9b442f3a0a5d0fbb8763c29ee16ad13c085fac160e0b870f3e8738c29c616230fd19ecc43e25a6d18600879043dd60beb14c8827ac2fd60a890f448256c2ff60a474880857942ba21dd11a1f8c2fb85a314df0b56b4343f9a31f850edb6f346180216a156689974c617dacd1860085a843d420a84fa68c9e0453224afb340d830742fd617fb0ffd8301c2f760b8704f5877ac103608870aad87c1c1136ad50e868c3004143a16950f4aaa70381a3dc8114c8b0603fea30aa74fa86fd46122a8f91188067d462d4e14d775a86bd46dea2647f554863d462d2e15916ba86dd463a8a1d88eba8c2b4469a21fd0f3a8c9e042fd60b873827875ec3e0e96a10f7a66d4614061ef4f5a8c5ee596a1ab51a02f8307396a315bf76a862d46143a0983043c831e506a20af50f7a82f742c05835186008260c2d2209d1380787903daa31def46a86b547db4296a161d063547c62214d305f2820542c2a091505e98274c3ba6ee510430b854410ae77def4a8c2124108e1e47194f827ac14360b1b0f2d9d15bc2a38f9153c88d405bca24e5f0eff9359bbca30bd7061b8c403dca316e35c48a7144192e08570f2b82f5c186e1e370f898211c148e1e4704f585fac14360b1b04ad82fac3cb66247312985c5c48864dcf0f4b87d5c15a2734f78c894a5d5b219c51d3c8b0e4417dee450e628c5fec180e09eb040d87bac1136a490f228c21fc143a16e347c88c4043cba1f7d047e853f439fa159d0effb1244c48e0b1b0b8d87c6c13d61deb0bf58216c17761d7b05cd9502c39ea42a10b6a63e46108e1e4704f58286c16361e5b6ac069e4618020a1d0b7182a543d2a1cef0aaf87d7c173a1f130423827ac2af6170749c8c260c15ea71370e7a70e4617deda917d48b06442bda087f0bdfab646180208490b7187c4c108e0c470f23827ac3bd60a1b04ad87d6c3cb6f1912fa7823442d42734f0fd48fca3e3230c01042485a441382734f04948cc038323087f0bdf830041092) (ReplayFast.packedGroup 6 0xa4306218ca2417cec9a91b11854e5fee1c9a98ae7a95c410f20bfd2b058293b23534f6b056f786a62c3aaaa90621986643d5615ab6338ab9c43fa616330ae78293c3c5616f30fdc879642cb27b234aa4821bc17ce68930f9782694144a4c0ad554c78f43a0616590e7985bcc3fa616330639878ac2b56328921f18290c2bfaa57105f37b2a63c5a8f292dbeb92a4137e32893ed1be72418e5e4a98fc482b8c95b6c0a91944876b4175a1fad0af185f8c182e82f135b18553c18f2c2b10b1f82e55c5e1c0a98639859ccbf821fd30b19873cc2a5616597b1487a731e530bbf7d947dca61002c4b11fe885d3c15821f41063cb0ac4c3b1fb29ee14879642cb209bf7594c200415c6d229256da98a5ec521e9d0f15824ac2a561fd30619858cc3b6617730b458762c18961eab0a7987e2c2d561f6b0521a24a43e6a0ca1771487a042faa14c10581824243c260a057fb8624a610020ae3056087a042aaadd010f909253c17fa088304848586412a66e6af714c2004194217d50f8187a63ec5308010fae873743fd27e8133d5698a6100273a306219dfa43d56c6710fe9823cc3c561e990f4e8328439ba1f34e914c20043c7a1d3d064c98664efd21f35056087a03b8531cf3057985bcc3de609f30fe9830cc2c6609330e99831cc3ae61e0b054585e2c3c560aab05b5855cc1716098b0ad587ecc12960a430621826fd25e225215fe4b8f25f791bfc9840087e2415c6f4c9044185d7412a61e530f9a85b942faa17210450824242d523c34fde4c200415c6161d0b1e8240c87c66bb30f9a8264c398216e51a3087a93c79308010571b6725a59215790b0e822642c7a0a7921f19aeccafc21f3504c987a4c398208c10514697262fa661992760be7263fa61e3d1b817672610021f8905719f28dade273a34e64873cc15e616f30f79827cc3fa60c330b19824cc3a66178b0f1582aac2ae60b8b04c5856ac3f66094b2554894841486d2c90b0e858f487c66bb30f9a8264c3d261cc104608d1845b7dd2c98571bd3241106175d04a98294cbd461f350b7885f5339931e590b2c822643e32784d0e577d32639e616f30fe9858cc3c5615ab112f87a7309931e356fa4b6323719398c90f8f7632618fe98c98426b8323d1930a2511889406b9193d0c9344962326f6467bbd0a97b43263cb295490b2c783264f024bfd0bf5831ec120ed370dfa4c5facb5d5df498b3185ee5ce91ef49caf882b8b5e931f89057183194394a0aa50a649ceac3c25e74985df87efc11ae7b035aa47ed2614863a410f7e857f4f959eb498ff3a36242ecdcb49840082b8cfaca1e137ea487a043d321fe90551a0d2610460962fea4c200415c60a010590832842c320a0d0a6e8594c12c5b5498426aa524102d9549ac3e82003ca931fd30b198302c3c5616f34ec46e52613d215c5062c947ac99c1a949d724b7624a71e09bf051f877bd9c9191498e7985bcc3fa616330af98302c3c560b6b0ad5b89c48c41ae49d6c4876db9c935ffd043c9c8842f9e0bfd7338b19c510921783662485c0dd892f9710fe99eef554e217f30b2cb74043c72b8b0e924c564c3ee99249d538820cc14660c330b198282c18d61df30fb5be123d89317d30f15aa9c398931cf30f7987f4c126615f30605878ac10d60b6b0ab5be127c4e217831be085c0c3a0635a905d18258b10930ae30e8c87c94f94632896dc4873cc15e616f30fe9830cc2c6617d30af98302c3c560b6b05758262cf77ae2710b7285e0c2e061e13328382094c181db89b70885964f77a16090be9820cc3c661fd30619824cc2d16170b048585b94cf7a1d79053c77626181263bccec4dbf6cb645ed89848a926cb5b13c87166c4c3054bff98d898b0a8c404108e0a470f23827ac2fd60a1b236561627ebe214d305f2820542c2a0915188082f4c108e0c4705238791c13d61deb0bf58286c1636159b04ad821ec3a0e1f5b059d82fac120e1e5b688487a358d121de740d8b7bc38d13da89064b8759d54127302ed44c5ee410928c890b7b8543c191e1e8f04738763d03620bf7262782ddd50120c3104188211510123ebf05c4b32262c524088c644dac0c10c2a8896c44b1224162e0c1757847122703625bab041f87b7de111d8898a8ba06c4b75617ded444c785d03625bab0eef7c2275e1281b12dd59894c15de1eb704229713cdcbe94f176b8badc5da12086ed784c30043dcee3090bb3993f417ce1d8d04229b97da1620ae74584879042b821ec10b3888404125225dec584c300410920aa10b50bebc43b11e30986229acbcdcbe94f10e73bb5c5d6e216e77684f942465120c732fe087f4c39e6166b60f885963ca130a1d7e7885c24ad5615630eb1853c439e60ca30fe982a1416d60999269eb5cc3a2130ae375048790c128608130609820dc3d1e175f05ff8798c2cd61fd306398545d0362ceb10bef96ead37e2154d2498829dc3c5e32890edcbf3c3d41308d779046a8263ace81b12dd58755be41309bf05df85ee567e2fc090ef3a06c480c6def0fe04fc02411ce1d8f40d882fdc2a9a4c4f05bb8c2845e426aa1540482114dd9694f12d3d94c6c9e0e1d370607952c43eeda8098b70821151013ebb10e9b7c027efe20861400496eacc9fa0b1779f885d9b00139ff17e5882c5c108a42f2cff8c20fc17ce62530f5b93ea575e1f7f1f5f883024ead6540b43f8a06c537e2c3f0c3f8c2c5c15ce1fe70bc290beb37e3154d35fd7afc797e273030bb372fc7e7e27303058b7cfc6188abaf0d9f8c5bdc11de1ee740d89b13c15ddc3f185fb87adc107e6cc53ab59502c10de1f2f056f87a1485f5f5f1e7b88205b6be3164d19bf757c613d6151acaf8c31cc3ce663230fe9874cc3d5614eb2c14767c62fa60a330a999d6643fa616330e9987aac3ed61d2b2c0d787c62dce69030573707c63ac615630a6e854f43d39def186008287413060a950b4a82e7418ba7c4f054f75bc616d61f6b0fe9858cc39e60a337a787ebc618e22f3edd78db97cf2c294f12335969eb55e30bf70b2687fdb15e3153330cc9b5cd2421)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8e70b70a9dc4d5d6167d0b768751416c60a232f509a8442a1a9390f3ece5765d7b20c9f43ecc5934d4d6278114c885facdb1debd9c2c482f9c2c9a34273cf59a9ac12e20b172f9085b4dce91c3d98b26a3ec307b30a1d0b7187df429fa0bdf0b269793b5bb30a1d0f1aad7643cbacad8daecc283c3b3ed9d8caecc25357d62aad90bf59295c17360c15357e7676610fe0b9f0b07b276353b39b310e8b72767e3b289d9d16c8205be3b30c010bc69a06cf662432113c0983f42fd60b9b0e7d827ec169aead90f2083004143a16e30ea29058d35b26afd0f6e8288c154209a10aae8ea843e259ad9bc758eb83d5b31e7126546ab66129aa230e56cc28742dc6165d0fbe853f4122e094d4fc068b670362acd90bdfa73643b1e76cb0f3b673662c1e76cb3a586b3662c1ef4d8e66cde88574b18cd9ecf8b6363e9b3a4d90bdfa6d642da6bc590f3b69366108a4fa90effaf163f1b3152b3c406e3662a5afcb0ec6cde885073198d98496ad3c3d1b316d30496baec391b3704f0f7d623662cfa15b4f86cc21243dd60beb04f585fac16360a5b0418b32241861bf59bcf585b7c3b1a8058f7acc30041092087105e08be43eeb30c01042487bac10b666fcf3acd3b2c142e162d05269182c3e7dbb5996ef9b4c3b6b3174d217d66d6611aeed58f5acc78f42c7a16590f9a873cc15e616f30eca87f4c186616330f1582dac171615ab35d98290bdab3b8990ef787efc15c616df6b2c855f416fa177d0f0e82c7444be08777a6487aac135615ab0fe9830cc2c6617d30ff987d2cf442bcb10f2cab965bcb2fe5985e9a3624b0d9de59f72c996049979ee59fb948785b5cb31e8d0ec68785c2a7eed89525875966137ea699782c8598c3b6ebc59040b7e96782e2fb48dd2cf5bc4ddf6626305218310cde66da190e7987bcde9921fd30499878ac1556156b12909f6cb78b35ffd060a82934c2c617eb3101961b318b35c872ab9a2bc4f44294996d4c822bcc4c692f175cc8310c3fa61f350a81873cc2baa784d0f2c7c1673b321e8d0ec6afe643fca0c150edba0166147ecf61040b6fe663b6ed699265e67e66929e1eab0ad587f4c2c6608f30f1585bccb64616590f2cb48a43d321e9d0aea82e543e699b998ba682cb3d733080105218310d25e2175d0a8187f4de9921d8b0f2c82b042aa983998571ab9c4d6c67d332a9967667cd321fe5060ab9664f88230a132109e8855ce2c998f2cce266461427a2160b8bed2593320817063c829359ec2164ee4ccd8c04e6c58999c0cc9e885fd3208793120829359ec2aa190ee760667b3e24a40ff4cde8849482aa1935b185f9ced66178d2e298796413d2e1f0eb4cc75152d335ffd058b79a66bffa0816d34cc245462020bd3063f858b5c931da9985719253ca0d6aa190f55826ac2b5662630fe9830cc2c6608f30f15821ac16d61f730fd585bccb64616590f2cb48a596921ee305d190ff32933c1711e9479266e606eb48d24cc7c0c18861eab72a4856ab71330a1d0fdfa3864f77a1e090eb085f4c10660a330f19854cc17ce1edf0eef82bbc3fa60c330b19824cc3a6609730e798542c2d160acb061587aac2f56166b0505859cc3be61f6b0485874add232083f05e9a2464ee021e8d468c826343e061cdf0bc1983f44f029e690bf587a7439f609fb061ea9ba31a330ae30b7187ffc171ae2710bc185c0c3c26f97104498293c18f27b3122d97a466125aed89788ca2467f0d215cef88cc7ffcee021e8d608c82e3510929248e08cc26343e061cdf0bc1a79a494ae1e9d5b0c831e4149d8e19c30cb18642dbdb6198571877f43c260aa32918a0d238c33152d063f618662cc60bd30ef7a2863b4331e590b2c87c64f099aa1985feab9c414858a19dc3487a34177ea1e90f1687634126a8819051fa7064182a4cd9040b67066532227810bf582e1c102e4cd96c7083074dffa681b0af287f9418f20bcf0bfd87fec180e09eb0ef58206d60318819e338826fd4031b01984438556c3e0e089b60d068066d2ceade90eae9ed8c2c661df304c587dad17d216590e7987f4d38d20a6f050e87914c1fa6081050e983f44f02b3e90aae85fac297a0b870a7162fa62a321d1959f4c2874c1fa27810aae85fac170e0a6f0f228218c75c25e8145589244b5bd3b5e954588205ce4425ffcdaf4c596439e616f37a6487f4c2c661d030af98302c3e56086b05b58262c2f060b3d4e348768c154a65a11fc485b9343d30a1d0f6fb6ba4187a161d623485c642cb291490e6f983f44f02155d0bf5873ec13f6c6e8d374c55758dd34f6b05a682b7c3c4678eaed74f9da5e9921e9d0f2c859643c56092b0a9587f4c186616330ed985a2c2e960acb0f5582acc141616730ef98752c6512c4690400b740474421d19545887d0429820be905609a24c149e0959048487cbc144a9f690ac187e2417ce0c791548b0ac43a2a1cdf0b9282634b48d9f69857187ffc70ee17830f81854e4176a16e5692482e33ced31d5d65b4879642fd21f2f0aa289e042fd63ae10a91a46a396d30801057187ffc39e60af30b7987bcc3fa60c330b19824cc2fa61cb30639857cc18161e2b05b587fcc2e560aeb04c585b2c2b561fb31944b11a417ce9c69043787915ecd20b190f4087fa53cd217830b8187c0c2a721e1305c685b942caa1693056e679a63dfa09fd0e6f8293c18f2c2b0fb34e59a42dfa09fd2ba8659a615c61fff0bc18780c2e061f030f0982e34112653ab2e0085fac75c214c357a4aaec4149e09593a10831e4bc421d513d98854a480a19c698571874643e4a16e572348784cd5c217031fc485e0bc8d321810fe29af0388d315cf05f3be1a610f25ffcdc34fb2a43dbe1ddf70d492b6ddb526b630527bbea439e616f30fe9858cc3c560b6b0ad5894841486c9a905f37bea610021e590b2c92c8c50be1ee90fae85fa410de1e8105219a24c3e5e0b190f9087aac2b560a250ae787f4c2c661fb904d2831cc2f663ec70e8a8ca24121208b104028548c9779eda98571bd3243d3a16590f15854ac3fa616330b4587aac2ce6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbef5c22631163f6609090b7882bc43d0214c905f4877142dca0c050e7c6e117af0a8045050a9d2ec2fd60beb063d8241c170e507d24b5856f418fe16d359c260117bf0a0c7f5fc2c5b4d7709df85860e85fec100e09eb0bf587bac2c0e0c7b3f2775e1629a6151505e9aee1411fe62eb0adebeee3770b1fbd59c276e163f7a1dfecdc2c7baca4f20b890bc490c84122af0d8d9c2c56fd2709d385c5a8b3143270b1d9f51c278e16e20ed904d1c2c283c3f120ae304dfa0614168a17450fa28289c3f2e0c570b7b823bdcb0a9e050f73796170b0a14b704b4adee30b0b0c456bdc821a42a2a74bb0bf585ee417d60c7b0e7d827ec120e16e5306d975ac125a09eec0c2c3004143afc85054a85a543a4e15570e77876043f020b9d062ebea15c772bf710a8a8f5fce975fa85c942b2a142a2a15693a5da2ee43dc1ca8584c189e05aa7217eb0583859f3250b0c0904b485b842f72084544027f216108adf050633820dc146e1e8f058f95cb42cd6156b0eb587f4c12661d330be9831cc3de608735f82b5ee42a2a09693a5d829dc2fd617b905f5831ec39f609fb048398e6cbad60abedf82e78142a2ddf0585f785ee42c1ee9050a6ba1c131e0b092d4a789b97c10027bbd76b89413ddc0a1e80c382c2a9daf7208690a8a87794142a156904b49d2ec2fd60beb0b9d831ec39f609fb0483975ad9a0a1dd7112f821dc297e092d4658734163ace17670ff3ba364125a1ce74a789b97cad567bbd4858b94242dcdd905f4a88c40494ade9058430bc414398e9e0504637c417220a17d74f028785b220b14d74f028759dcc0ade050a8a825a57809de05b5feae0133c0b15693ebe7b81731e20a6906348ca24c84e0c73166287f4c48e1e6058400a481410d2156904b487f9c2ece092d2827a53c4dcbe17090f8487a0415626426c902e1624532289f92dd585d9c125a1fe6de02c79a47e8274bb042d8796c2fd609eb050d82fac15360c7b0e7d827ec120e17fb0f23aa013700b2781257da1624532281f8d402c3005f9f216e2c402e1625e3f2c0056802c9e042fd60c7b0583b7bc3800bbff90ffb939adaf71bff9860082124143a16e314c889e042fd60c7b0e7d827ec160e0a8744fc853a415d215810bce8297495f6f9f964fc875550bf20b4d1a138773414e209710b91827243ba6179305c985bb4183a50eb0ffd877ac3a360bdb0ebd87e44b7a217d90e868579569f185f984c19f13bf3f3a9f90444b27e413061d55446c6a7e6684ec9f9a8838303b13f364fd6bdc7c7e62d6e1d3704dbb5ee495f6299113c0a07e62fd60c7b0e7d827ec120e0a87417c8300410920a1d0b71827043c820835055098ef43aaa736b05a6963ac3dba155d0b9ea8be42dda09c90b14875c4a1d60b930b9168be66342681b0b4660be6684e63bcfe7cc7554bad61ded05768d09c6ba61f1304e082c8c2ee1b4f9842485fb42ff609eb042d85d6da5e184f98b6f82ab43b6db8f98f1aaf5e4141e08010fffa49e4162a17150f8a8549c2cae15f70fcf8297c12be0c010af3a6ce43d1a1d8d0b4fb79e4156e0c45453c82184116a6b2f0f25880fc3d9e09334ab8855ac17ca161518809cd3c2ac60a4704c885a44194616a30bf587ebc17d6bcd10f206f5e63ffecd7904478257db6721cfee6bcc200415c61fff693c82c542e2a1f150b4e8549c2cae15f70fcf8297c3e3aae790f468579c3b1a169f6f3c82add6cf20c45453c877f410c21e132500822d3bcf3ce7960689bc1cc4a5ae79d13cb89e39cf31d8d0b4fafd4581a1b679855b83114ef561e8d0ec6856342d3e8a790430822d4533e6b2f06259b5ac2f058a79e5a0bb624903e0c1ce93cc283d24f381b1040b789e689620800d13cc2b8c189635bf0b257f1e616d6176b0fb587f4c186616330e79853cc2a561e590b2c96205b7721e98d23ce52653f31c4798600821243a6217890f8b761e610021e590b2c92c8cb646d2290f8c9820c3c56092b0f4087f4c18660ac1062587e2c3e6a17d524a7826dc3c5a328975947dee63f7ab7b98422b5ee7be928588cbdcc2f4cf3d5e7b98ef4857a490f9c7b9ad7585face975fbb9c264a1623777317bd5c6c76ee610020ca1064c87cd439ba1e9cc5dcc5fac1235f3b98a718738cf4c65e80c9dcdd2ec4f01e3b9860082874152a1695062f8557c3d3eb5f1054f7b6e62d16158b0fe9824cc3c560b6b0ed59e06b2b730c010ada826d418424a78c2dcc2a9c17de17bf475ca3624141e96b90ea2aece5c3720b9b0bf5a7ae4cd41e1b985c485e2414e21e717bac827acfcca9eb98b7682bb50572eab90bc463ae6141ee6b90b0a875152d73087d44ec79ae7b5723101052385fac17d6bab9b1298205bb573bb39545c8205bd57316e30acd8766c13d61deb0a7d8211c3df60b4d0f898288c2f9982b984248287414e21e7104b88272410b60a5b0f2d827ac2fd60a1b064d876ec2df615870e7d8791ce9d60b4d22518277415a9a8b9b129853843dd60beb0ff5827ac2fd6081b0acd876ec2df617fb0ac38296c15f60b4d479c821f545b18f39e39c822252e720ad505e665ce6143a1e23333687f338e7308495ba8829c48155bb398fdaaace3b6739b31048b66ce6108a60bcf59ce6cc413cdab39c89c856f56672087d491c6cce618020849419c830443c22087d609c60ce77a72087d41ec6f4e618020a1d729c82a542d2a1cef062fb54e410fa0a9eea9cc5934b00216b4f29cc21f51272d93904ef9dfac3f7a08feec9cf78e42ddec9390ea28bac3927367631758624e617eeaaf1357585b8411cd91398553856fc2d4ebe38e09cc7c9c3aaa164d1ff06f8e617defa38ef1cc5934183a17fb0ffd8201c13d61deb0bf587bac29f616070f7d831ecc9fa5d6afd1cc3004143aadd941eca48e5b8720a950b4a82a7d6be216e10ef3648e6143a16e305a187d0c3fbe58eb0b26b2363b873ac390eb4a1f643bedac398424828741306e7d90bce8297417eeaaf10eaa8d09c183a2781053885fec3ff617eb04f5877ac39f609fb05838216c3af61f0705a6877341392) (ReplayFast.packedGroup 6 0x8010fc4826fd4a4aab71377d82bcc3de60c3304998742d1889d015bebe8205b202bd2c577f285b7dffca4e6b0edb7ff97ef72ce45063fa5ee4136defe58fdab5f95efca8fe5fbdcb6323efcb4e6b6b3885d9bafcb1eb705f3a6f94107e0bd30ea2b919418f2319171b266f962cc61fbd79626af962da69de4e5f2c5454e9758be5850e85b8c11fa1cfd0b179c2ec122da3e584df887fda0caed450fb56f796162e087d7e5867796137e14d30472887fc16d61f6b0fe9858cc39e60c4b0fe5828cc2a56a2e50eff85ffc29beaee5058b855a49e02d1e563b2820fba3cb154d6f72b6494bffa08610b70879dcf646c8c8ef72c305595ca086171726bb963d1a0b835b72855a4162db6e5c2c482c5de5cacae52ffeb59c4107e1d8d0e9fb03452ae21e775538824bb95cb08793c40824bbe5cb0861059a820fd9b12e2e5bddeb49c345cb17bf6172c21fc9e0280e574729eef554e27b236864879642cb250936072b639494820be70ef385b9c15cee2653a309406bb1cb15693120b5193d1cb22f13df696c8c3cb2165955389424d81ca4a4175a2b519381cbe7b90400603961002976569629e884f7da5b230f2c85964f10250936a32b9ee4948197658fffb4b142e5a8588e3b2c26fcf44216592d91ace93b6cb0c1d0bfd87fec13d61deb042d85dec110e155b0f83bb683c6cb0c0105f582e6cc4a6178905c4bd59469a217d10ad0879044322ef58fab2c3004d0520bc17bacb57c418a1a56584df879142a8a17970ecba05949e0288c96b7885bcc43fe16330ad5aa193a2cb09bf0a999ac04a4e5a1658b3997e8cf94581658f15824ac2a561d2b0fe9830cc2c661d330ed9825cc39e61fcb0b85859cc2a6608010fc487ffc137e61eb66a28242415e216f10a6487a043a5a166d0ee2acdc3c4cb3f416a3268996c7fa1eeae132c5a9ca88a0bef040b855353c099c65e352aa8649481ac65b47596bab98cb0879063cbd343e8cbd9250fdfb5196141e1d9f7232c5ee548cb1def05cfa11962c1e9864fc32c260c3a0e15872b3266197c0caee71040b6a196137e0c43052187bf42bfa43e2e832c26fc11ca4446f032c78d5214aafa50553bbe94102e087d0526b92c3df4bd72567926be97ca4ad3a505df82a9c3b6e1d61046b821f4137e08170fc2a80954b9221ff05b5b5bc43fa61cf3062585965674bcaa50f2c74e9610c208170553829344f0217eb05f5873ec13f6090705c3b3c94137e0bbf455285c5c10fa0b4d3d98830742ff61ffb06038281c13d61deb040d8286c10b6167b0bbd8556c3af61f07044d856eda14a09b70bda949cd66621737635282e14130a1f37045b8548d15623ae10e8a89efd2e71c6a584dfbe96443fe0b6b0fb587f4c2c661cf37c6c72a97a452fc78c552c26fcf6620c1d77e285fec3ff60c070ade827ac3bd6081b042d859ec2ef6155b0ebd87c1c1136d0a50bdaaccc4147e527304df8235c2f9e1f857d2c887fc16d61f6b0fe9858cc39e6152b553874297c4828bc0c852c7a343b1a27810bf582fac12361cfb04fd8241dd64a8f256792c21f50b118f25db92aeae49979b725cb92b5c96bd021db6cb92f1c94102e4a57051f71c96ecd60c0105a6828fcad6e09c126547ac96174e08a70463821f4bffa6ffd060eb0345366295710bfd87fec180e16c70f16827ac3bd6081b0e538211c2ab61d7b0f838226d1781e5258604a7f134a4b168b04c587f4c2c6617d36db876497024a160f063fa44943b3ed124c492c20041102c0250b9374497804a16dec892c78d5824a4063680270497cae20816c092c583c141ebc256112aa8943ede1e5f0eaf8579c11be0c9f0b6985ef42f728625265e82adb0c4b152d04dfb4315618a1d8d615885a7b544b96990b69b00942e4e0be70bdc821145d62a024d112e6d650b11c225858a82a7d804a14dede12c78d5884aa8257212ad095284a16c73a9e8231b684b1e773a9e82c5b284b16d37bdc790962bce753d055b7109618120c7f0b6982a9d504ad0252ffe8579b504b0c01050e82a542d2a406319bf740969f521fbd6bdc780963f6a9944d012e6d659ee1c0258f1aabf13004b1e7377a4874cc29d621fecfe2c52b50b71efc58516bcee35f8b16630b6985ef4141e09bf0fdf82efc10921fff4562bab15758ac6c555e285b25e58a15d6d5e2c21242dc61fff5362821b418da09a70ad38743c18be167f0abf8544c3a260969050ba06c4145a162d40e2a87143c7ef9c50adc8245418f2d4c50ea77e7162f72527344e282935ceb20bed3b269894b138b16850b22825143cde16af462cb3363438b094d4f6282fb3038b1e8d0ec682fb43c7e9ec58bfd87fec13d61deb0f7585dec110e1d7b0f839894da709a6c5f962951138d8b1fff0fdb85edde589bac58fff85fbde58a081ef562c7ffc15aef2c504eb62b1777720816f962c5b7dc58ad2c58ab4825a42ecde2c585f785ee5e98a16c70b3b87b1c18ee1f174662828b536621766c662dd2c50b11f4c58b538535d2989d4c58422a3363298b087f055382e7d718a0a2d7c62e6cc4102db8c58b0785efd0b120817516c8c405fcb271b305236c31771f20c4ee862c54b4ef5590c5ec3cb7d14e7467fc105ca85e55d6b2f4c8efa2d368c14860c430f7e858f47242f4c934c06dd1615c61fcb379d820abce8b0be70ff385d9c3c5a52cefda2c7ffdd68a1dbeeda2d5115f772eb458ab48205b568b0c010418830c5868a08d1042d8790413d60bc12a8370d16180208490418830c439a208d11e5f7b5162c660a333dde7351610021f890b58872c43d0214c90f8c980842ef20858c2a2c3004190a088505d082e63328bc14558a2a451417a6df8578a2c28558f71b1458b13853bd9c899145dfc28237c12cece44e0a2c2bdc121ede455fc28563bbc8b0bd36fc2a4ee4142abf48e722eb11417de86450b42821154c8a0bd36e22699169f520969344d61917af0a8a45060a82855bf0abf85047fb6414162d8a45ee22afe1411fe1e7749dc825a587b217eb054d82e6dc70a0b16ee22ddfacb5d617eb49dc6b1163f0a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xef60c53aec9d568eae274d93ac7ffc2cfea2b5047f789d618fe1fff6deabef54395a1fb6de3ac2e7dca29dc758fff8577c153e0bdf04ef82d5c3fbeb3b4da3ac26fcda9ee8752a22821fd776a1e354c3abeed4173ea514cc3ac227d7f69e8758fff8598d80ea1cef060f85c7c13cebbb540d8872b5d5a9c0758fffb7ed42dfebfb5d7dab9ed3bf6befb563da95113df6b544557dac55a416ce1d17058b8779d776a1e35515a79ed618fe087f63dae1624395abbb4fddaf1454d261bbb5e9da82f7c2dde09df0b9382f9c2ad2bdb542c46ced77b6aa514e9dae6cc5d67208c76d9c8285d7b6afb4542c46f6d6145a16df7c62a06c43c2dadb585f7826fc18fe9de505e99c1cd6e8af1b5060488bc5f68a99b5523287e1538c999b58b4287914137ea4794862829bbe36bd2c570da87ffd3732d724f0dac7515bd6a08173d10b1a955432d8e4ef5ac2614170aceb53b658205b9d6b081705379858c2fd62e810e5765ad6173e08d704dfb38d4817614d7405a82f4c2f7e0849695a87b243cce1f27595ac72b5b7a9d2b5e15a85dfc13bea2b58e56b9453856b0a1d0b71826fd816aead5410abeb54168617430fa187f7c10c2a33519448745cb7561eeb0fc2827ac2df615873a5485d8c3c8a1545055a82dbc175e84150458826c43f9a16bee05ac28b537a980b5c79a87c9c17be1fdf04ef820fdca2ad3d5796263cd618feb5355e9aa1cd42afe177f539ac5edc155ae514c39aeecd4145a93d4dd9ac2875d5aaa3350ace87e7418ee0969719a821350daaae55796a78cd62dc20916d19ae085578aa16770b708745b7a6b08490f648219c3cce1ec70556b71542dc214c6da9ac3115a7aa16a7050e85b8dd5aa087f728a87df411fa1cfd0b898245c2ad2154d609aab95573aa08790b179eef58d49c135843096eac17d617eb6352aa8642c5e4a4132f9738d6137e14d30b6982d9411ca0ae510ff82dac3ed608eb0fe9858cc12661cf30bf985d2c3d56152b05f982d2db86a09370ab3820fd8faa0a2d2375a8f94fa61dc358424826fd406a16c90feb858dc16ae1cad5e2a8218416ce15690b7087c5d762ac6a56b78879642cb2d0c904cb85e5d81ca65ab0ecba40d6134ae8c90b4b680d6137ef7d50f93b1f54145a16ad13ff822b5ce8a156905269417befab08490e56b1f543d9208670f33b6f538fabead56d6aaaf93f7ab1e350f56b6f5784cabc54cdeae4f559baa81b169ea831fc395a1f85376774f56188ac5d4c9eac26fddbaabdd56012aed64108a531adeeac79dc8dd60aad5ef27b756137e5acb13ff73756137ee5d50f96872b43fcef9d5058b79756137e5acb05f371756137e98d93a987e756188a98d8dcead51142f7e99d5842485b8d6daa086d0bbfb9455804a08ff050b82f4c2fda08070bf59e8853daac6a533f967b563f0a0b8504c285edc2d5e2e810f376db57f5aac02505f7831fc10fe0bd37a3261b56122efad5f28aaf1543fbddad58abf85dfdca29ead58fff8307c123e171f658a7cb5618ee9b8504dfb4595caaa0915043c831e55ec2162f0fa782ff5aaaa1dff446a856f4177a4f010e71878ac29861fd30f55873ac108636230fe28764c14da0c1d21d5872fb11ab09bf77a4bed24c602edb90f55826ac2b561fd30619858cc2be60c0b0aa582dac3fe61f4b057585bcd8eaa0b8504c2a2d542b5dc75584dfb1a952c2aad55668a856bde6aa0bb5524ca2d5794621d6ef9aac200415c609bf05ba85dd416821e81058c8788418b25cab262882a4d5e91ad558400859943aca1dd90fccbddc3aaab1663373cba553caab42ab0b3187ef4108ae9550bf5b4555c2aa162ef4aac260c17360c7b058385e25dcaa0b88e8aac7c6c14b65ba0f0aaf14c5f22aab450bf5875bc16360b9b1c2092dabdcab167d4adc6b9562d0a0c1504f2ae95418ee1d450b22831fc3aded1650fdebe45517c9ba5584dfb4594f77ac2550eff879142a8a1d6f0ad7a8594651281652780bf15384ab09bf0fdebf157f4b28be4de2ac21fdb8ab1fff518aa1154168a0a270f138315c39ee1f6f040fb1155284ab8c8e22ac55a43dcd84558fdf87ffdff2a0c9d054e82e9c3f4e17d70f0f853fd40aa16d37bdc855a43c2da0558aff82f4de28a98c8ffcac7ffc137ee7150a698734c15a616d30f3282d9411ca1ce50572887fc16d6176b0fb587f4c186616330ed9873cc2fe6150b0fe585eac2e160a330a95af6542c4e0927052bb2c54183dbd95aa22a3255cd2a0a0f674abba549e020aa7063f820043f12a1950b18878c412620ac77a329e7ac3c8a15450b8b82e5c2b2e7fed048487814abfa777d0be168656180208496172830448d568d1506188531bdd2b0b274c648237b9d2b0a150ab482c5cb5d617eb0a63b2f93cd2b0a310e6382a5c12ae09374d4a855a416cd9a95a780aca543c8a15450ea2a23243e2db295d98a9230554e27bbd3d918265c3cb21659686485e5d81ca1d9704d2901842d2d8c958f0a830556e2a989505188731c12aeb3152780aa9c4132e087905b366257912a0b2770648237b912b0c010424b025418220a110ab3a34542fa214c6e04af8095862a0c794f8a8235d4a299f15840087e2417c21fe10453960843b8db7158ae382a5dc192158ef38ac5ee42d4e0aa72a228535d3629bb15e8b29eef54ac99b15e58a8283c3b3edc14e58ac215c15ee14ef728a6cc563ffe15d7623c9e084126da3158426bb453862b1f670af38231c3ace15170f0bb9453da2b1fff06268585b9a2b0b855ca46345616361f1b04f585fac108eac64f28ac56fd4a2b0bef410a71456137e1fbd47827e456100209bf7d2cbed243a321f250f55826ac2b561fd30619858cc2be60c0b0aa5878ac16d60b8b0fa585bcdc4e2f615062c855056ee1f61584df857d4176aca14cb0ac20043f1209bf0aa0874443d0214c9295682484394a5cab062c72856100209bf05ba82d043d02db5904908255439ba0c58c10aeaf95b82a084d3a2677057202a16df0fc2b10551fca1515050a855a597ca17eb2d75976f5b689c415f5a2b4053082b) (ReplayFast.packedGroup 5 0x1f2d0556bea343f7a1e76fd46f6a3576ea0c7eed46c5b4d9ae99a8d8ecfbaa362d4eb28d040b72a3764ea16d370867ca362da6bb74d946c300410921fff04dfbc43429a616d30472887fc16d61f6b0fe9858cc39e60c4b0fe5828cc2a56eb0d0b20828c42d921cc7054b8575c3fae1637049b855a5a11a0a2d0e56a06c5b8e9d08ddb8682d5db8aa08616864b5bc4f10216590f2c8765cd126179704cbb039410f29034db86de884f102c7650b2c87964132e1e8d0ec6b039410f28f510bab7ac37861a0a0f40d8828b4a88a0c7f05538235c17de15bf517270c363ffed50d0e7f85bfc3b4e09d705878597c2cfe15df6dea828b514e9d50dbf9582a9c143ad90d0b2e82f5c17bef7d50eff7643611aec90d6e3a872b418fdc90de3ea87d7d78e9f10d846b8535c2f7e15bf40867843613be87755dbaac9d3021bd80d4cfa85a14141e54450ab482a9d081adc756012bf9d4145a0b9f05f7831fc17a6087f703287e14130a15e50ff2821e418f2dc0d0ee8af0357d6234d114c88a3442fd60b876db2b5c93781b76cb760677037181acc0d7606fafd43b1a09b6e606efd6515e98c0ddf588d344532217eb05c3b6d95ae4adeb10537610363c6a08450fc2b15d3b01b1e8d0553a97d42d0a0a0f2a22855a42a9a094d5afab0095fcea0a2d05cfa7fd42e3ef2f50f7767fd618fe0bd3050e85b8db7ea0bd16a3285d0c3b3a085d7c32827ac3f0a1eeb3129859dbb7ebcbf50fc2bafd62ceef2f504db72fd6147e0a1d0b71826fca4e699d570da8579410f2174304618767410baf86504c2827ac16de0adb0e9da15136beb09bf0e6fa0094a4e696b4d2fac7ffdddeac02567ba82c3c2a9a1df6ccfaea7d4141ebef4d4fac20043ffe17010b138749c3b4e17a77b7ab009576ea89255bba85b1b7deb08d767ba85efdddebaf75046b8583c17def6f5aa22855a4173e087f05538767d01ea0a0f5ddaaf6d5beea0c7f05e9ab3d5a5ea8af5851fbcbd6137e527377ba74bd77d6229911a68983f42fd609fb6e7aa13d5dab1dcf584df83024c4a69d98d67ae88943b1a0a3f5f588a64469a260fd0bf59894c13f684f5860e886442ff61ffb04f5877ac108e155b0ebd87c1dc1ea0c156852b5c93c1eb84650af287f9598c980f58f1ab7dd5aaea158eefbaef1d4145ad174f7bae00955b69af758526951139eeb1d9f6012bddd629ae9774dbbac2ab42dc2bc54cbbad51142f7ebb75427cab5d30eeb177f46ba8277b76eb1fff0622b0dd4134e090f062f859fc12fe177f04efb94543e5ac5150f9f70dd6177e0a0f2a2287ef4154eb4750516ab5d610febc74e6bae8f943d7d8d7584d382b5c2fde9574eabac78d5656995758fff87b5d4e6a167ee2bac287418fe0bd30e56ac5d412baef610b3baf1542b0e2581327e6c5d6173ea2b4e8bac7ffdbcea1e357f3a8575d02eb9b3105b37f9d6a88aa9d95dda779d6154e08d70b07b71d429ae0b9f0bdf831fc2dc61fff453a82c4c2dfe0bd30e56af15568ea16770ea2993f544ca)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8b8cec26c5ee5b31a1fdf0b3b872b5e51a17fef826c5ab4155ac04d0eef87f7c5d62bbb4e026f00942ffecb8cffc6c7ffc12fa095f04ff873fc2f72ea8d45c682f7c395adb84ebc6c5efc2c1e878d04ab828dde719878d8fffa6e3415fe0a5f79c666e362d4e087f65c66ae3616becb8d8bdcb6633171b17b94f467ce362f72160f0a6b85efdcb1a0bbf0600baa35db1a0c410f33821f57319ed8d8fffbd6342dfe165f5ac67d63610fed98cdac6c21f43ffedbd50aef796363ffe15a70f6b859fc2efed98cdcc6f6f543e4dd98dd0c68269c15ae090f0fcf8317c12fe0b7f7546821f5951a09ded0c6c283c3f7e0aa705dfbba343b3e9e8d843ebaa33dd1b08d705cfa6a342dbe1d9f528aa8ad4145a) (ReplayFast.packedGroup 2 0x1fff5b26875a42b8e0a970e7b82c3c111e168f65c66d9363f121fff4d26828c416920ac7064b8275c17ae0c3765c6669363bded78d05168583c2d4e1fff46268731c12ae15d70beb828dd589a1e350e56824dc2da617b97bba6b13616ae087d40ba631363ffeff8d72268590d971a0afef226c7ffc3b7eab8d7826b6134177e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 20 ||| neg 32 ||| pos 43 ||| neg 49 ||| neg 56 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 107 ||| pos 110 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 20 ||| neg 32 ||| pos 43 ||| neg 49 ||| neg 56 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 107 ||| pos 110) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 20 ||| neg 32 ||| pos 43 ||| neg 49 ||| neg 56 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 107 ||| pos 110)) (b8 : f 8 = false) (b20 : f 20 = true) (b32 : f 32 = true) (b43 : f 43 = false) (b49 : f 49 = true) (b56 : f 56 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = true) (b107 : f 107 = false) (b110 : f 110 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 41, 65, 86, 99, 113, 168, 193, 207, 214, 220] := by
    by_contra hno
    have : (pos 8 ||| neg 20 ||| neg 32 ||| pos 43 ||| neg 49 ||| neg 56 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 107 ||| pos 110).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 41 ||| 2 ^ 65 ||| 2 ^ 86 ||| 2 ^ 99 ||| 2 ^ 113 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 214 ||| 2 ^ 220).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h220 : (2 ^ 220 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h41, h65, h86, h99, h113, h168, h193, h207, h214, h220]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek
  · rw [show 220/2=110 by decide, show 220%2=0 by decide] at ek; simp [b110] at ek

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
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b110 : CertH5.Sinz.extAssign p w 110 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (110 : Nat) = CertH5.slot 45 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (45, false, false) (by decide)).mp ⟨i, (coord (q i) 45 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b20 b32 b43 b49 b56 b84 b96 b103 b107 b110


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 :=
  (Packed33Bank.R0.main Packed33Bank.L0Proof Packed33Bank.L1Proof)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
  (∀ z ∈ ([(31,true,true),(45,false,false),(31,false,true),(55,true,true),(19,true,false),(42,true,false),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(31,true,false),(45,false,false),(31,false,true),(55,true,true),(19,true,false),(42,true,false),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  (∀ z ∈ ([(42,false,true),(31,true,true),(45,false,false),(31,false,true),(55,true,true),(19,true,false),(42,true,false),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(42,false,false),(31,true,true),(45,false,false),(31,false,true),(55,true,true),(19,true,false),(42,true,false),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R0.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (42 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R1



namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 2348867587))) (.fork (leaf 4496351235) (.fork (leaf 1275158531) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9866092675)))) (.fork (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 9329238147))) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 13087334531)))))) (.fork (.fork (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 13087432835) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))) (.fork (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595))) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 37934023614467))))) (.fork (.fork (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))) (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347)))) (.fork (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 81923079708803))) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443)))) (.fork (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355))))) (.fork (.fork (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715)))) (.fork (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 109411004637315))) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 117877573070759544562450567)))))) (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 13745036271623)) (.fork (leaf 40133315338247) (.fork (leaf 40133852209159) (leaf 13745036271621)))) (.fork (.fork (leaf 40133315338245) (.fork (leaf 40133852209157) (leaf 40133852274697))) (.fork (leaf 79790579942186610048679940) (.fork (leaf 79791760605864921497911300) (leaf 79791760605869319544422404))))) (.fork (.fork (.fork (leaf 84122371432583) (.fork (leaf 110510650499207) (leaf 110511187370119))) (.fork (leaf 84122371432581) (.fork (leaf 110510650499205) (leaf 110511187370117)))) (.fork (.fork (leaf 110511187435657) (.fork (leaf 118480929112868742923075716) (leaf 118482109776547054372307076))) (.fork (leaf 118482109776551452418818180) (.fork (leaf 118482109776551452888604806) (leaf 118482109776551452888604804)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (.fork (leaf 111610833232003) (leaf 1155085))) (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 42332338626565))))) (.fork (.fork (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 42334217707533))) (.fork (leaf 42334217805837) (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676)))) (.fork (.fork (leaf 81000834017446539126980612) (.fork (leaf 81000834017453136398098442) (leaf 81000834017453136196747268))) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525)))))) (.fork (.fork (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 112711552868493) (.fork (leaf 95118293049477) (leaf 112710479093893)))) (.fork (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 119690002524450360552145028))) (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 17043571204103))))) (.fork (.fork (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799))) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 25840603750407)))) (.fork (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950))) (.fork (leaf 81605370723237347941498886) (.fork (leaf 81605370723245044522893318) (leaf 87420906365063))))))) (.fork (.fork (.fork (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999)))) (.fork (.fork (leaf 96217938911367) (.fork (leaf 113810124955783) (leaf 113811198697607))) (.fork (leaf 113811198828687) (.fork (leaf 120294539230241169366663302) (leaf 1187857))))) (.fork (.fork (.fork (leaf 9346855575561) (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140))) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 79724190736521)))) (.fork (.fork (leaf 97316511015053) (.fork (leaf 97316511015049) (leaf 114908697059465))) (.fork (leaf 97316510998665) (.fork (leaf 114908697043081) (leaf 120899075936032527735685256)))))) (.fork (.fork (.fork (.fork (leaf 120900256527653245146988680) (leaf 120900256599719085723467916)) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 85222151577731))) (.fork (leaf 85222285795459) (.fork (leaf 116008879808643) (leaf 1220629))))) (.fork (.fork (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357))) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))) (.fork (.fork (leaf 46732801187861) (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892))) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 99516339626117) (leaf 117108525670533)))) (.fork (.fork (leaf 117110136283269) (.fork (leaf 122108149311589196837830788) (leaf 122109329903209914249134212))) (.fork (leaf 122109330011296305306026116) (.fork (leaf 122109330011298504329281668) (leaf 1237015))))) (.fork (.fork (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 30238247673863))) (.fork (leaf 30238650327047) (.fork (leaf 84023517546404981246148614) (leaf 87421443301511)))) (.fork (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118208171532423)))))) (.fork (.fork (.fork (.fork (leaf 122712686017380005652349062) (leaf 1253401)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (leaf 84122774184073) (.fork (leaf 101715094462613) (leaf 119307280507029))))) (.fork (.fork (.fork (leaf 101715094462601) (.fork (leaf 119309428007063) (leaf 101715094446217))) (.fork (leaf 119307280490633) (.fork (leaf 119309428007061) (leaf 123318403314792081432674440)))) (.fork (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1946378251) (leaf 3959676955)) (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 6107127819)))) (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 12550627475))) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 18143888236557))) (.fork (leaf 51129505521691) (.fork (leaf 15944730714125) (leaf 33537051025429)))) (.fork (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837))) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)))))) (.fork (.fork (.fork (.fork (leaf 103914386186389) (leaf 103914386186381)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 18144022454295)))) (.fork (.fork (leaf 18144022454287) (.fork (leaf 52229017165851) (leaf 17044242358287))) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927))))) (.fork (.fork (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311)))) (.fork (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731))) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749209)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35736342749201) (leaf 35736342732825)) (.fork (leaf 35736342732817) (.fork (leaf 35736342700049) (leaf 123708011454623)))) (.fork (.fork (leaf 123708011454621) (.fork (leaf 123708011454617) (leaf 123708011454609))) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))))) (.fork (.fork (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 29140078338053)))) (.fork (.fork (leaf 55528894275589) (.fork (leaf 88253503491431971867082756) (leaf 88255274378863047984037892))) (.fork (leaf 88255274414891845003001860) (.fork (leaf 99517413499013) (leaf 125905692565637)))))) (.fork (.fork (.fork (.fork (leaf 125906229436549) (leaf 126945623549545180858433668)) (.fork (leaf 126945623585573977877397636) (.fork (leaf 30239724199943) (leaf 56628540203047)))) (.fork (.fork (leaf 56628003266567) (.fork (leaf 56628540137479) (leaf 88859811120685952419553314))) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 100617059360903))))) (.fork (.fork (.fork (leaf 127005338427527) (.fork (leaf 127005875298439) (leaf 127550160291364786691915910))) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))) (.fork (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 24741897609229))) (.fork (leaf 33538124898317) (.fork (leaf 59927477723179) (leaf 59926403964941))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59927477723149) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))) (.fork (.fork (leaf 90673421238059478307602444) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647))))) (.fork (.fork (.fork (leaf 25841409253391) (.fork (leaf 34637770743823) (leaf 61027123585067))) (.fork (leaf 61026049810447) (.fork (leaf 61027123585039) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))) (.fork (leaf 91277957943850287122137102) (.fork (leaf 131404458745999) (leaf 129966536164050399005032590)))))) (.fork (.fork (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 129968307114531869905174670)))) (.fork (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957))) (.fork (leaf 62126769446929) (.fork (leaf 106114751783085) (leaf 106114751783057))))) (.fork (.fork (.fork (leaf 106114751766673) (.fork (leaf 130572843752768134553338000) (leaf 92487031319405306755432466))) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 1482805) (.fork (leaf 33538661834773) (leaf 64324987412517))) (.fork (leaf 64325524299797) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452))) (.fork (leaf 65425170161715) (.fork (leaf 34638307581975) (leaf 65425170161687))))) (.fork (.fork (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 93696104730989123407757334) (.fork (leaf 135801968320663) (leaf 132384387839312852956790934))) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)))))) (.fork (.fork (.fork (.fork (leaf 132386453901671256282153110) (leaf 1515577)) (.fork (leaf 35737953558581) (.fork (leaf 35737953558553) (leaf 66524816023607)))) (.fork (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 66524816023577))) (.fork (leaf 106115288719541) (.fork (leaf 106115288719513) (leaf 136902151184567))))) (.fork (.fork (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 136902151184537))) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019)))) (.fork (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979))) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612))))) (.fork (.fork (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))))) (.fork (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313)))) (.fork (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 8657575999))) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905))))) (.fork (.fork (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137))) (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985)))) (.fork (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 17248559295)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433)))) (.fork (.fork (leaf 17248559289) (.fork (leaf 17248559281) (leaf 17248559265))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))))) (.fork (.fork (.fork (leaf 54430590853123) (.fork (leaf 54431396159491) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))) (.fork (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301))) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805)))))) (.fork (.fork (.fork (.fork (leaf 55530236715013) (leaf 97926681079912863791333380)) (.fork (leaf 97926681115943859833552900) (.fork (leaf 117111747322053) (leaf 125907840344261)))) (.fork (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (leaf 125907571875973) (.fork (leaf 125908377247941) (leaf 117111747289221))))) (.fork (.fork (.fork (leaf 125907840311429) (.fork (leaf 136617030286625992909299906) (leaf 136617030250594996665729156))) (.fork (leaf 136617030286623793684693124) (.fork (leaf 136617030286625992707948676) (leaf 1630279)))) (.fork (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56629748359175))) (.fork (leaf 98531217821735768159698950) (.fork (leaf 118211393167559) (leaf 127007486189767))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113812943986823) (leaf 127008023060679)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127008023109831)))) (.fork (.fork (leaf 118211393151111) (.fork (leaf 127007486173319) (leaf 127008023044231))) (.fork (leaf 1646665) (.fork (leaf 40136939708425) (leaf 57730333810761))))) (.fork (.fork (.fork (leaf 48933703852041) (.fork (leaf 57729796874249) (leaf 99135754527527676485877828))) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))))) (.fork (.fork (.fork (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498)) (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 51132458688581)))) (.fork (.fork (leaf 59928551710789) (.fork (leaf 59928551710733) (leaf 51132727140421))) (.fork (leaf 59929625501773) (.fork (leaf 59929625468997) (leaf 51132458639373))))) (.fork (.fork (.fork (leaf 59928551661581) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012))) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932)))) (.fork (.fork (leaf 114912724033677) (.fork (leaf 130306155323533) (leaf 130305886822541))) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177109791426989342860))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139035177109791426989293708) (leaf 1695823)) (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 61028197556239)))) (.fork (.fork (leaf 100949364644900102929465414) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358))) (.fork (leaf 100949364644900102929432590) (.fork (leaf 131405666967751) (leaf 114912858267791))))) (.fork (.fork (.fork (leaf 122609573945487) (.fork (leaf 131405666967695) (leaf 131406606491851))) (.fork (leaf 122609439694991) (.fork (leaf 131405532717199) (leaf 139639713815582235803861190)))) (.fork (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134))) (.fork (leaf 139639713815582235803828366) (.fork (leaf 1712209) (leaf 62127843434573)))))) (.fork (.fork (.fork (.fork (leaf 62127843434569) (leaf 62127843434513)) (.fork (leaf 62127843418185) (.fork (leaf 62127843418129) (leaf 62127843385361)))) (.fork (.fork (leaf 101553310987325458780586000) (.fork (leaf 123709085573325) (leaf 114912858316945))) (.fork (leaf 123709085573321) (.fork (leaf 123709085573265) (leaf 123709085556937))))) (.fork (.fork (.fork (leaf 114912724066449) (.fork (leaf 123709085556881) (leaf 123709085524113))) (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 1744981)))) (.fork (.fork (leaf 51133264076821) (.fork (leaf 48933972254741) (leaf 64327403610133))) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))))))) (.fork (.fork (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)) (.fork (leaf 134704470319253) (.fork (leaf 119311307415701) (leaf 134704470204565)))) (.fork (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628))) (.fork (leaf 141453323896930263274913940) (.fork (leaf 122609976631495) (leaf 135804653068499))))) (.fork (.fork (.fork (leaf 122609976631447) (.fork (leaf 118211661586583) (leaf 135804116164759))) (.fork (leaf 135804653068487) (.fork (leaf 122609976533143) (leaf 135804653068439)))) (.fork (.fork (leaf 135804116066455) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846))) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)))))) (.fork (.fork (.fork (.fork (leaf 1777753) (leaf 66526426865737)) (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526426767385)))) (.fork (.fork (leaf 103972048137830297584173128) (.fork (leaf 103971162662587912732344344) (leaf 103972048137830297584173080))) (.fork (leaf 123709622509781) (.fork (leaf 123709622509769) (leaf 136904298930391))))) (.fork (.fork (.fork (leaf 123709622509721) (.fork (leaf 123709622493385) (leaf 136904298930389))) (.fork (leaf 123709622493337) (.fork (leaf 136904298930377) (leaf 123709622395033)))) (.fork (.fork (leaf 136904298930329) (.fork (leaf 1794139) (leaf 67626206978075))) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 138003676356763)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003407855771) (leaf 138003407790235)) (.fork (leaf 68725718556749) (.fork (leaf 68725718556701) (leaf 68725718491165)))) (.fork (.fork (leaf 105181121531399715726983244) (.fork (leaf 105181121531399715726983196) (leaf 105181121531399715726917660))) (.fork (leaf 1826911) (.fork (leaf 69825364353055) (leaf 105785658228184424664186958))))) (.fork (.fork (.fork (leaf 105784551419033653416149022) (.fork (leaf 105785658228184424664186910) (leaf 123710025162959))) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862863)))) (.fork (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 140202699579599))) (.fork (leaf 140202699514015) (.fork (leaf 123710025179297) (leaf 141302345441489)))))) (.fork (.fork (.fork (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512)) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)))) (.fork (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226))) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851))))) (.fork (.fork (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323))) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035)))) (.fork (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491))) (.fork (leaf 7718330435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309330147) (leaf 15369789635)) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531)))) (.fork (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 15772442819))) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699))))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549)))) (.fork (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 64328209031237))) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)))))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523)))) (.fork (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197))) (.fork (leaf 134705544192165) (.fork (leaf 1892455) (leaf 61029942616163))))) (.fork (.fork (.fork (leaf 65427989127267) (.fork (leaf 57731273482279) (leaf 65428391780451))) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703)))) (.fork (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841))) (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 66528037642341))))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 66528037642313)) (.fork (leaf 108807751456828358694338600) (.fork (leaf 136904835915977) (leaf 136904835899593)))) (.fork (.fork (leaf 147498100659037338362216616) (.fork (leaf 147497805479605312215908520) (leaf 147498100659037338227769512))) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771)))))) (.fork (.fork (.fork (.fork (leaf 67627146567723) (leaf 138004616012003)) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 1941613)))) (.fork (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957))) (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349))))) (.fork (.fork (.fork (leaf 110016824868412175078228012) (.fork (leaf 139104127590605) (leaf 130307497500845))) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026732) (leaf 1957999)))) (.fork (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071))) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463))))))) (.fork (.fork (.fork (.fork (.fork (leaf 110621361574202983892762670) (leaf 140203773452495)) (.fork (leaf 140203773452463) (.fork (leaf 131407143362735) (leaf 140203773255855)))) (.fork (.fork (leaf 149311710749391465442230446) (.fork (leaf 1974385) (leaf 62129856946281))) (.fork (leaf 70926084202605) (.fork (leaf 70926084186193) (leaf 70926084153425))))) (.fork (.fork (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136))) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))) (.fork (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451)))))) (.fork (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109)))) (.fork (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013))) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300565))))) (.fork (.fork (.fork (leaf 68727329169461) (.fork (leaf 64328208916533) (leaf 112434676557187077582389332))) (.fork (leaf 112434676557187077582389300) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)))) (.fork (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461525)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139104664461493) (leaf 139104664330421)) (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785076) (leaf 151124878140404171691163828)))) (.fork (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271))) (.fork (leaf 69827109511223) (.fork (leaf 66528440279095) (leaf 69826975162423))))) (.fork (.fork (.fork (leaf 113039213253971786519593046) (.fork (leaf 113039213253971786519461942) (leaf 113038991888536552793096246))) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672215)))) (.fork (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055))) (.fork (leaf 136905775308983) (.fork (leaf 140204310323415) (leaf 140204310192311)))))) (.fork (.fork (.fork (.fork (leaf 151729562424653919393988790) (leaf 2039929)) (.fork (leaf 66528440393785) (.fork (leaf 66528440295481) (leaf 66528306077753)))) (.fork (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445145505848))) (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064))))) (.fork (.fork (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))) (.fork (.fork (leaf 8389615731) (.fork (leaf 8389615723) (leaf 8523833459))) (.fork (leaf 8523833451) (.fork (leaf 8255332459) (leaf 8255332443))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8255332411) (leaf 8255266907)) (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)))) (.fork (.fork (leaf 17114816731) (.fork (leaf 16846315755) (leaf 16846315739))) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 1252872095844639916863203786938))))) (.fork (.fork (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))) (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 68727732019261)))) (.fork (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805))) (.fork (leaf 139105067245757) (.fork (leaf 139105067180221) (leaf 153543024963568506460930236)))))) (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 69827243729007)) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455)))) (.fork (.fork (leaf 69827243663423) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967))) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578693311))))) (.fork (.fork (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041))) (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 141304358969537)))) (.fork (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201))) (.fork (leaf 141303956119745) (.fork (leaf 4210947) (leaf 4235779))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))) (.fork (leaf 4243717) (.fork (leaf 4227337) (leaf 4227341))))) (.fork (.fork (.fork (leaf 4243725) (.fork (leaf 4210959) (leaf 4260111))) (.fork (leaf 4292879) (.fork (leaf 4227345) (leaf 4260113)))) (.fork (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033))) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967)))))) (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))) (.fork (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357))))) (.fork (.fork (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4260127))) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983)))) (.fork (.fork (leaf 4260135) (.fork (leaf 4210987) (leaf 4292907))) (.fork (leaf 4309291) (.fork (leaf 4358443) (leaf 4227373))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 4358445)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911)))) (.fork (.fork (leaf 4358447) (.fork (leaf 4210995) (leaf 4243763))) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381))))) (.fork (.fork (.fork (leaf 4243765) (.fork (leaf 4210999) (leaf 4260151))) (.fork (leaf 4276535) (.fork (leaf 4227389) (leaf 4243773)))) (.fork (.fork (leaf 4211007) (.fork (leaf 4227393) (leaf 4260161))) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397)))))) (.fork (.fork (.fork (.fork (leaf 4243781) (leaf 4211015)) (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4211019))) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4342091))))) (.fork (.fork (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4342093))) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4342095)))) (.fork (.fork (leaf 4227409) (.fork (leaf 4292945) (leaf 4342097))) (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4227413)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 4227417)) (.fork (leaf 4260185) (.fork (leaf 4276569) (leaf 4342105)))) (.fork (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4211039))) (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811))))) (.fork (.fork (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))) (.fork (leaf 4227429) (.fork (leaf 4243813) (leaf 4211047)))) (.fork (.fork (leaf 4227433) (.fork (leaf 4227437) (leaf 4243821))) (.fork (leaf 4292973) (.fork (leaf 4211055) (leaf 4260207)))))) (.fork (.fork (.fork (.fork (leaf 4292975) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))) (.fork (.fork (leaf 4358513) (.fork (leaf 4227445) (leaf 4243829))) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449))))) (.fork (.fork (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753))) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))) (.fork (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523))) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4211071))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260223) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))) (.fork (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))))) (.fork (.fork (.fork (leaf 4596271) (.fork (leaf 4440453) (leaf 4473221))) (.fork (leaf 4407687) (.fork (leaf 4424073) (leaf 4473225)))) (.fork (.fork (leaf 4571529) (.fork (leaf 4424077) (leaf 4440461))) (.fork (leaf 4407695) (.fork (leaf 4424081) (leaf 4456849)))))) (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4473237)))) (.fork (.fork (leaf 4473239) (.fork (leaf 4424089) (leaf 4456857))) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))))) (.fork (.fork (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093)))) (.fork (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4522397))) (.fork (leaf 4538781) (.fork (leaf 4407711) (leaf 4456863)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489631) (leaf 4424101)) (.fork (leaf 4473253) (.fork (leaf 4407719) (leaf 4473255)))) (.fork (.fork (leaf 4407723) (.fork (leaf 4506027) (leaf 4424109))) (.fork (leaf 4440493) (.fork (leaf 4506029) (leaf 4407727))))) (.fork (.fork (.fork (leaf 4456879) (.fork (leaf 4506033) (leaf 4407731))) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735))) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4440509)))))) (.fork (.fork (.fork (.fork (leaf 4407743) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4440517))) (.fork (leaf 4473285) (.fork (leaf 4424137) (leaf 4473289))))) (.fork (.fork (.fork (leaf 4506057) (.fork (leaf 4587977) (leaf 4407755))) (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4424141)))) (.fork (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4506061))) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4489679))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4473299)) (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533)))) (.fork (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4456919))) (.fork (leaf 4473303) (.fork (leaf 4424161) (leaf 4456929))))) (.fork (.fork (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849))) (.fork (leaf 4407779) (.fork (leaf 4473315) (leaf 4555235)))) (.fork (.fork (leaf 4407783) (.fork (leaf 4424169) (leaf 4473321))) (.fork (leaf 4506089) (.fork (leaf 4440557) (leaf 4407791)))))) (.fork (.fork (.fork (.fork (leaf 4424181) (leaf 4440565)) (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4424185)))) (.fork (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4555257))) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))))) (.fork (.fork (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189))) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4555261)))) (.fork (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 9663807499))) (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 10201686040)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 286731) (leaf 11274616843)) (.fork (leaf 11275427880) (.fork (leaf 11678081070) (leaf 12080021515)))) (.fork (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1532043))) (.fork (leaf 1597451) (.fork (leaf 13422362635) (leaf 13422911560))))) (.fork (.fork (.fork (leaf 13691347020) (.fork (leaf 14228217940) (leaf 745483))) (.fork (leaf 1794059) (.fork (leaf 1794187) (leaf 15033171979)))) (.fork (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1925259))) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))))) (.fork (.fork (.fork (.fork (leaf 1990795) (leaf 16643981323)) (.fork (leaf 16644137080) (.fork (leaf 9663832080) (leaf 9866182672)))) (.fork (.fork (leaf 83572547584016) (.fork (leaf 10939924496) (leaf 92368640737296))) (.fork (leaf 94567664025616) (.fork (leaf 95667175669776) (leaf 98965710602256))))) (.fork (.fork (.fork (leaf 100065222246416) (.fork (leaf 9664159760) (leaf 12550537232))) (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 112159850332176)))) (.fork (.fork (leaf 116557896908816) (.fork (leaf 9664421904) (leaf 14698020880))) (.fork (leaf 123154966773776) (.fork (leaf 9664552976) (leaf 15771762704))))))) (.fork (.fork (.fork (.fork (.fork (leaf 9664618512) (leaf 16308633616)) (.fork (leaf 136349106503696) (.fork (leaf 10200743955) (leaf 10201751576)))) (.fork (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 11274616851))) (.fork (leaf 11275493416) (.fork (leaf 11677319187) (leaf 11678146606))))) (.fork (.fork (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12215017526))) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1532051)))) (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 13422362643))) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556)))))) (.fork (.fork (.fork (.fork (leaf 14227767315) (leaf 14228283476)) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1794195)))) (.fork (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563))) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))))) (.fork (.fork (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))) (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616)))) (.fork (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 94568200896536))) (.fork (leaf 95667712540696) (.fork (leaf 10201030680) (leaf 12550602776))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13087473688) (leaf 109961363914776)) (.fork (leaf 112160387203096) (.fork (leaf 116558433779736) (leaf 10201292824)))) (.fork (.fork (leaf 14698086424) (.fork (leaf 10201423896) (leaf 15771828248))) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616))))) (.fork (.fork (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11544059948))) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1335363)))))) (.fork (.fork (.fork (.fork (leaf 13423108168) (leaf 13691543628)) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 1335387)))) (.fork (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928))) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 1335411))))) (.fork (.fork (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688))) (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016)))) (.fork (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864))) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112161460944936) (leaf 116559507521576)) (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 123156577386536)))) (.fork (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 11275231272))) (.fork (leaf 16308830248) (.fork (leaf 136350717116456) (leaf 95669054717996))))) (.fork (.fork (.fork (leaf 12550766636) (.fork (leaf 13087637548) (leaf 109962706092076))) (.fork (leaf 112161729380396) (.fork (leaf 11543470124) (leaf 14698250284)))) (.fork (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 16308863020))) (.fork (leaf 136350985551916) (.fork (leaf 98967723868206) (leaf 12550783022)))))) (.fork (.fork (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 109962840309806) (.fork (leaf 116559910174766) (leaf 11677687854)))) (.fork (.fork (leaf 14698266670) (.fork (leaf 123156980039726) (leaf 11677818926))) (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 100067638165556))))) (.fork (.fork (.fork (leaf 12080078900) (.fork (leaf 12080144436) (leaf 109963242962996))) (.fork (leaf 12080341044) (.fork (leaf 123157382692916) (leaf 12080472116)))) (.fork (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 16308928564))) (.fork (leaf 136351522422836) (.fork (leaf 109963377180726) (leaf 112162400469046)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214558774) (leaf 14698332214)) (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 15772074038)))) (.fork (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923))) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))))) (.fork (.fork (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907))) (.fork (leaf 13691740236) (.fork (leaf 14227767355) (leaf 14228611156)))) (.fork (.fork (leaf 1531995) (.fork (leaf 15033172027) (leaf 15033917536))) (.fork (leaf 1925179) (.fork (leaf 1925307) (leaf 1990715)))))) (.fork (.fork (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772))) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 745539))))) (.fork (.fork (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))) (.fork (leaf 15033172035) (.fork (leaf 876611) (leaf 1597547)))) (.fork (.fork (leaf 1925315) (.fork (leaf 1990723) (leaf 1597555))) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112163608428616) (leaf 116561655005256)) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 123158724870216)))) (.fork (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952))) (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 116561923440716))))) (.fork (.fork (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 123158993305676))) (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 16309125196)))) (.fork (.fork (leaf 136353133035596) (.fork (leaf 14227824724) (leaf 14698578004))) (.fork (leaf 123159530176596) (.fork (leaf 14227955796) (leaf 15772319828)))))) (.fork (.fork (.fork (.fork (leaf 14228021332) (leaf 16309190740)) (.fork (leaf 136353669906516) (.fork (leaf 15033172059) (leaf 15034179680)))) (.fork (.fork (leaf 1925211) (.fork (leaf 1925339) (leaf 1990747))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16643981403))))) (.fork (.fork (.fork (leaf 16644792440) (.fork (leaf 15033262176) (leaf 15033327712))) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbd49fe4c5f6415b12fc98400823c439e20a81052a852842d6923c993a48770c5b930ad304258292c3c961ff30b058742c2db6165b056d8c3224d930bc9060c87fa4125132c985698252c2e961ff30e858316c3eb61ddb1864c528c41931d5305a98744c6e9314b30b1949d262aba084b1938855743c9636890e85826f415b60b529ca4c2f2415a61ea904d4857943d4a16330f3188d42749308010b3085584150122498aae82b4c2fe60a0b0a8587fcc2c161d0b062d87d6c13b61c9b13c4c2d4c2fba2b8984de8798c471314a31ec4c5f0c2c652d898f638271c14761e3b047d82d9c3e4e3ec11b00859726d13155d05698212c14961e4b0ff98582c3a16171b0b6d8596c15b617dd0a5182d4c2f8637098f31858ca4e13160b044d4ec261496160b05d54cc263fe6160b0b8d85b6c2cb620609284c757412fa27f09484cfdc43f9d31098400831843cc20a809704c58643c9a1d610aa4826d46413164b1104c242c2ad53c098aae831b4136a166b0ab587fcc1216171b0e6d8bfc62fba1d6305a949fc63afa1fb29df8c75742c460b8d0481879e27be31d5d058a8c7c42c460b8d0481859e263e30c010eae85b4c117a34f10f998b5c4164a08d50f6c8590417421fb89a78c788c171a09ad04794a3c62e220a809878c21643f321f249fb8c320c2e5d2f718f52857926ee31e350ed649dc63c9a1d6114388bec41369237185bc8755a7ae31e4d1cb84b5c62da617b30406495c62e3617dc9cb8cd0844a42372110b8c5a2c3b161ff30e8585c6c2db6095b10304c9c62fba22718ff985c6a78e31ea50b194b1c6294634719a688536a48e3096305a94e1c62f2a17dc9438c58643ac21e4d05584fec66f620a4a97d8c25ac6f63160b04c549ec6676208da9dd8c7fcc3eb52bb18ff9852aa67630c0b040d48ec62da6152312704b6c615861fb29ad8c31ec167614a704ae4a6c618023f311bc0825742a761f270a53824ec16f61e3b059d827ec18f60a6905f88590411c208710ad0857227e630c0115988238415c238310b204acc62f9236311160879742b9217270a53828ec167608fb063d8f8c611520ae904384d8c62f922a311d18c974411512a318be4857a43dd208710ae4821ec4863153b05bd4e0c6127628318a9d8de0260631d5d0bfe82ff411e52fd18600879742e4e14a7051d82cec2ff60c7b05f485a8414e125d1847d8e7461476172704ae4c7462f921de9058a8bb46128e095d0f9d8729a75a31eb51568c596c2c16096a9168c267417d13cd18bee8550c3d4534d18b058596a49a317271520822a251a31e9d0f994c3463abe0a510a574fd46137e0a5105d74dd4610a20c5105574ed461382153895a8c54ec2c8e0b1491a8c250c2b653d518be485b4c2f760c7b051d82cec11f60b670a53822a43e66159d0f2e4e94610ca1f329528c30043aba1c950b4a8757c12ba37e10bfa4e1463d8216409428c7dcc3e6530519fc885f2240a3153b04534fe462e4e14a70e53828ec16761f3b047d831ec128e08a90638827a4162939919b008257253231d5d0b538559c7d2308bd046985ff439a52691851d87c1a75231d5d0b698298c3a660b33042b82bdc18fe1def0ed785c3c14121e25047c824145622153b0ac34ac462f92087b0e7d89c0418e12d11840082f24150209290f90820641561211184008728429420c849b08c7f0c2baa175904dc4a8462e4e0a3b0a9348846393a32e09e08c85043dae1c9d0ba68797270231d95057a4a046113a15729808c2b4c5e8230a10f514bf865e8216329bf0cc684138d27e18a48824a277c30c0b0b15826e267c308bd04ec82ce42afa15389af0c226c2c1609da9cf0c5f242da608fb0bfd82d9c77412ee18e9287fc414d20a5d18d0827ea65c31d151b008317459c30b671a70c28ec2e4d24e18ed985b0a71c31e9d061182e3261c30ad30b6987b0c2f860b8d0b1987a7411661f3299b0c557415a617f318b0894826ac3155d05698252c684231618ff985e0c3f0625809730c757410fa1e7d0e694e9863d4a09b89530cbd042d462ca10eb287b6c2bb60c0b0485858ac17963a409030cbd044d413fa18aae85f7417aa35410f8d4ee8611521f3319d0c562418ca0be89ed0c200468020bc89ad0c582c141525a18400829846c8129a184ba821d263431e3b0f93486863c7609869f50c28ec5d430c3b0b204da863e3a1ce89350c557415a62ca10fc188284418216329650c557415a61ca30b5185e0c61430af30b19482862aba0ad30fc18d7026e43080105e48c884150208d1053082ac44d820a190494494862aba0ad30bf98282c2a161ff30b058742c18b609db0e4d8af0264430bc904b08ab044d8209289a10c557415a6094b0ea585d2c3fe6160b0e858316c11361ddb15e0cbd042c660af3106085a8c6b831dc30bee49706133a08a89ce0c2f24145e15cf049448706393a1e5c9f60c5f243c320919045449b0610321cd105584ab0614320b110b5848b062af60b7b051d854ec16ce08a71460cd8043cb930c18ef1822f241830af304a187a8a5e831cf30be185a8a4e83080104da872d414c20a8105ea8202c6a830c0b0535495062b921dc905c48c5061812164090a0c553412b93e4184b0821541369364184b082a024c830c0b052d4e90615b209b89520c28ec11f532418bee82a0478831c9b1620c742c2a1534418aa1853d248830a3b0a9d830ec16f620418b208fe06171215c897c0c550c2fb937818fb38d8045b013b818600824ec16f616410ec4857225b0308a704ae4d60614760c3a92c0c316c394539818412829142bc931818600824ec16f615c90ee487624750308090b204aa062af21eb89940c2b4c3af220810be2858cc187216d91440c7a94610317c305dc482062e860a25049c4bc0639f60a711380c58c411513b0184548ac063fa216409980c557417721eb90ee182b642fba1d43049c4a4063af20c389880c57b4133e097f0ebf8d806600216d29300c300412760a870ac3859043df208090b024d0061502092905058582c3a95300184f9877cc3e65) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17db0ad9858ca6dab088f1eaa49b563d0e0987051d878ec11f60b6705238fb044cf124d585e485b6c3bb61ff30e85856ac2e9626949baac5a941251275585698258c156615631cca877c27aab080105e48557415a62f950f808304414220997041485f74479236a90b8d8226c3a921ff30b0582e2c3eb609db05a9858cc12c615630ef84be56179e379584008557415a60a810bf9889243fe617830fc18316c2945399585e482e2c2f161ff306058252c3b56269584948ea562d4a15e4954ac7d0c1299329584258556c3a921cf10a7885b8a492b165514324e2561792165b04ad8582c3a160a4b0ec589c563a9216a90b584ac5610023361054048c562aba0b5d0bae87d7411ba14dd14e2828bc4e9222490aa4875244bca080105e485404391229e50f548af9416a61f5b046d8536c3fe60c0b0b0585b6c2fb60bab1ca44af962aba1e6304de8be94440a36650ea94979610020c1705404a7961002150104448b4927dcb0c3b049d828ec2a7617270fb38a30265cb0bc90aae82b4c4e9215490ea4823c45a4a16a50eb48522446ca09bd04a18cc9416a636a91cec48d9644ca1e6317d28754c6cca17c30a518316c3fe61ecb05158eaa26ccb0ad30b1982a4c3db63265860585d6a44cb080105a988e9415b608c10e858849250cb0b2d17828589c54823ec097d2c7d6c29b61ff30b0585b6c2cb632a891d2c2d4c3f7a08db060585a6a4b4b1d5d0b2a8cb8410ba17270453828ec2a761527055387d1c3f5a08bd0bfe856d2594b1d0b04ad4d2963ffe167f05a6828fa514b0bc90569830a42d4a09d11d54858ca4e4b1fff0b8b873343d2d33258aae826f43a863bf89692c2f245c5209289292c29342a86292584da8ab443d4521258f25875227c4b0c0b0a754b896109a21291568826d2744b09350fd64a896124a0a689912c7ae413721fc30ee84b09617161f5b1e5482d4a704b30251f5c8d2a2604b0ad30be1882846bc216329be2c28ac2e3620a10edc4af163fe60c5a99e2c7d6c15b61ff30e858252c3c9634c49ce2c302c10d529c5840082f24110209710ab8828a42c521d77047b8a4e2658b1ff304a589b22798b32c916e48d3164d921d489262c200429821f410ea48fec42d613f458aae876f42b7a274585a98d1c43d452b45840082f2415a62e0913b8826d43ad20c110b35879ac12d6156b0ff98302c2c16090b04d58222c13160bab0b2d8592c39b616b10b5187a8c3a921d530b54831cc2e821d91041c857942d8a1f050b5c856926b0b1d530efe87d6c3fe61e9a98c2c758c16a627b105e64ba16180237810a9d824ec2c821f910b3885eec18f60a3b059d82d9c294e39909842c29c42ce216311e944bc166f020b2d0a9d8249a760b0c310b204ac16127616409982c7224152523058400855743baa14a10bee855242e3631058ff98212a420b16f1057885b8a5c0b172104dc4d8162aba17dd1050857f4137132058a54824a2440b1ea50be18528c18b61e5b0ff98242c129617ab1364857925ff30ad305598289477f30b53056c87d6c3fe615ca9efcc29a43f761e3b04fd497e62ac616329cfcc28ec2f7529f98fff8206c2a361d1d0be64bbe618a20a690406877ec16761dc6997cc5b4c11f616fb051d87cec39ce14e71b008c3e63f661f32907cc29a411513f7985698252c2e961ff30e858316c3eb61ddb0a5182d4c2f860ab30b194e5e62946347105a94c5e6115221798b20873ec5cf3153b049d4d9e654f217c8933ccd80416293a7985498754a54f308fb0bfd822a478f3099d0b1882fa268f315650ff489b242a960c0b0e45858ac3ba22a809bdcc222c1196082b0bd4828e4132123b985e485a942cca092904d4856ca73730bc90adc826e43ed21dd09f5cc557415a61d5305a9827f43a2615b90515858ac3fe60c0b1fec87b6c6e9128b9856985fcc14161ff30b0587d6c7fb209db10644ace62aba0ad30ad1823dc16a63a490fad8e4e63fe617f2949cc8f24129131398aae8f0e439fa1d530fad82b6c3fe61d0b04a58792c68713c3999648b724687326c90aa4490e62c661d130ab94a0e616d215e4981cc2a04111209289fecc557418b61f5b0a518ef6639fa1d5295ecc557415a621d90a51873f413861d531cecc58cc3eb631d98ff985b6a43b30ad3062d8596c3fe6160b0b6d8536c2c661d130ea94f3663ad21db8966cc23c4125134d984008557415a61e6304de876f4177a0b631b2c8e92440b228590540852842d6a166b04b5855ac3fe6160b048585b6c2cb61cdb1a2c4d96615a617f3050587fcc2c160c5b0fad8276c68b314a3122cc754c70b30c730b194a16610020a01124c4816615a621990ff98252c2db626c90b198552414961e4b0b058742c2cb60adb0a51831cc3aa5219985698212c18b61f5b0aa48528c3aa626c9063985d2c593316330e858776a49330ad31ff48d8647a321ff30b358316c3eb609b50b5a8528c3aa6084d1d744f4661792094b063589b2412520b690af282eac2c16096b14144d86615a60c1904788752410960a4b0ff98582c2db60bab0b2d858cc2bca09730a514ffa617921f6516f487aa42b521d4905608312c18160b0a96f4c2b4c6ed214a30f518213459d21ff30b3587d6c2d6a1d531d74c31cc17aa163305358302c3db52ce98569831ac2f360823063982f543aa616b511048736a6ed30801062d8296c2cb61ff306058582c2b96082b0f558292c2db216250ea485d042c712e69840082f242aba0ad30bee85c6c11361c9b0ff98582c3a16084b0ad587eac2cd6155b0fad8752c2a160b5313648e9242a921d4917e4824a416d208890af282a0415660bf90b7885b8a6d531ea50be18d2a275533081058985d626553155d15c482b4a79531d6305b1877c26953155d0edc828ac2c561ff306058316c3eb61f1b0a518eca616a62b2984de85f7266530a510bdd859c27a530c5104544b4a63d4a17c30a51876e418b61ff30515484a63f86084d0b514b8a62aba0ad304a58752c2e961ff30b058742c18b61f5b044d8776c4f11282984da85ad4109a) (ReplayFast.packedGroup 6 0x15e30bf18e50a6e871d5d0a918764c4f0608bd0af182a9c39a60a3b0ad38560a72872a430a9d8229c3ece28d1052e4b90e6b4209da9b21c302c105526438b4585ac274872bc504a54a90e3aba16d3061382c9c2d4e16cd045e87ff42b5a0a9d0f9982d9c5f070a3b0b938c80a4f071d5d0b698264c3b2623838f99822f43ece35838a9d85a9a4b071d5d051e82f8c5d0608d304c98d20a5d070c010f338259c14761e3b061d8261c2c82160918014d20e18021d5d0b698734c5cc2167d1a81859042c121d050f438561c1476153b05b385b9c61f135038b69830ec12760a3b0a9d8739c3ece30f89701c761c5805360385e087414740715e314684a80e2d9a15ac9901c727414b922038aa68313a780717871601c2e4c17093403993e85f3c43fa099317fe4c00e10b21d049001c22242a913ffd983e87a8a5ffb1d5d1bc0825742a7617270b538559c147608d30a698279c17c608bd054e8c0c243fb16d31bc08257451fa153b0b9387c9c17c61567051d878ec5cc20b6705738c3e251fb16d31bc0825742a76172714c8828ec2bc60b670f994cdf613ee17f10ee48d9f443421d7a92bec27b42dda0c0e94bec28ac2db628810b194f9f62a761f670f994d9f618021d5d0a4c85a642c09327d8600875743932169905c982e1450621786943eca0c42d4d307d8569873cc61413fbd851d82f1c131937bd915687cca4f7b088905404eef6136a32090ea44cef62baa0a8091dec93b418f53dbd8a918271c2f4e323c92dec31442fe939bd9bc0876d42a761f4690dec85b418dd3ebd8b69823ec2df60a3b0f9d8311c2e4e14e7058a879742a4a24bd854e87cca717b1ff30b0585b6c2cb61633179ec5d0c3d45373d8ee489cf6486237809d9ec7ffc18b60a5b0ff98302c3ad616cb0415853ac2a360c750b7a82bd47022159505ca8547417322080991ec5b0c17e9223d8b6d824e43fe61fca9a1ecba742c81243d860085f24187608fb101ec5904172208a897eec30042c7609870b2082f043b82160491eec53642a6a1fa096eec204c6bbb14c30fd9497762f921cfb04038c77645a208a890eec30042f9216710bdd87eec18f60a3b0f1d82cec187608fb0bfd82d9c13f614a70b208d80476ba08a905d28262478f13b5d85f88ad762da60a690b2e85c9451a12d5d8fde82a6c2d361ff3060585b6c14b623889f2ecbc342ab92e5d84f087f3a6cbb1eed0576830fa74bb164d0eab4a97617920a19040c824a278bb0ad30a598258c3d460c3f0f268275a60bb1c9f041f87b5c3c9a37209bcec5f246302153b0e7d8229c3ece08a91b008d676133a1e5c92cec58bc2a5e0a17059788a72433b157b051d8761a5d3b17c9061d824ec1476153b0bdd8bc02453b0c010be485f3c763a1d7105b8878dc396e14b70e4e82d1411da22c104e44ec76180215f704e787b3c168a08ed0e4e85e2445823ee504e48e1442b913e1d8476872742f12261d916085722743b281d04004a8761002155d0569828ac2e3617dd10508210c503b2e050edc4c0762aba0ad30bc187e0c294537ed85a68227a4fdb0a2f10b64efb6100215490ea48cc1476d93ded9d6887a8a5bdb084b0ea44d7b629da1d550eda4e7b62eda17d50fd68549c3a4e0a3b0f1d85c9c2ece28c09576c30042b8222ed8b20830ec147616bb05f0493b6167614a69c76c7ffc2cb6095b0b058742c12d61deb15b649db62bfa39b89db6c841415012b6d8b5a8253266db0c0105b387d9c1476153b0bdd824ec2ce2316d8fc88590242db372d0b0c85594795a0c171c364e9b615a637c50ff987d6c16a614b31c124d1b612ba2ce10f994e1b62aba26c904a58752c2e961ff30b058742c18b61f5b044d8776c3aa60b531cd685d74655139ad8aae82b4c555a17830a59858cc3a260bcf0bee4eab62d3a08a89556c528c179e20a09156c28ec16cd3cad8400855742e321f19040b8740468f226c90fe18ef842a95372d8400855745a5a1e010e80853743dba36d49696c557415a639cd1ee68a0b46d9a1f83042185d7439ba14a319ba8316c2cb61ff30b058292c2a921d4904788ead2505b080105e483044142209970b0085404462a36d50ee18b1c47d713dcd8aae82b4c2f060c171b664e7361002155d048082c0411ba16dd1eaa4db3610020bc911e4855243a92284d0478853c42d521ea9118a8cdd43b8628b905408228429420b211ac28744c749a254d0ff9828ac429a15b892a6c2b4c3eb60b530a598ca52429b0ad30ae585b6c15b2264d8ba1858ca749b3fd90a5187fcc14b60a2b0605856e42d960b9912c64a13610020ad311fa8ac346d1a24d51102858cc496a1e6313aa85d04118221b512c6c572c2e360ad9105088636127214a31746c99041055368d840082f242aba166517fc8fde457b2365904948a7943ad2148905408530446ca2f0d981285f7429462bc50b8d4ac3615a63325170687acc2fb23fc90ae587fcc2d561f5b0b1282fe416a52e0d85e48557415a624d518fa87fcc129615cb051585c6c3fb60929056c85f74414216a50eb485da42e860bb90b19827f42ae523f5973a8ebd449aa31f50ff98ead41286237498fac2b4c2b561f5b0af282d4c3d4a37489d7ac20042aba0ad30f5988dd43fe6155b0fad82d4c17f209bd0b718c0942de23375145c8fae456eb0b2105404cdd6666a379491bac2f242aba0ad304a585b6c756a09290b1982d743ad236a8973ac20041792155d1eda8fde4125208890eb4852245a5237b50ff985fcc756a0a8105ae8530465c937b5856987d6c7fb21d5305a982acc6cc93db5856989354440a1633125a8798c756a21b58ff9856ac7fb215e50b528b492756b0bc904a5828ac2e360929105085a9479b124b585a987d6c11b614db0ff98302c2c16094b0bed82eac477215e4999ac20042aba0ad30e8082c04586a17830fc182f4c29460c5b0b2d87fcc2c160b5b05258536c2a9233050ea94b0d61002155d0bee88f242e361f1b0aa487fcc181608a10e4482c843eb6162b0bad8a20474f12dd5856982d4c3eb608db0ff98302c2db6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ff30f8585a2c109614b119a98292264770bc90aae8252c2996152b0a5585c6c2f3616db0e7c85f7460fa1685196d852c46bb633db8ad485aa42bca3b0905244d76e17920ad30ec8824a411161ce90605829cc14b6163304118250c294532db85e487a2c1316158b06058582c1216178b0b6587aac2d360a4b0bd5856642a920a490af287aa43be216250ee68573412861fbc94adc20041802155d05698a46c535616410f208d66c76d617210e44855641562168b0ec587fcc3a16152b0a5585c6c2db6095b0e7c85f7460fa168510608e1642d45359b85e488a6c391233b30ff985a2c109616b10558829243ea216a9194dcd1cc1251229b840082f24150217f304058282c3c161ff306058582c1216168b0ad5872ac13b6172b0b588c1f439f215e50642856a44065291b860085f2444361e410b20824ec2a761cfb0454852a45555221b840082f2475d62deb0a448722415023da10bf98282c3fe6160b0b45856ac13b616b1183e856a42bc92deb85e48cecc3fe6168b05c58212c2d6215490524829b42d521df09d75c20042aba3b6b0e5085c842ab20ab10b458262c4e461ff30b0585c6c12d617dd0ade82ad276d708010aae82a042fe6080b050587fcc1816160b062d8272c13b60b59183e85bf42d45266b8bbc82c544daa0c47051d830ec11f61c870b20822a43df217990b04858127f5717c90bbc82c544daa0a471b3e878143c7617e30b3d82c1c3a121fa90a9c4a6ae18760a3b062385c9c162a2353053785de4395d2aab9a89821b46f0122ab8400855746a5616b10f8882a04515717f305058542c3fe6160b0e858316c13b61c9b183e8f342465709470f9d8729c46a5352b8aae85a2c4e461ff30aa1895c242570c010b768e0c473a616409315c5f244f960b15136a8311c3c8e0a3b059d823ec18f608a9152985f242aae367d0fd4859c24f97097914658dfca57970c010be4875742da614990b4c827dc13da337d0454823ec2df60a3b0f9d87a1c2e4e14e70f02879742bc624bc9665c20042fe633b3049082a0251970c170447874dc3a5e09cf16d9828bc179e15cf0a478529472962d4b8afb8b7cc13da39d29ca5c31242c8a288b0f208200415a61d570497823e4159e368b14c5824842cb232b30f108321467661cf90ff9874ac165615ab06058582c2c561d4b04ed8a2044d92307d0b19828942bc9298b840082a042ec23e8b8bf987fcc2e15368b8aae8598474923c531a998542c296a1e590e85896cc39363a529445c30042f921641061d824ec3a760a3b0a9d82cec180e1e870b93873ec2d0e2353045487be43f9e14a90ab08598474923c531ed085fcc116a1fe90a4487fcc10961e490fb885814120a0be30eab823e418b137f38600887cc291e1641049d854ec3eda378096f9c30042bee09ed1c188523c2c8131f384a5824a243e70c0104c0879042b9e0c170447874dc3a5e09cf16d9828bc179e14a51879859147ee530f39ce9883ce13da15f69fb9ce74c10da1ced12b9830ba76e7237305ab85de42ead23738fbc823e43e5d2d7384ab87de417ed25738400885cc64e63fb31ad9485ce10021c890a4482a047b4217f3060c8dd4a64e733b30ff98212c7ba634738aa58752c1816160b0e5582cac7b653fb38bf98282c3fe6160b04258752c687133b38a95852ac7b671cf906424b6ce4b261d569ad9c5964150125b3856985fcc14161ff30b05856ac18b61d4b04ed89b2460fa39529959c52ac59661ff30ad54b2ce17920ad30e5582aac1816160b0aa587b6c3c5626c9183e85794184a0a250494858cc3da228809a99c2004150217f304058282c3c161ff306058582c121615ab0e558752c13b6172b13648c1f439f215e5064283094406714891ed04ff4e42a6080097e9c7fcc2fe6152b0a5582a0439f21c8906424f74e129215490e7887fa4738139d38be48de0412ba153b0b9387c9c150e0a3b0f1d87be411f609fb17ee822a42c120a689269c5f244aa608a9047d828ec2e4e2f538fb6825726ea71ff30e788b7b276a71ff304488990a66a716a90ec848d4e2dda095c9ea9c5a0c3d0608bc9aa9c2f8c117925538fb68d48a72a715e50a51828947b1121538bf98a87415012e538be6820b439661d1c9d29c750c2fb92a5392498755a64a71d0b1129c726c2fb93c538e9b8305c2aba3793044185c0c2bee092f1fc9c5f7478823a489bc9c57dc2ac21661060b8755c291e0a2f12498ac544b271f790b674e64e15a6171b044d87fcc2c160c5b04ed8bd044c9a30109549c557415a617830fc182a8a592716f10fca8eef249270b1506238791c14760b3b121e831ec2ce137138425889c47d453b13840087ffc3e221f410ba08747418593513840082f242aba161915f187fcc2d160b8b0425859ac18b628710b58826d43d6a1f210fa08f6843ad20ad10b24855243be20ae50bca85a8c15fa3fa095f1c2f242aba17f304a585c6c2db60929183e8d38c13161d8b13918582c3a16096b04ad826d43d6a16a31e71c56f415fa17dc9a71c2004179228710b5887d443ad20a810fa085d04136a32090b244ad8e10020bc90b8d8226c39361ff30b058742c2d16084b0ea58542c54ba0929055885ac43ad21f51054085d042c9215f69a31c7e54150124639cb88848c7d4528638aa6820fa60c70ab10b5889b0411a217111ed049e8e17920ad31ab0824a44d82168b0ec589c8c3fe61d0b0ba185b6c12b62fe09f51c5574110617030bee49a8e1002171b0e4d87fcc3a16168b0a8582ac42d6208d114784a28e3e861c910b58858e46c861e8a9b91c7d44125127238b458762c3fe61d0b0b6d8256c7ff92d238af187eca6a4734030be78f08a724731d90b354a48e2a9a1d5e9891c2b44156121238b8d8226c39361ff30b058742c2d161d4b0a858dc82784725830600875742da62dc30a4c872642d323c030a9d8229c3ece0a5d1701828ec3d0e3a030f024b70e180216d312618799c12ce1567051d878ec2a760c3b05b3827ec130e08a70b20829742c12360305344930e2da60b4d1ba18234c29a6) (ReplayFast.packedGroup 6 0x31ae9c37c20043eb614db0e6d87fcc2c16090b1c5749ebe10020c5b0b2d8256c3fe6160b0e8585fcc1296096b0ec58fcba635f16331af085f727d5f0ad3062d8596c3fe6160b0b6d8536c48e216329e57c59043d12093105f4492be16620be89c57c5fcc1296098b0ab58fcbe150225a1152e87ad43e420ab09597c7d6c661214da9197c9a442f753d2f97308244c5321352f9967830046a9e09d91ec78c33c569e0a3b05538b33c3a7215390be088f3a445f17c91bc0854ec16f615c90f7485ba4605f1e5d058a8ff3e394e1f3b04a34df3e142a25ce93e7c791c16760c7a95e7c5cbc2a8a1ece91e7c75743f6a3f8f043e822f24b9f09151b0082d9c11ce0a3b059d855ec3a0e15070ee48ab3e13b23d8e9967c2c1c3c761f271ace4b33e18021d5d0fcc830847f1e08bc9867c5f243e8e08c70a9d82cec114e177b1ea74ad3e2f92157b0b938f53e3d922d4f8f74879726a9f39d104834953e179e0b2f0be48fa3c74620c010eae8594417e22b8f1dc7828ec120e0aa704ec854e43f320c21045e89e3c4b1e3f8f8eae876d43ffa1fb493c7ca0c43e8d3b8f8f7d829a2571f0b070f1d87c9c12b93d8f98c7830025b1f28b911244d63e73a20c3a92c7c7f3c7ae21d5694c7c5e442ce1318f8ee087f042a713e8f86008c23c2c8217910b3885eec14763c8e9147c23e4159d3c8f8be4823ec487a08a90b3882fc47bf1308f8be4830ec12760a3b0a9d85eec39f616710428822a2461f0c831cb84f43e11f21d569687c2f2415a60ac5052f85bcc2bc9310f86298934c4c560b7915078af2c5a953a0f9a6887a8a541f0c490b0c874bc501d3c0f840082f242fe6094b1c07cdc8c1501280f84e7859142b9e1d37060b8afda6fef1f470a9d8229c46a52bf7844788b9c2cca1d650a5282a94394a31b717b382f3c18020bc90be4828bc291e2c2704978aa5c4eee1e410b88859042d62093b0b45854ec3fe61cfb04a58c8141151277785e48557415a635b70e448fe5c16ba3c770ff98252c2a5614ab0b6d824a439f21633044887a142e8616b1047e89c8a78ef0bc9056985a2c15961fcb0b5882e641122092905a585d2c12161d0b05e58776c2db2163316dbc5d0c147135b7840082a047b423b530bf94c6de180236e71af388adc3ac229ab0fe7859042dda39d2915bc2f3c584e0c0105e485f24145e2a971c9b879042c82093b14d5854ec39f608a90a54824a43a96160b044d8fa8c5555393784008557415a633d7054085fcc10160a0b0a8587fcc1816160b0e8585a2c18b61c8b04ed8726c156216330be88a59c7d4616a310608570c2fb933d785e485f242aba1d5d0e448fe5c2efa2b570ff98252c2a5614ab0494873e429521e8504548544c39fa08fd047d873ec2d460a3b0a9d8e2543cce16a70436822f417c608d295abc2f2415a61f0b0b4582e2c109608eb0b5882ac42a920a490a6885aa412521d910ef882d2c2e9615cd04e68242c3a16176b0eed831d42c660b430a7a4fe5e17923e970ff985a2c109616b1052485aa41252154b0ea58302c2c161cab0bad82cac4d2d3e978a95852ac16b626978e7c8224c3d092a97840082f242aba0ad30b828a85c47ce17210aac82ac42d161e8b04c58762c3fe60c0b0b058742c1296171b0b6d85f6c1496095b049485f742c660a4910608250c13520abd0ad94a85e10020c0105e485f243c821641049d854ec39f608a90a54824a412961ff30b458212c2d6233e78ba08292247cf155d11fd853f476d535e786008ed1c3ab939e7840082f24558216a9054087224149136e7860085f24169e1d6f1335856ba45cf31670517824bc71cd34e78b588224460c538e785e78fd9c48c629669073c276c60f93f678f268a59a5ecf1d6114b34dd9e2aba0ad30e5e85af4154617c30fe1858cc18ea09b31a204e59e14e61ce894b3c523c684d31678569828bc291e092f161382f3c514e1d610f308c42418c217f304058282c3c161ff306058582c121615ab04cd8316c13961cab0bad8276c2e56307d0e7c857946d4e3b6b0f5185a8c150a1eb31c2c4da9e2aba0ad3125382a1411fa08930541831cc397a0aa29253c557429fa0b589453c30045e8e2ec70b20879046b362127121382244184a16b11e93c5a2c2b161ff3048585b6c2f56307d0af24849e1002155d1db5855642e420ab10b4589c8c3fe61d4312b84b09e3c9a3427909587f3a484f080105e48557415a6359b0a7e88fec39121721055885a2c3fe6094b0a65854ac29560b5b0494873e439d2168505398224a5d8f17c9061d824ec1476153b0b93873ec46a608a90fe7852a43c9a291b1f518e0c410da2b6297a3c30043aba35471da3c52641532169904c082a3c7f561c8e9aa3c30042f92377b1a23879042c82093b14d58e0c42a763ea30f26821b439f608a90a548ad8a688f080105e48557415a639fb0a7e88fec39121721164382ac42d161e8b04c58562c3fe60c0b0b058242c2a5614ab05ad85b6c3d560a4b0bd5873e460fa0a490af28a81c2d092c8785e482b4c2c9a0c4d0f918ffec3fe6094b0a65854ac29561d1b05ad873e42d0a3c070a5887a2c1316158b06058582c12161eab052585eac149215e51503c7aa42c4a1ed304494f01e17920ad30fff8801c12521ce9053987c72400f33db05e44ffee17921f0b0b45856ac296215e50ad48764247f70801054082d6410160c0b04e54e7ee1002359b0b26831343e4622fb054085fcc3fe6168b0ad58a1ea45f70bc90e448cecc3fe61f0b0b458212c2b560a490af287aa478f5377b84008300452b61e4d0b2683134535616410f2089aec5fa60bc90f8585a2c109615ab060d8a1ec391215490524891ec78f71d910a5887d446535247b8fff873c412d9287b840082f241502080b05058782c1816160b04858722c39561d4b04ed85cac60fa1cf90af283214291217d10494856a4296126bb84008557415a6353b054085fcc10160a0b0ff98302c2c1615ab0acd8316c139609db05ac8c1f416ba16fd0af28528c3d6608c29a9dc200417921c890aac85c846476)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x63211c18854ec3cf60b7b061382c9c9b424ba1040785b34d3414ba1860085f246e7a7aa1043485604295e1e250b8453686180209810e47827dc3a4a1e250b848dcf2d3430c010b699ea843bee0b250e9287ccc7aa21e93054e829c4531e0bad0ad085902f543373d2d50c57246b62281ea550c2c94a54172a18e61822f2a54316d31e7f93804a0417ca1851d97286187608fb1d805328614120aed1b9e552862db609db0ff98582c2cd60a0b1d2487ad2e1434bc10b51542862de63eaf0f515028610020bc9049c828e4102216d8bb90c8e7c162a24930f23820c416764600b590ce4e42cd54b218b938d604f841532198d082b9ac64339d105b350c86181e14ed0b0757486aa42155cb690df08412b94d218aae8cf7caa431f03058185f728a4337bf0b1b5e48616ce1f670a73828ec2a761f3b0bdd824ec2df6221eaf10c78c414e217bb063d828ec16760b670a538d804e0416a218b6c878e29443080119e28552458be0af113de5f0862e4e14a7051d82cec11f60c7b110f5908666521f2ea210c2f142bc9782185e485994154a09a525605c0862da650218f9987a742cb940218f4e8788c3b195fc18b9287ecadf830c010eae8726415320a8f0f18829c4465e0c78b5e0c31442ce14bc18aae82b4ccb8216330b6d8276c3fe6160b0fad8226c4cde1d52b2e0c557415a609c3063985f7467fe1d52b8e0c28742b6551c18a95822ac175666c0bf60c2b4c145616db0b1985f0c3d4a1db8b360c2f244d9215e50a5285a9495830af90494853c4100962c18aae82b4c4fda7b4105ae82d8c9a022e2905a987f0c4d921f5b0a6d87fcc2c1616db05d58596c2c6614a30f528cc942bca34a90fe2827445a497b418fff8c094d0820b530ea9972042ec61ff30b8587d2c2b5609eb048d8566c18b616a30a5192504552a4380a4a0c20042aba0ad30fff87e341186091d0be2991042c661edb04ed8776c1816160b0e8585bac1136174b0bee89b243dfa24d51e9f8e2fc29e209210f24591063d4a1d130af28b8a44d916841856987d6c11b614db3a4087fcc1816160b04a585b6c3b360bab0b2d89b242c6616a30a5187a943f1a15e50be28230a870308010aae82b4c4fda76810b1987b6c13b615db06058582c12161c8b0b158226c179617dd056c827f47d721e211cdc5da063d4a33df0e8982c4c3e36089b17148302c2c1626c90b158772c4d7e3a40ae40c2b4c2e3616db159f5d2061792155d056987ffc3eb614db0ff98582c291615cb051585c6c2db61fdb0af58596c2fba16330b518528c3d4a1d1304a687d0c2ae60ad91be28e87411d21dd0ae80c2d4c423e0804a680c2b4c3ffe0b6305a987d6c29b61ff30b0585b6c2bd6165b0b198bd042f86094d0aa18528a9c0314a7350082cec18624601863d829c2f4031c9d05b687972d40317270a53828ec16760c7b0538859c42c62243cb600cd6c42ce14c018aff8551447fd540196ae82b4ac8031d430aa18fd42f003167110ee85eec3b120c31051d82aec47b94001851d85c9c2cb92fff860087e4418a2343c9dffc55143aa52bff94be82b4a67ff3bb10b8d48ffe2aba0ad30bc187e0c2bfe17bf049f85bcc190617631cbc4bbfe1802373d1bc0854ec770216810ee08877279ff17c905b387d9c29ce0a3b0a9d87cec2f76093b0b7d829c459de27009dbfc2f2415a61ec5057c48dfe2ac60a049ebfc258c10592d7f85e4879a45071257f8fff8da8272ff155d0f258b7243a161cfd056d8754a6cff1fff05ba8747274ff155d05698212c14961e4b0ff98582c3a16171b0b2d82b6c5a7e1d529fdfcd6c472bd2fbf8a9082a026f7f080105e4825c42ae21e4899dfc750c2c7123bf84258792c3fe61d0b18df82b6c4bbd29bf9721858ca637f155d056985c6c2db62bde9b5fc2c4c507d26bf8400855742fba1f1b06058272c3ab217590a908ccd2717f080105e482a042ec20c110b08821342a19273f85b18a47a767f09d5044e4acfe67be1632999fc797469c208fa9e9fcd0fc10012d3f86398744c565214a29c9fc557415a614b30f31899bc29452e3f84e782d143d9d263f85b685db4187d2a3f8b6982d9c13ce319e9e1fcb6045cf2279e9a1fc23c42f5209410ea44a0fe2aba0ad30ea585d2c2c161d0b044d8776c57bf37090bee4cf7e2aba0b530ea982d8c3a2617dc92efc2c4c3aa539df8e4e8597253bf16d30b2387d9c433e0b14976fc7ccc18ca0b14936fc2b4c1296174b0ff98742c18b61f5b0eed891642d4538df974f82b4a51bf0ad30f5982acc4e893f5f8569859cc12e61d531a3885a8a56bf25c10f2e4cd7e2f9225d1045487e9463a2302e92afcff3c3cb9395f9b2f8300252bf0ad3051585b6c57dd3e5f8b6d858ca5cbf1f43112f4d97e14e2167104188c5b254bf16db192fcaf142d45225f8f518ba3414712c5f85e487d6c678a1ff30a788c7ca60bf1ff30b4582ac27f3f0a0304914be7e1862316c9bcfc788c3e65279f8600829c4531e08310b2048e7e3f4a0a31058a89f3c14e1259f8af28754c2ce615a498cfc23cc3e65219f859287cca7d3f0b3112ee4ba7e18b61f5b0f51852cc16a52a9f862d87a8a653f16a511f748a7e3d460b530ea9831cc6e91249f84fd829a2713f16d30b928c27e497a0a5c904fc7dc42fe2168f0aa28e47a4e3f0c0104768e0c42c820bf11b9e4f47e2a6a08d90e9887e824a3f1e25058a4e47e2ec6291f85a983014423f08db0605822aa5c3f0c0105d0856842cf13a1f8b0587acc175615e4910fc30042f920a710b38820c41462203c940fc300414e216710ad0877042c8137ef8aa28558c104a1ff895f7c58cc67df17c31d3048fbe15a61cd1040c87ae41456162b0ff98302c3e16168b062d87b6c39621ea317a0858cc2e860b430ec84b3be1802174d0538859c418620b910b20483be2ea21cb09fb7c30042b921dc90f448ea0276df17c90b748572416f63d6f8a9d8b5be114e0a5c9ab7c2f2418b60a5b0ff98302c1296082b0494822445201266f8e7e85f7274df155d05698754c16a60c730e7e8f174137a) (ReplayFast.packedGroup 6 0xc010eae877242af61d7b05bd828ec3c76153b061d82a9c29761f870b2385904117a0b15187882882d493155d056985f742b7a1dbd0f518596c2c1614db04a9831cc1525544984008557415a6170b0fd58316c2ab61f5b05b087a8c2d461d210e5a856f414aa0b430b718254c18e61cfd2dc4d91c42c656b899eb890dc49b12748931c4c57dc87131d450b975f6262aba09b51e7187ad29b130bc90b7982b9413ca307d0f8785b6c13b61ddb2a50875843fe6160b0e85993c42d16084b050585d2c4e2a2d10a344c5f74f51309c30b1956a261002155d04da87ad47c821f410bee85ac415fa1d8b165285a8ae91361090f8799226c1e20961384487fcc12962a5d3f845c2262cd60c5b1c6f8f904e1417f098aae82b4c2e367d0904da825ac2ad6160b04858596c39b616a30ea982d4c18e61cfd18df5f4261002155d1fa287d042fba16b104c58762c2c161d0b04b58256c3d6a0afd0b515842610020bc90aae82b4c2c321d61327889ebc3d4616a325f8980243fe617f304d585c6c2db62be3054087f24901215bd118285f743d6a09c304b5858cc2b4a3a1ea404c20044ee20b2117045802610020bc90b458212c2cd65ef1055885ac43a921eb50fb487c842d523da0a5f8c5574cbe209b50f5a856f415fa2305317888aac3fe61fab052a597c62cd6096b0ab587fcc2c16090b0bf98af8c1316164b1cf385ac2bde30bc90f8585a2c109615ab0b3585ac43a9215e504da820e42d5208f50ec858bc61002155d0bf985c6c150217dd0e44856f45c1164f19262826d42cd6096b0ff98582c57c6098b1560583c62aba0ad31c3789ebc16a61ea30b51852cc137a4bc0a3b8c7d6c29b61ff30b0585c6c2db6165b31b8d18c42d4543718be48757415da47313f3887cf416de5971045487e94896159718600823ec39f60a3b0a9d855ec12762540bf38d19c4291e66713a18854ec114e359cb338ce8c42f914671860085f2491620c0928389dcc4115208fb0e7d828ec2a76157b049d85724291e46b0b238c55742db609db0ff98582c18b6089b1e68541c6180217c90eae9eac4115208fb0a7d873ec15f616fb051d878ec2a760b3b0f9d855ec188e0887049d8541c29ce15c9058a95ac4d3621c99054c821e4291a1fb8b4d8c30043aba16d30b208b87c174215a1052187ee43db20b251bcf55ac618020a8f2358c2e242c817ab1a25882a3ce862153b0403856242d3a0c010ae482fa42af615311f505d2c6e862153b045399cc2896315890ae482dec2a763e9ea458c5f243b92157b05bd828ec2a7608fb3798c229cce6208a8bb98c5f243bd23b6eb398c267414b947318ff89ecc63b920b7b0a9d92cc6114e3202b998c30043aba15230b20822f42df21d8332988299429b21f84b298c23643f4217b90a81564c618021d5d0e96854b43afa6e31053485f0413ea1cd4b718c5b4c176609250b09558c62fba09c30b51518c62aba0ad305e18570c2c6620c10bee548c62f9274311d18508c67f7a1726be18c73142e5d5c318faa854b2d8631d5d341885b4ae8630c01049d82dec2b921dc90f448c502d0631fa304318234ae06308d30a69831f4122540318b6985a4c3ae61cd90b3c53f46a0c21632bbe8c5f243f521dc904ae8814416f55bd1a2a88245417ca081532688733c3e1e0baf0fef82314b9a241d10428859c43f760c7b0f1d82cec13f614a704ae85b2414d141d1bb68853245d3a41611cfc8d9e2eda317c916c0854ec12761e7b05bd9754418020a7114c7859042e1215a10f645734615da2d810a9d824ec6b624160b268c73143bee080f04fb99c449ea148d18eae85b4c3e661e9d151f8308c3c4633e0b7a8c20842fe94f51aba88ba7482c157518be485eec18f60a3b059d823ec294e08a90be48d9e43dd2165cbea8c29d413195d518bdd831ec14760b3b047d8529c56bd45518eae85b4ceca248510fd18218c2e1e17ff05f9827b45b0208d32728c54ec2acd76518be4875743a7a0b3d0eff8743c17e609ed16c0854ec12760b7b0ae487724503e50110bdd831ec14760b3b047d8529c5a9e08a8a428c5f24f9227e913bc88203c3fbe175f05f998644cd217791a6c882fcc6c021f0f053f82d9c3ece0aed051d854ec6e7a17bb0abd824ec503e15c8a6c8d16443e1e0a7f057693f828b2361911bc0854ec12760b7b3d50857daa3231e3b124f5864639da09ed0b075fa462f921ccf0b27827dc17e60aed3348cde046e7a153b0ff882dec6b6225d10ae4829c415d208a8be48c30043d9a78613f8882604399e09f705f9827b46f02373d0a9d940443cf6170911178af2afe2342110f87877dc101e0bf32e8899c4610a216713d88c31ec167614a717a952c462a6a16230ac654c4618020c310f188ab3c2c815d11860085f2482220b1506238791c14760b3b061d823ec18f608a905388a63c560141118be49184413d21de90538831ec167614a70b2e518462f92308f0454823ec147617bb20b0548463eda0b930bd6508462f9240110fef82fcc13da378117688dcf42a760b1505bd857242dd23a312808c5f243f526c00a008def84175e0bf304f693f866f02373d0a9d824ec16f65aa0bdf0c30042f9259e11b0082d9c3ece14e7051d854ec3e7617bb049d85bec14e2167114c782144760159e1bf70821442ce20c7b059d8529c11da095cbf70c30042f9216d32730827b4d6c27f6105388a63ce9c21f33317082c54f9420c46b170c5f242da609e90fb9822a4800208faba70c5f2416ce14e7051d87cec188e16fb058a827a4115150e18b699e48474a27720bfb0c5f242da617bb063d828ec167608fb05b38791c5dbe08a8b5b0c5f243aba16d30a91878ccdcc22e9d20b085eec147608fb0e6382f1c3f4e08a9053a88e7c133a16310ec68fe7c131941618600829c4531e3b04b730c59d484c14e618be48de046e7a222f0a9d822a4611e0b7b047d85724a4c30a3b0bdd8a07a84c317c91fa8859c460a217bb051d823ecc8c308a904ce85972f0c30a1530308733c175e1fdf25505418616861ea2b030c7db46f02)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14cd3854826fac80b155d056982bf4138616333d9495284f3f150058aae91fe4137e15430fa185f7439361d0b0a858e92480f147f98aae85334e5f21ff3062d85a8cb3f264010bee8c0943936176f0e8592c842a16095d1d249e7e615da1f0eacfcc5f242ce217bb0fdd831ec14761e3b059d823ec16ce09fb04e38529c101a165d04ae826742c5a4af995ae822a2e5f3155d0bf985c6c749217dd0ea196f42d9f3155d0459995e4f1f209431fc99fee2f1f308010aae82b4c3d460c5b052d8596c3fe60c0b0b0585fcc2e3614eb0b4d825ac749217dd0f8782bb49fc214cd04df87654396a1d210540825043a821ef50e5987ef2caf34fb90b519e5e618b61ff30bf9925e674921f0f057685d349fc141798400919e42e6a1d2104ea82a0418ea0941057a519e610021cb505a082a0412421e210a90877f42926587905dc8b32c190a16d92050878e43bf21f750ad9561e617921ca50a52824a42db260798548878e280f3174d2de85fee62e860b432e5496f429f731dc322a485dbaaf7308010aae82b4c2de6563905ae8a2e4ec721ed3146f8e37c3fe6094b0ae5828ac13561d6b05758746cb5720afd0e7e8754c11b614db0e6d8302c2c16090b04358596c2ad61ea30e5a82d0c16820a54ad5cc20041792155d056985a8c14b6165b0f2d8302c2c16090b044585b2c1056086b0a75825ac29b617ab0ea982d4c3dfa09fd0b89852cc2ac61cb30e5a82d0414aa0a8105cc87884f272433910409028415223754a19cc2f2415b215b90ad287f2429d216910586831d42de9793985e487ffc2bca0bb920509b8e42dea0c750586855a429396e3985e4872a42d21763990ec9c282ac73155d05699f564ceb21ed31faf908e4e47317dd25e08c97c2e3542398400855747e8a603904de82d4c3eb61cdb23b887fcc12160c6b0ab5872d43a420bd4b01cc20042aba0ad30f518d96418b60a5b0b2d8796c3fe60c0b0b058242c29161ecb0ae5828ac18d61d6b057585c6c10561eab0a758546c12d614db0bd593484396a1d5305a98748418e60a73058982ef415020bd50bac82504b1b264d90f7a821d43a1a5cd914af8a2945a4a0c25056c57366179216d90ae88cefc3f921624b26cc2f243ffe0ba90a8e5636617921fff0af28863415b236113bac8743410ea1ef5055485472eeb30bc904b485742ceb3155d0569858cc71be1ff30b8d8c6fc2fba0b531a3888302fab3155d0b6d8276c3fe6160b062d87d6c11363b290f515656639ca0ae50f3282d9487124aa90aa2879143aae08010aae9ca643d460c5b052d8596c3fe60c0b0b058522c3f16094b0a658572c14560c6b0eb58746c2e361fdb0465820ac29d6151b0b4d8756c12d614db22548280412820b410aa08750412721cb5056c9c6642fba1fbd0f318294c637e4d990ab99f66617860bd4aecccb604486215c8a6ccc2f243ffe4999049485ea4123a0af50506831d29333171d05ea5c6661792155d056987ffc16ba09d50f7e8d8142d12095305e885b8c39661ed30bd487c749f91729984008557415a61e43378c82d042b7a6b290b35879ac12d61ff306058582c2e3616db04358596c2fba0a550b5182d0cf5116f198569918642a860b43248c954642d460c5b052d8596c3fe60c0b0b0585b6c3ab614db0b1985b8c3a260952aa8cc557415a60afd04e1872d472461632a48cc557415a664710bee858cc2e361ff3062d8556c3eb616a30b71983a28c337069240c91dc42b860bc3390cc557415a644190bee87c6c11360c0b0b0585d6c13b60a9329b4510662aba094304de8d99412a54819840085f242aba0ad30ba6903a416ba094304de8750cc9d244a90e5a82804f9d216330f6d8576c1816090b0e458272c2c561f9b05e585d6410460ad90f9c87ae4644a17510b34829c42f761fbb063d828ec3c760b3b047d8241c160e14a704548523c6ea2095d05768743c3bee09d90e9282ce2f9d30ad306398254c3eb61ff3063582f52c9d30ad30b35855ac3fe6090b0b6d8736c2c6660e986398254a81d3155d056998da4396a166b0ab587fcc1216171b0b6d8736c2fba1cfd04e194da66e920952b1b4c20042aba1ed50e9082bf42fba171b0f8d8226c3fe60c0b0b0587f2c2cd6159b2a248272c2c561f9b0ee58276c12821d410bac911a473260ad90f5c85d4414e217bb063d828ec16760bc705b38529c12ba0aed0b878743c61c14469856985b6410460c390f698230ae0d308010aae82b4c2d460c5b052d8596c3fe60c0b0b05831ac3ad60aeb0b8d85b6c3ab6096b0a6d821d489521cb505009a6a4f35217dd0f7e8254c8b5314b30b715e6a62aba0b5d05ea5a6a62aba0ad304ea85f74128609bd0b198254c14e61d0d0afb85d4415da082f0a6682574477a0a70a554c733c3bfe17ff051b87c3c15da6ca8ae54c5334137d6ca98ba68bbfc9942151f052282fba89536b290e67828dc3e1e48a985769eca2e1531f430ba691542c15315c305e196e22fe5308010b518316c3fe617f3057582a043c42150cbd94c5d34b6534e0104ae5aca610020bc90aae82b4c3ffe15450f22951243fe617f304a58532c2b960a2b0eb582bac3a36171b0f4d82d6c2db60a810b108748412421e210a90872d4132a69c90b5182ee414b6165b0b6c8302c2c16178b0b65821ac2a3617db0a6d857c4cb92159933e482d743b2a15bd0ede8254cef921633048e829ccdf9337b927e4c73a4125177c9856987b4c152567c985e48557415a61fff0bee829543bfa0a530e89858cc168615b30f0e879d41252150d1b5059726b3920a5505cc8b97ab39349c90aae5a726a39215f6a4e4c56f42f7a225ea8e4c2f242aba0ad305769a9242efa0b5d0ee1873f4138615c30b6c858cc18ea257f0459824a4295254c90a5982d0c12a60a551ce28236aa9931ea3052d8596c1816160b0b65820ac10d614eb0a6d82e6414aa095316db878742cc616f50e88854bc96920c370ba68ea42969363490504995242f5d63498be4877242af60a3b047d822a4291e77313ca4595263eae45498ba697882f293) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1632b2dadac943f7a57b918df8294c3cc61ce50f3282d949b321572bf5adf564ceb15eb584ed858cadd6b155d0569940d4170617830fc18210c169e1eff0bae873742ba60bd30aff8728c2de60c5b052d8596c12b61ff306058582c3a1617f30a458252c3d960a2b0a95852ac18d60b5b0ead825ac29b61d8b369a93004c66a3a4912d08543c915217d6b19ac26d4ba6a79050beb574d6d26a0800b69ac20043dde1cf92c1a826d43d6a5c35289a9a4d654ba27af0fa085ac2a26b08010beb85d34f46a66352b1a87c84394215b8ab1ac5d64737166358f2285294f8697a358eb7978842a4a77210452876942c3e1e453e1ac844417a95c3584008575415021f950b718254c16a61e450549560d64b4217d70ba69c0d69c0239dea81ac557415a65cc50b9785bccb54a45653c6a85b6c13b615db0ff98582c12161f0b056587f2c2cd6159b062d8556c3eb60a0b044d82f2c2d463a4912d09fb542fba7d5904de8791412a60c73220c5fb561002155d056982d74a1aa0afd0e7e872d43aa6095305a087914296616e3054082e64b58a1621397287a4429527b650a4785d344b3978d58aae9f85416ba551529aa9fd52a1ab15453eaa8a2e44b417f558aae82b4c96aa1cfd04e1858cc296609530fad87fcc2fe67354a5aad1b14e6ab25a10eab54d563e627d550a4796152faab080105e48557415a615453b1c8e37c517257b9146f87b4c296617430ff98fabc16a6094b0a95852ac2d4608db0e6d82bf42dfa1cfd06058242c2d9608ab0ab5872d416820a810ecc824846fde237f057c827c4130a1ca50494561561002155d0569956548e2a17130f229d8e471be28b90ea995ee43da61ff30e6d8fabc2a5614ab048585a8c39f2156b057e85bf43d0a1cb5049082d0415015595840082b4c66c21dc32e8285a8c18b60a5b0b2d87fcc1816160b0ae5828ac3a361e9b0fed8766c3ab614db2c4a85d0c2c661d130f52855cc992a1cb50efe82d045f7d4c9585e4855743ffe15fd15ff823a4113958958aae82b4c15b26f150a5985b8c1186295f0afe96b12de2b155d04a982d4c13fa1e6504dc51c5615a65d1504e1858cc116617430ba6975942a5e5e210b67574568d8a3a490ba69cf942bed55158400827542b865d050b51872d418b60b410ff99fca43ad629a0bf0ac20042aba64152e8291b142d460c5b052d87fcc18160beb0b8d8206c2fba15bd04de872d43a420acd054085504105a0c2eb20ac557415a61ec3061794f941286154304de858cc18e617c304a987d6c3fe617f31d24896842bee082f0aa68755cdf8273e5847696ca2a7cb08010aae82b4c2fba171b0f8d8226c39361ff306058582c3a16166b0ff587d6c39960a6b0ea58542c749225a12e7285cd43a420a810aa096b94fb321632ad72c2b4c296616b306165cb96978208c3181282d942db20c38ae72c200417920ad30e5a82d042b2a0a810b1087884124259a50b1992f0412e61e730e72879142a8a1ce90494852a4f6ca174d34d25ed962aae0c370feb8255c3eae08d70f6b8553411da379caeb2c2dbc123e1daf0ef7876943c4a7720a2b2dde14acca526506175a5962aba0ad3057e873f413861eb50b19855ac2966090b0e6d8254aaccb16db04ed87fcc2c16166b062d8226ce4cb7d890b51549962aba0ad32c3287ad42cd6156b2e8287fcc1216171b0e6d964942fb95865840085574bf4a1dd5057e974148d8a346304da57e961002155d0bee85c6c39361ff30e8585a2c2cd60c5b0fad8542c136a16a30aca87e54150216210f90986942e9a59a525e087514d34959a5a2c282b4ad34b4bc10f2285514291e259cb0d2ce9bc39ca1d450f2282ac4186e1fd704ab8235c3dae154d1f0e56a962aba69c50f518316c14b6165b0ff98302c2c16094b0a65875ac17d61d1b0b8d87a6c2db61fdb0a758206c2a36169b0bed825ac29b65b2504da91c94c98a52c51c3851c9654ba5a8913d756c96185e6b2584008557415a652250e5a856543f2a1795043a82a042fba1e21049085484a24a592584e1873f42c66096304a95449617920ad30fff877f4fe521d130b19942843e3a09630e728799416ca15b30e748587412515225840082f242aba0ad30fff85cd43a420a8104a0855043a8247c50bee82bf413aa1efd063a82b343aa60af50be68f5fc3cca1d1d0b1987f24502147c58eb187ef2f78b0bc919df824e42db21f650b32830942f86092924cc855cc159a29f91d9e8274439261ce904428affad38b17f3050587fcc2c160c5b107387a8afd8b1f330f098b6c2dd8b0bc90ed485aa4185956c58ba6938043cb946c58bf99fa1414155ac585a185654396a55192e8254b1610023ded14928775468c55cc58f669ae24d20a404521829931610020bc90aae82b4c3ffe16f30f518f7b4524a0c5b052d8596c3fe60c0b0b0585fcc29161f8b04a58532c2b960a2b0e8d85c6c16b6178b0465820ac2a361d5b0a6d989142fba17bd0ede8765410aa3f4504a982a0439ca1e6505b2875142a8a1e450a50872843e4215f13be482a4c123a2bff053985b64df9162458400855743baa1efd05408754c77fe1f410a608730439ca1e6505b2875143c8a0939056c9c662808b1e433b4290c142de66b853bc2c5574128615bd04de826d4c9d25d04b5c2c557415a617dd0b8d8226c3fe6160b062d8556c3eb609db0b519a6148b0b1ed31c6f87914e43169858569858cc97820c730aa285b8c12a57e858ff98582c18b609db22825da162aba0ad305ae90214164609c30e7e82bf43d6a166b0ab587fcc121616db0e6d858cc2966174305a18254c175e09bf0eff85ffc146e14cd0528967e2810b155d0569974143d6a1efd218285bcc2d460a5b0b2d8302c2c161d5b0a6d8254c77fe45a8a182c733cf20a0a36ae82c59ac12d61ff30b0585b6c2cb64505983e85a8af20b174d27009e802d20b59592bdc8733c3bfe17ff051b9981460fa09db0b058282c92f1560584a082a02cc0b6cf92d029e5e43d455a058f2194014c80a16a3062d87fcc2fe63a490f8782bb49fc2) (ReplayFast.packedGroup 6 0x16710538830c44879559d8fff855e416f2156f110f82f5ad33b1fff3f4e872fc2c9a0bd70428859c2fd3b1551053457a763ffe0a4d0f26872fcd7820bd6b34ec7dc417e217f10ff89b1341002155d30b695874dc3a15452cf693474913a6a1d0f8a8525416be176305a989ec41059489d8aae82b4c3ffe15a305d185e8c13a6087f05a98236c29b60c0b0b05822ac1036151b0b2d82014105a1fcd0bb2874743aea17750f51534762aba0ad30bc187e0c2f7e176305a98536c2c16165b180e8228c16f2178d280885f5adc3b15ef0f77853bcd439561d84008557416320899104f8293ad43b596d3ed6830348e5a154d05a69e07429ca15450477822dc15de1cef0f0b9d6d2f03b6eed2cf69b7b4e7da0b790fab8275c2cae16d70f6b85d8c2b2a0b530fad8236c3fe60c0b05f58206c159a082cb9f6df8b43a6e502d045991ed4da5a690cb6f6c2f2415a60ac50f6285a7c11de17632e80567b617920ad30ef682fb42b7e0aef0bb182d4c4f621fccb776c2f242aba0ad305ae9cbb43bda0bed0adf828fc2f2a3184b976d7db47e8a50ed0e9b82f2415a64db50f628245c29ae169f047789cfc7812099913a09ac844b4150ed8e77820fc16c6154313a257db610021d7905bc8779c3eae09d70b6b87b5c16c617951e048550c16a623a50ea087d6c11b61ff30605875ac111614eb063a85a447021596d860085e346b1e1641139e8fe02c2db0c010eae85b4c2dee0a5f05ff8533c2fbe53ad0bc68bb446b1e095d1bc094044162a16410b9387c9c2a760a37139e828ec3c761f470b538299c3c9a164d0ae48241c3e0e084705e382d9c15ce173f04df856842f426b2d0eda85ed43db209d9053e82194fd8953adaed682de4146e7dad8ba694042bb5b0c010eae85b4c809a0b4d17688d63c12ba3781058a859042e4e1f270a9d89cf4106a0a3b0f1d82d1c3e8e16a70533857243b6a17b5048387c1c108e0bc705b382b9c2b420a7d359685b54117a1e130f6c8e3845b621f32ac56d82a415a568ad8be4821a43a4a1dc90f6c855ec14760906af96cde042a760b7b0ae485f244ba260f4a396cd63c4e7a148f2b165acb63aba1db50bda829f4117a38e105fe978b2ba5b0b4d0fe75b4b62a760b4d0aa690134107e712d0ea99f8b429b60b431d075c4b63c8a15452fc68c60439dd7e2dbb1c939d2bc5b0c010ec482e8418f20a64ab16c25742e4e0a3b047d93832b45b17c904348dcf2945b782d05bd8299c2ace1dc939e68234ab85b1f430e4888632985b0b1504a387cec394e0a5ca216dd9d4f05b153b3486560b611c671c0b416c30ec11f63f6f0454540b62a265f7531fa854bca7995fcd8be4857242af60a3b047d8209c2a4e08a90b6685a7417594bcd8b9388502e79b1ff1048954f36b69a1fe5386685f242da61fff20e687fb4103a1e7f352682fcc11fe678d060f85e242b92787505d65073618021d5d0fff98b34393216990ea782fcc6c021ccf0bb399e343c76098f05c382e12c59b5a4d36269f3366c025ccd85b387d9c29ce0a3b0a9d87cec2af6093b0b7d93832d19b3f6f0bf8822a2e19b1d5d0b6987ffc14c60aff05f985ffccf1a091f047685e242b92219d0bc256d363aba16d30fff9e9343e7a0c630e99875fc15fe564d30a69b0c42ffe678d048f85e242b92157b051d8549c393a0bacb0a6c799c3ace0a3b0f9d830ec11f61f7b2706559363dda09ed298682cfaf49b724d2d26c23b4d8996a4d8fff823b43cfd724d8b178523cf899624d84948729473017c4da68693134d89b1fff0f17531362aba0ad323c685f742e361f1b0ff98302c18b6175b0b51831cc9f19404d8fbf94c342e7d5f8d8bf78207c8f694f8d854999e34c3e9578d9a7087972cf1b1e452e7a51e362aba1cfd0f7e85a8c18b6165b0ff98582c2fe6096b3ac69e6342e26172ebac6c2f243c52530d2a3a85c5af31b630d298685cbc18020ad30b698744c2c6608b338469b234b91a15c90abd828ec187608270a9382d9c3e66688d054e85904175a0c090b66572362f1209ceb646c5b4c3b92157b05bd828ec2a760b6704538c27ad11b0a9d051a87eb2e11b16d30bf785e242b92157b05bd828ec2a76152705b38229c3e660a9d0bd2879743f5a170d151f54c36166a47b4b186c7274c8ea56c51a529e8342bad4d0d86299f834ac1a61f50bbe9f034b41a760cb486c5b4c2c8e08a70fb382c5450a20a5cbf06c73ec2a76460d3b3a538363b92760db80685722ac1b1dc92d06918362efa61f4bd06c96843d695a0d8eae855ec3ef60a3b0f9d82a9c3ace4674be06c75741876173b051d87cec3cce1ea7233a510362aba150b23628742c39fa2252b806c30042f920b8924fa50036169a3780bffac7decafea1f3b0b418759c29a557f58eae855ec3ef60a3b0f9d82a9c3ace08bd0f418534ac7eb155d0b6d8276c3fe6160b062d8226c4cde16a2b2fac7c4cc3e945f58e668de02f3eb15673b3a85a0c29a549f58b208562417e208a8b0fac557415a617dd297a85c6c18e6325ebb7ac2f24104a3981047182c14394a080504f8824a2e5eb14d10a8654bd62aba17dd04498c9943e355cf58b899b5d2d9eb54f50be4533d629a208d10411553d61876093b051d854ec2af61cfb0ee4857243fe260f58ac4822a281eb1f110e7a5fdd62e220c38afbac557415a60c450e6285d14118a4d750bee85c6c3e361ff306058316c2eb616a306398224cdaeb0a2f273a535d62aba1cfd0b518316c2cb61ff30b0585b6c29b6172f056985c4c3a260b53040f897e43edd4e75abda82b4aeceb1d5d0b538559c8ceb08bd0a69831f411a56a758eae85f54393a1db50bda8797414fa1727363ac22f414760aa6ba3ac20d42c81547585a6991d6393a6874a23ac5e842c8178758a93828ec2af56875999f85f24393a261d05c4856244e3e08a8afdac7274ad896fb58eb0858642c9177b58fff8ecfaaf6b7eb50f699eed28f6b1dcf26da5eed6e472155caddac55743d4650a10b2d8582c29b61d530f7e8f7b44b4257b8a6dac305ceb6b17cf375a556d61686))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5d050b35825ac2ad61ff30b058242c2db6165b0e6d88a7ac34708fb051d92f32fd4709210a9082612dd4714cd27f053a8e16867e2cbb51d91d45f0617c9047d85fec11521d5d0ac485a742b925fcd0abd828ec104e15270b3385b343b5a1e030f8682fa467425722b451c5a8c578a679cb851c30043aba16410bd09620afe47163305898554ade471e4504e753c8e2de6172ebb91da0b42f91572385d28214ace471c91342e51c8e2f9215290a549f88c2de66c4d3e9185cbac6470ab12b02872c2fa47595d386e9348ada47177d0bee5348e2f921d5d0b699ecc417e217f1043495d74117a15932516878ccd079412392d08c48afc4717c90b6987ffc89061de50434824943a4a172506349a2b43b92157b0ebd82dec2ef61f7b051d878ec2a760b3b0f9d830ec2c0e1f0704138549c154e0b6704f3852ec138e0c67043d8229c118e1d670f99821ccc2860b3521e1875e416f209af05ab87334b45943c38600875743ffe61c30bc6968b4a1061cbf2cde825543caa1641045e820d4988617b4b0e1deb0cbd8666c3356157b0e3ffe167f2d1687d34399a6d02b361c7ffc9586159ebd61c7ffc713e1cfeb561dcb0c95870b4d2d165cb0e18021d5d0fff853fc12ee154f056f826bc2dde6d433fa19ffd42d2608bd0f418734c3afa0b7d05da82884e8e97f438aae87ffc2dfe154539a19ce74fd6a14db05ae8582cfc5a165b179e5cd0e3ffe1d9d0bea855b4aa861ecd0b665b50e15a60c1b1c5e8586aaa870c010eae856b43b5a179305c4822f492061640a8a1c23342ce161438fff8e27c29fe1cff0f4b825dc2a9e159f056f859fc135e16ef0f1f875e4850658433a2185bfc3d2614d32d069310e3b3a3030ba21c55742a8a7eb505ae8a2e4990558438fff9ba0c2dfe15450ece99e0c2ade1e23151f829e410f217930fc99f20acf070801060082f243ffe33611ab08e5c412520bd70b52859c43f621d4d061885234397e1641151f87d0c3c8215130fc987a8c15020a1f062d82a242cb25482b741c75743ffe0c530f498534cb41a6483040182ff43d9a08790eb691c0c2add42838bc697a72f9071d310e6c5720e3afa0a7d0e695320eb76a17433f165520e57620984b241dc0c43ab94483bbee95f74c10558838bda876d414fa16d4b841c54ec801950838bc690e72c10770dd348196c0c162a08a5362696f74d17a4103370151c0e18367c5d0b0d56c0e2c8e70bd0a9d82fc416f61dc8b181c794414d143038bea856b2fa071f430e489640ada076bdd0b57822fc392215d6b281c2b4c2c663025152f5640e4e461cb0b481d11742b9149038eae82d541442167d05da5040e18020b890f569db72dc070c010b6995ef42b92157b0ebd82dec2ef60a3b0f1d854ec16760c3b055d823ec390e1d8704238549c134e0b6704fd8261c3a8e1e27063382b9c10f608a7046382e9c2c821f3304599aff464061fff0e7f82b7ce7fa16feb5fec7ffc640614feb9fec7ffc87fa32030aa750ff63ffe6dfd19018567adbfb1d5d0fff923f464061e9704bb859fc3c7e0c6d05df87fc4f1fa0a69045e874d43f5a7cfd2ace97a74a5fa0c5105eb9ccc4461e68fd0ab7876943df152fd8e6a82cb418267330be7ed64c42e5a78fd39988304c165a1fb30efa87352f1fb25090ff182cb2d1fb0c130482523f61792155d0eae82b4c3ffe0b35051a988f43f5a1ecd0ff882c742ada0a69060d8286c2c361e1b0e8887fcc1816160b0e8585c6c2db614eb0b2d82b6c9cfa1ded0bf6859fcefa25ebd0fa685e34117a08bf0b7a85df45f014e7d856987ffc2c666a7d3c3e87914393a0a1eb53ec7ffc3b4a1c9d0ab7855e43ffe156f17a085f0c2f1a14a333ce9a6743a8609aebc3ec75743ffe0a650e4e8287c16261d310aa987e842cc608d9059685554117957bd860087ffc17121641061d828ec2e4e32030f1754ef615a669bd0aa987d6c29b61ff30b0585b6c857a165b0b19879cc2d4559bd91e782032d37b0ad3058998fd42c6551bd8aae82b4c2b461da30aa957af63aba250905da831f410fa5fc0b35ec2ffc10fe0c6d0e9f56af614be169f06368227ae57b15ff049f831b42f7d42bd8aae82b4c2e3616db0fed85f742c6609c30ab999e74cbea151eb45ec5b4c2ee640bcb85ec3004188e24410b23502f6180216d3299e857242af60b7b051d854ec187615270b2385904162a1f731d1254cf618021fff05c48590418766cf5051d9c4f42e4e16ad052e85bfc177e0c6d0bea878fae27b0c010b69988f41476157b062385724162a0b890fb9859042c761d3b367a878ec16761d2705138a80ac47b0c01061d8209c2a4e16410b6682e242f59543d84978305c2b9e1d2f12c785b3ad07b0c01376e940f2e07b0b4d0b6b540f63aba15c9236e9b1d42af55fdd945585572dfbb154b27eec302c391577ddaa2e95f76f7ba6c4cb3eed65748fbb174d0eab5ef76dbba5bdd85f89ecc2d7bb0bc90569877b42fda08bf282e85abafbbb1ee3173087ecadbbb16d32cae95d74a3ba1e333aae85a4c945a17f10ee49e0b416f551ddb46e97b748db941dd85a6874fafdbb0b4d0edb57b7618026edd85c487274edbb16412b6ec297469c20c3aa36ec30042b92157b05bd828ec2a760c3b055d8211c2c8e08a70b2082c5414ba1535044687e8447ba08d905325a3763aba08bd386ec2a9c2d4e1ea7051d854ec3e76157b0e7d85cec9c19575d8eae87f74eaba465d0f719f9745cc21fb31a818739c15ce0a3b0f1d823ec3af64e0cbaaec5b4c3c66442d0bb982dcc9859595d9ac789cf4ac59495d85698282c8d8a160b05e197ad2fcbb0c010f338759c14761f3b061d87dec4081465d860085b4c3e660b670fb3828ec2a76157b049d88102f8bb1ff30b0585c6c2db6165b135055176cd3a1dc9222ec2dec2a7608a73fce5a1763e861ea31746878e2a0bb1f430f519de742de97f9d99019b132bf3b72650f515be763d460af53bcecf89414b5579d85a6824facf3b155d056985c6c2db61fdb121c85f72e73b0b530ea982d8ca059439d8fff8593417ae) (ReplayFast.packedGroup 6 0x7fd30a729cecadc1708010aae82b4c3af21f433fe99da4c396a0c5b052d8748413aa1ff30605957ccc8e2094b0a658572c18d60beb0b8d82d6c3fb6082b040d8550412821d41056685f74410266e33de2858caefe715410ea082812cfe71cb50aae827542fba154323d985834114553f38abc9f7cc2a864ea2bef9c2b4ca1421ed33f168758ca80155f3840082d847d160a80bcf9ce9242ac217f30505932cc3fe6160b0eca9cccc3e1608eb05b5831d48f6556f3857690d4acde722ad0bdd51bce2f920c3b0b1d824ec14761e3b0a9d85eec2f8e1cfb0563831c414ea085120109d44ac9e71c9d0ed6513ce2b2a09b50b35855ac3fe6090b0bf98252c2c964b72bfb9c5f242da609c50ae282c52eee715490ea499dce10020bc90a7882bc460716b7384f182cb296e743730aa45cdce3d260a9d0ad658dce59b20a80a1b9c200417921d490e788b24c6071757385ca955ce2fba1dd50540515ce2f9216d304e28571439ae165f058a872743eda174d12af579ce180217c905b885dc43cae0c770f7b874642e9a1ced0e4e82fccf4022a110ed6509ce10020b79261989684d0e67fd320d9826d43d6a0b952c39c7c841501687384f28c1f42db61ddb0ff98742c2d16166b0ba585ac43d6a14910f888b4428f670bc90aa18d10470221da90b485cecea7a6155ca9d9c20043ffe0b95164985d0411e20af50e7a82d0c2a3965b385699874c749270333c4982d0cacca1632a8d9d30cce22561b38aa687eda83676cb3152e8252c3a961ff30b05859ac18b6089b2fce5eace2a9a0a0ead59c279460fa16db04ed87fcc2c16168b05058968415616cb3a66982ac29967155d0bf98282c2a161ff30b058742c18b61f5b04ed8726c3aa659d30bee5fcce9e665f33a4ae8250cd3894f339d24958caee67166b04b5974143fe6160b0b8d85b6c2cb64630b999c557415a60b5d389987fcc2cd60c5b0fad82d4c3cc609bd0ede8228c136a0bc314df8e922e26717f31d24958cc12d6156b0b058242c2cb61cdb20f1558ce100209b50f5a8215467795a338aae85fcc1016150b0ff98302c3a1608eb0b758726c90654c33b4e282d0c15a60a0b2fee91b142c1609c32f5a520cea6a65292b819c7a8cd38a0c5b19629874affa7155d0569859ac12d65d050ff98582c2e3616db0b2d9af4e3d46154305a191a22a7a7166b04b5855ac3fe6160b048585c6c2db6165b0e6d8754cada659d38aae82b4c39fa1d132ada8228ac3a708011d24826d43d6a1d9505ca88c14150156d3a0f185f72cda70c01049d8249c2c821e09059652b4e8e465fa2b969c2754648152d384ea85f72c5a70a9d04329f34e3d2608f2ae69c2d0cf0261632a669c5a2c13161d8b139187fcc2c161d0b0b8d825ac12b67264a869c29442f761e3106385fd4e2aba0ad30ea291d4c2fba1cfd04e19b94a8ea7155d056982d74137a082306398554aa6a715c304ea8543286a74c130ee45f54ed8263600aea9c54ec12766652a6a9ce0c42f1266532ecc5954e94c637f738b18b602b2a70c010fb39e4842a7616e10a708ac1282a71cc705e39794e14ea1d8cb729c58cc9ca714b30aa95d94e108a153b0bc35994e180208e1057085902b4a71f450a6287dba94a71c9d042e5c94e2a9a287d30295894e3d4616a30ea188282b8a7154d143e9d14a98a7174d1bc05d14e393a1e5d0b938229c1476153b05b38559ce0a714d323c98734ac0a721411bc085c9c2a760a3b0ab382d9caf2714d325c98734a8f271d5d0b6987a4c2b265062a5c9c75742da61de304f190e4e117a16930f995764e3aba16a70ab38534c39a6159318605164e2da637813d00854ec2e4e1567051d8534c39a60b670f499ba4e13c61f32a749d56d4154576938f5185a8c168658aca349c2b5c399a095ead49cbb44162a4a938b6985c9468d952938bee8550c702142938af18278c3d9e0c2f0f78829b42b2a3bbcb249c742c8927150b1d245e24e2dca26c90ea59144c2c16089b1f515824e3aae1ccd0fe75fc4e6a2642e30f78875229e2716d304ae85c9c3e4e0a3b0f1d82d9c15ce1f330b928278cfbba2990a189c7d1ca2c61fceae89c2a1c2b0e1ef90f025d44e53be1fa504545944e2b2608bca289c252cbfc61ff30aa18aa7a92275c130ee45c44e2a9a082ea889c200417920a890eb498c8abc27099d0b188987445821e890ee4830042e9a1e5d1f728529c2c820b3b0ee0831ec10e17c138aa687b5ab82768cd0be45b04e2e9a3cfea609c5f24e8621ff104545904e2e9a44138fbc96ca2f0271d8b1a958742c1386095b0b515404e3ef21d56b009cde042a760b7b23b157f8e2aba094b0ea587fcc2c160c5b044d958c2f7c708010b58872c43c4217d0b9f1c2d34d4e953e385c99d9d2c7c7080105e485594134a0929040883044396155e38b0c82922cbc7596322f1c2d34706179e38bb18554ab3c70b4d1bc08e0c42a760b7b33b15878e15420be8a0f1c557415a61d5305a9826f4637e0c73045159b8e29c6082ca371c7f0c2da20bb8ad71c58dca5c642e33971c2b94aac552e38b2487394129142e384258292c2c961ff30b058242c2e36165b0ab597e72f1c77c0d060085f24ecea5a0d0a9d857243b921cfb0ff8830249ec708a90f4485902aec716350b2059d8eb2c647638ee487fc4a4615b63a2318734ad6c759631bfb8a0c4a2c55363856987b4c2e863eaf0a515758e186a0a3526b1c22f416aa1640aab1c279460fa16db188291482b2c70c010e7087b842c8171638a9d9458e2d4e156721315058e6b0608bcbf31d118c2f695e638ba1878e2dcc708bd05aa9d1d2ecc70ad30619828cc132e1d77180e8e90c4d914a6386008e0c4a4c714e10b708590284c71d5d22319e7d439a617b50fda8780c3afa08bca231cf54c3ab978638b52873a2b0c71d5d0b698764c13265063845e87b8c3e6540638b0c8c4242a915fa3a7d19da8adf4767a3045453e8e2f9274b12cb8822a2cf47169d052e51e8e2b8609d5058656e8e4a820c00b5d1c20042aba0ad30f8a822543a3e1f5f0b6f8797c396a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x42bba59d9a76c2bed5cbb9f5187f3ad9770bcf2b9d532ee15a6171b044d87fcc2c16168b0ad58566c3a9609db0b588230c2c6608910be298f8c2bc94f3b84009c4ec1501573bae9085cbace771d5d0b698778c13c62382b59dc7d1ca2c54b3b8fa68a1f46f0238310a9d87d1cd7b55d3b8baa824b2da771f4d0417534ee2da615f30f7987ccaca77080d349d87b1c455a3600b49dc25746fc2080cb89dc20043a92154933b982c8460be094ab71dc54ec3d766ddabb1dd394429a5563bba1d830bacc772b750524518ee84761d5cbd1dc2b4c18b6165b0ff98582c2db614db3f91508ee2faa1c9d0ada856b43caa6512ba1dc59542faa15b4b21dc23149225443b8b2a9e0ee2faa1db4ac1dc590412aa2ccf04a882882a0770c5b052d8596c3cb61ff306058582c1216094b04558536c2f5676f50aa95af6e18021d5d0fda85ed43caa09552bb1822f2bbb738312cb15b76e18021fe10b4085f82abb7094b136f87fcc71bd79db8ea2879b4568969dbacb187d34706171db8ba6991d2a3b71ccd3dad5876e3a8a0c8335d15fb6e3b52151caf6dd498c18016edb85698579449aa3c70ab6dc2f241296154b0ff98302c2d16084b0e4582ac4dab61548a16dc78742b657cdb8fa18724415e96cdb85a18287429e974db8ff98266aa9b717d50e4e87974f1b71727051d8731c178e7d50b86dc5464a1b7383135b15836e69c20a5ca06dc200417920ab10b5887c442922380eabadc2f244d8227e10b585ed6e6fee4a6330ad9458a96b71ccd32a95cd6e3ffe158f0e8f9a56c2b3d7d5b85e78223cb2b56d5b8eb485f429ab70bc9046d8cf1418161ea90f5585892b2b76c4d34adc28bcbcb5495b9c9c8316ae2b7665328adc24ecc2b7153b26295056e2af616fb2b795796e89d609790abc875e416f216e50f728259429ca23710e9b82cdc2b9e0a170ee7858bc165e152f0a4785f3c159e16cf0e8c9326c10c24a9b048a9b26c2aba0ad30b699e7cc7492488b0ab085cbc2fe6080b05058542c8fba1f450ff98302c2c161d0b1e7f878c4139e1f0b0475820ec16d609db0e4d829c418ea17bb051d8731c178e0a75201087ccc11661633334d85f743b2a47b2b34dc7c4c13861573058e87db4ad894a9bb64d9e7cc2e5e47dd05f99512c3eda6d20b64dd7cac2bed4c9bb18d852f43b2a09b50b35855acfc161ff3048585cbc2fe6094b0b2582fcc903615490ea4913cccee60c2f0f67873b4298a17e314c8854ec8fba3780b18dc20042aba401b0b35879ac2ad67e0b0ff98302c1216172f0bf98252c3ad60aeb0b8d853ac2a36164b05f985f742efa481b0aa48752489e66773061787b3c39da14c50f129d06c15021c8904e78769456a253e2ba0dc2f2411e253b31ce0831d42ed21d6923d15206e2bee1cc528b59512ccca5401b8aae826d43d6a159505ca91f74185e534b0ff98212c18b61f5b2cf585f7439361d0b0a859874c2bee0aed0e4e8e0c4458266532c4582454b74559eb840082f242aba0ad3057e87bf43baa08a30ea982a041686172f0e4e82db410160a0b05f995b147dca0c0b0b059994c1636083b04ed857dc2c6615490ab985da4ef6944eb8e9b820042aba5e2b043094eacdb560b5d0a5e8550c3b2a1cb50e9082004166e15cf050b8773c2c5e0b2f0a978523c2f9e427326198755c74920a810e8c857dc3c82154104a0875049f56616b0b7992eaca2d747dd2de8585ae3aba1ea332389d22c18b60a5b0b2d87fcc1816160b04a58532c18d61d6b05f58746c2e361e9b0fed8232c29d6081b0a8d85a6c2fb614db063a87ef42c1a16630476996d42e5e0bf30e629c374fcba3e90a7d5c8a3c5b6639931ab092eacb09676ab29f9958e2975708e5111e8c1f2a757166b0ff985b6c2b9e307d3fe95b6ae2b9e427326198e9243aae0b37050b8773c2c5e0b2f0a978523c2f9e15f70e8c90aace9565f2b3b55cb6cc451e1f431cc987a8c18b60a5b0ff98302c1456082b274550aae29e616f30b97827b4398a67dcba55c2004ae560a8105ca87504be562db311478d5843e8639932c259f7ccaf715f2bb6098727411da36012b6255cae1002155d0e9085484396a1595061795ee415da172f05f987314a2560c5b0ff985c6c3d3617dd0bbe9e38c2a261dfd10509904c2d9d512b8f5187d0c8fba228f3bc8578ae1002155d05699752ce89615cf2139930ccffa609b50f5a85654172a1ed529a582a043fe61dd50e50852843e420b8b0fa58316c2ab61f5b0bee991c43d4616a30f8d8226c3e860b43047a85dd4d30a302506058582caa9661f52f398edcc39961cab0ea5879cc12e656cb23ee996cc130a172f0eab8285c3b9e162f0597854bc291e17cf0afb98644139e0bf30e8c873149aa556cb85e48311439ca0b6523ee873a4125217a9386585914128a172f0eab82b3c2d9e0c2f04e787b3c17e61ced0e8c8bb443b4a251eb865c57c413f20a4515e78755c2bee0a170ee7858bc165e152f0a4785f3c139e0bf330c8874649aa5534b8400855742fe6171b2ab95752e39e60af337258573caa9708010aae82b4c2c664c330b6d8276c3fe6160b0b358226c136a75730f5a5b92e3b2a09b50b3587fcc2db615cf183e5e92e2aba166b04b5855ac3fe6160b048585c6c2cb61cdb0bee8ef642d45744b8eca89492a897174d0f1891bca88970b790eb096b8ab0977fd30f518316c14b61ff306058572c145614ab0eb587a6c16b6082b0a758546c2fb64e8b31c585654dc160c753a4558e2e2aba458b0eca9ca2c414217dd0b3287a9482f26502a2c5c2004396a748b0e90831d42c1a55f304a0875043dea2081326c886329d1708010f3282d94e5161cb50e90957cc12821d41049c5ca2e10021d9505ca8ff4c414255f304ac878841771748b8400872d4df3a09410e90957cab117174d3445cd6c4787d488b8aae82b4c749216610ab085fcc10160a0b0a85930cc3fe60c0b0b058742c2af21d790f85859ac11d60c5b0e4585bac13b61c9b33f9876542e6a17dd0ae18228c168608f504ba858ccb466090d0b8e85742fc17) (ReplayFast.packedGroup 6 0x1745046285d2439761f470b539e9ec139e1ecf37ab97d5e88760c2eb7abc30042ec662570b519095c3d860acf170f960ead6af152f3c2b52d5e1792155d04949ef8c16226ec50ade83152daaf155d05698252c2a961d4b0ba587fcc1816160b0e858566c18b61f5b0fcd8226c3bb616a30f51955ec8c625a56b32bc7274860546578b8d85b6c8c615a57a3a98230c2fba14b30e7e8554ac4af503b3d1d5095e15a616a30f5185d0c3a8653bd34de825cc73b279e2bc2bd73346c026474b42bc7ce49a2e092f0b979399c82ce2a5d26cb82184169a0a170eae85b4cd72e173d0a999265ad72f0c010eae9b65c392a0a950f8f8737c13be39bcb6cbc54bc932d4d9785e482ac44d8208d10494961ec55825d21158a5265e10c20b370597858bc291e082f040083004ba2e25210ee78e0c46f02153b0f3d82dec3e8e0acf0afb9ac5c2c2a0915040a82314d12e1cb104a082a042c4216411a978953ad12f0801060082f242f921cd10468824a41502443b12e8852a43c8217090454859043d121ec8b58bc30042b9246b104aa8fe3cd4ea15151be75745e3a061dcf259d5345e2bb20c010eae90bec10c2092f3b0b87254152a1f1f0e6f8277c17be1d5f040787d342a3239bcbb0bc5cbc2de64e6720b38a9748cf60801060082f242f920b373cb3821043c2209110a8885ca43e5208970ecb8215c3e9a41e71cc99894c18b60a5b0ff98302c105673e70e5885c4411222b150494854842d4a2bff045997c9ae7cf080105e4855743aba1cd10468822c412526d7b06128750412721e430ea185f74ca7637810bbe8795482c541e7840082f2415a65d210b8d87c6c11361c9b0ff98302c2c161d0b0fe5856ac3996162b041d8276c2a165b670e68823441162092936bd830943a827f75049c8820429720ab90f21858cc2bca1ff50b298271c2ae61e3b058e87c9c18b95b67840082f2439625b7b0b8882244163a0a810494854842d4a0bb90f618763465c2657abcb3c5bccec8e09150ef9827cc9cce566720b3c5a2c42e21ff30b8d974829ccf1d4b347d8d582accf0b4d040082f242aba152324138523ce94e1cb10ba88734411a2092936bd830943c821d4126d38e64cc4a60c5b052d8d5bc3fe60c0b045c852e415721e9b04158863441021d4310a685f74d146177d0e89877f4163a1ed5062e85c9c14760bc70fd398bea9b4f0c0105698740c3e065d210b8d87c6c11361ff306058582c3f9615ab041d8276c41020c391812858cc297215e50b29855cc163a0c5d0b938229c1476153b061d87d1c2c8208350bda5d29e10020bc90e88822c42e22089136bd824a42c4215210b5297c9cf44e15f6af93c75742a46399312908ca7cc4a61fd90eec8316c14b61ff306058532c14562bff0b4d96dec17720b1d1050852f43cc61fbd04ca831742e4e1f270453828ec3c76153b05538271c2f4e1f470b618fe3c101a1ebf045e5e89e18021d032e9087c6c39360c0b0e858732c2a165b7b058e831742e4e08a7051d854ec18760b7b0fa390a1a904f080105e4875742da60b3d06218290c2c8616bf0e8796b1c3a2208b10b8882244daf609290a9085a94d38e0b030f81974847fa61f1b0ff98302c2b56162b0f5c82f64bd8d69c79cc98ca7cc4a60bd90f2d8242c2f565ec78af2855143c8a09ef0f0f8c6042a7615c70ffa56b1e10020bc90e5885d4439a208d104949b5ec184a1e410ea096d1c73266253062d8296c3cb6356f0ff98302c121614b9055c820ac2f5615e510c6882043c8a1d430f0f9f91ccf395b47856987c0cba42171b0f8d8226c3fe60c0b0b0587f2c2b56083b04ed88204feea30250b19852e42bca1e450b298787c2ae67e479dc082c742a761fc70ec65d91ed90e1d032e9085c6c3e36089b0e4d87fcc1816160b0e8585a2c3f9615ab0e65858ac3a96150b0b1782d34165e152f27dd8523c10020bc932c3872c439a208d104949b5ec184a1e410ea09fdd4297215e504ae831143c8a17270453828ec2a760c3b055387d1c77026bdb0ff75961e10020c0105e4951ec2e2208912dbd82a0412520b1d0b10854842d4a1e5d0f5c85c9c114e0bd9051d854ec2bca0c3b05bd87d1c188a42878b208772410421fb4b643ce64c4a42356110b89894c18b61ff30b178200417921d5d0b698548c29960a2b0f4d85b6c40c20a5b06058232c1056151b0b4d9b01c3a22547b0b8882244b6f60a81049482c742c4215210b3485a9457fe329f05dc82d34116617430eec87b0c41421e5d0a5e8798c2e4e1f270fde828ec3c76099505dd8731c178e17a70b98876342c860a750b619a4ead80f080105e4855743aba0ad30b6987ffc2a461cb10ba88734411a20b4d04949b5ec29520c250f20875042a82356f1040824e42f5208b9055c852e42c661e430ea182474d1460873053985f7412ba1ecd058e85df43bfa17270f938229c3daa0a3b0f1d854ec178e1fa70edd8751c138e1f470ea885ed43b6a0a7d0b6a87fd42c8662fb849182e3285f748fb0aff85bcc55264cfb862d8256c3fe61d0b04a58762c54ba4abab47dc9c24ba4148fba07d8d39c4d466cbb10b8503ee14322a5d13d18752c2c16089b365d55dee2aba20a1055c87af4677d5b7b840082f2439621711044882a04125209213c31575eeaaf61ea2b6bdc200415023e8b0fb0555eef2f60ad2b2bdce744178d457bad3d925eaf2f75a7b1326565ee18f217e50f3c525ee15a6168b139187fcc2e863e5ebf3dc75742d4e15673cfa9118c3b2635530e69519ee2a3215f6bd3dce7443e0d5a7b8aae85a8c3d4609c31d29549ee13b61ddb0b058742c1416174b2a3d531ee2d620ab12a3dc2004179208910b888e03ab0f7080105e48226c3936160b0e858752c2a165fbb84948ab0415014fbb8ffb8743c13ee42bb050751eee10020bc9056985c6c1136149b0ff98582c12161f0b0b458212c3e5615ab0ea58276c2e5616b10558858ccf04215e50fe285f1412521d910eb48cf9add77171b044d8726c3fe6160b0e858212c3a96150b3bb952aee2d620ab1044885c44781d))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x58f72f97938048ded6befaef787ce43c627035363791bdcc55e7c6eaef7d27bc9c02095d3c82967bc3eda62af1b96829fab3df166f0fb698aba93df7eef3937859bcc55e58f72f975fbbe18021d5d0b698548cd1de62af1b96829fcb1de78ef051d830ec178e15270fd3859042d4209a10e4e82db4e9df1fad05c6875cc18060922bc77c5c9cf40158efa87783002d1df0c533f979bdbc185d50ef8618858c42c822aed379757dbe29860ad4b7b7c30042f921d5d0a91873b47062287d04ae89744caf616410b938529c186216a104d0828ec16761fa7063d831c418a208a91b3c8267417ca0c6505c69814c17fa0922bf37c5f2412ba2e850b938529c14760b3b047d831ecb4df0a710b3887f447a51726f8f669f1baa4df1ed9045487e943f717c6fb0379c0d2b8df0c5122375b1be180217272757828ec2d422ea0a237c30042f92099d0f4e99ebc11521ea110bc581be180265770b2085a8415420c2f0b6793abcf40167af8be4875742da60a510628822a411f614fb0e7d82bec2df60a3b0f1d854ec16761f3b0f638221c2d4e15070a7387b643e660c790e468588c117a17553757c530c17e94eaf8be485c9c294e0a3b059d823ec18f60c710628822a43f4a3678b157c7b3459260a4d2c7b87f7c2cbe09bf0e67902bce3ee76f6bc57c5b4c17e609f30ef98733c2ffe3cff0f99502bebe5e172ebf97d74bc809d5f2f85f99df3ade5f17c9061d824ec1476153b0bdd87b1c2e4e1cfb3fe7822a2e65f0801050085bc43f2a692f2e97c30644d92094b0ea587fcc2c161feb048d85facde9d692f8aae82b4c3a922c9320278212c18960a4b0b25821343fe60c0b0b058242c291615cb0515831ac17d616db04158206c2a361d9b0ead8596c2ad60bd10b5a82b34b41e0bd5041685f3416ba0afd0e598230c29457fcf8628896f418e20a8d0b2e5df3e180273cf04c085e0417c21ebb0a9d92f3e114e2f52b9e7c20048e9e0c1913648252c3a961ff30b058212c2cd61feb048d8282c2fd6089b37a782a042c4208010aae82cbcc59e094910b9852843eda09cf0b5a8de043e8a0b930bca854ecda467674b167c30042f921f710f7887b3c3eda46f71c18897443e4e14a70b20878ec16761f9104fd831ec18e216311512822a2de9f0ad30fff85bc43f2a0acd172951d3e10020b2f3d879013ce49e084b052587fcc2c1617f304a582eac15021621060082f242f921f6d237b8e0c44ba21f270a53859043c760b3b0fc887b0413f60c7b0638858c4115214a90494829a42d4a4420b927c75743a9215490f7887c2442e65a5304e782e4c3eda37810a9d8309c164e15673b3a85b34a4221ffd0a695013e10020bc90aae82b4c140216f10fca8b24c3a922e2504258312c1496164b0ff98302c2c16090b0a458252c2b960a2b063582fac2e3616db05858222c10561eab040d8546c3ab60bab0b2d855ac2d6a688f056c9e23c2fba6c8f0494856442d4a0ac10af282ef41332162504d9830b2d91f0bc90fe487744fd82161d0fb1830b2f11f155d057e89db2d11f0bc90aae82b4c3ffe0bd505669683c15fa082d0be687744294614b30fe487472f61f08010b679afdc159e580f050085bc43f2a2c930ea48213410960c4b05258592c3fe60c0b0b058242c291615cb0515831ac17d616db04158206c2a361d5b0b2d855ac17a216b52d07c2f242aba0ad305ea82b3416ba0afd0afe820b42f9a14a30a598d9fc15c61da90f4c8ca02b01f480f0fc892fda901f080106009f7dc18021d490aa487bc43e1221732d298273c3b4a0b930fb68e0c4abed6bf785289e7da97ef1e310638831ec167614a7237b5f7de10961ff30bf982a042c4222ecaafbc59046f021ea13b295e7de3c627b1106385a7de3c620c7138fbc31ec167614a71cef507de16ce7921051d99082ddef084d0aea87ad2edef16710538830c45ffd46f78fb688702f5ef080105e48279460fa16db04ed8776c3fe6160b0e858212c1416174b0ea49d5dc2a9144f78b208d6042d7558f7840082f24d6ee0b530fad82b6c678a1ff30e8585bc439e217f304a58792c1502092913648800ad6ef080105e48258c3ac64bc117348a2e4798a32c9189c9d5de2de255778e788c0e2caef0c3b049d828ec2a7617270fb39c5de6c0239dea8bbc2b4ca4ee6ebb05a98cf7c2ac616332e40959de13b61ddb0ff98582c3a16084b050585d2ceee552778fad82b6c58be1ff30e8587fa42fe61e4b2510551de185e1fcf0a768de02f0ef5edb0fe7561de3db21fb8b43bc55ec3b91487785e48558c104a0b430ad987874c4995fb796c788f24c5821563041282d4c3eb608db0a6d87fcc1816160b04a594702c76f2e5d0afb50ede3c9a164d041f576de8b6e37810a9d824ec16f679b6b2dbc2874b36d45b79d2e820baf36f44b73d94566de12c60a2516ea526de118a1dc90ae4820242fe27723051d85eec14f615470ba394adc2a76093b140f9c28c956f1515060a904daa56f1cfb0fb3990ec6c02358eae5bc5bec4ba21f3b0a738d802a96f15e50f598ec4a896f09151b008dcf42b92526105b35c2de2f9216d30e7d8229c7d821fed042e5bcde2aba0ad30fad8536c3fe6160b0b8d85b6c2cb66bd30b515ccde18021d5d0fda9758c2f697d37b53a830043aba3f8f0ffe85ff412aa46b10bd65e4de14a208f91ad89450a926f1db50f2a822f42ffa6656a09bc772453620c510fc885c2473a27722ab1bc30042b9229b105c48c5b2b46f1d4536ab89b243aae5237b01b830bac46f336110b88d584a06d5c37860085f242af60b7b051d854ec11f6087b0b38829c418a21f911d80540de62124d96b01bc59b49fae7fd785a997f5e12c61d633f1653f5e3eb614db31eb87fcc2c1616f10e7885fcc13163c0f188482ac2c7af1f5b19e29f75e3fe617f318845b75ee5ae0b2f0b17854bc70623781259d854ec3e8e0c2705938769cbeae1ecd0b66830043aba1523256b85904146a1db50bd6879542ffa0982a56bc2554f07572d7859785b3c2c5e152f1c188de04d6ae153b0b0a8245417ca) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x166f0b108c5b4d3eda6418bf98a2e43fe62e690fad82d4c2aba0b5d1a6c6a9062abe09bf0bdb85bccb1ee0b6d0f9f649062cea599ef120c2004179217c90aae82b4d37021f15044a85f7c2d6a16f330ed859ac12d6156b04268293471da1ff30b058242c2abe094b0ae5828ac2db60bab0b258736c4d921d5305a9875242a92166304b1873c42c66092904398269418e6166916bf875a429460bc50f218ff2465f21db904548b6cc10de0c5134fb66e06f5ee8b812ccf963dc137d8b818b3a963dc2e5db381840082f242aba0c8104b8855c42dee72e329718212c3c96397f0ff98742c2e36f581856d8bfc36b0309bd0a5175606149a5e5acac0c200415021e413def71606120e1f072c3b7e6063d3a1e2305c6766064a1214c304067a606109a7733377b7260645da0c00c4c0c5f2410d22b5cd8c0c54546c0266f306387860612f60b270e4e9995c3b5aee8105c9858c41091ee818e4e908c48dedce818bea876b31d0316ed3f317da0612ba17270453828ec2a760c3b0fa397b6c8875fa8186288a943750309830ada76a062de233c561408557416a61d6304b185f7497823cc4c940c29fd9902166ed140c85b42e5dc2818b8d8226c3fe6160b04258752c6989ec818e6782a3d990316f310b663206fcde38313c3b6d2062fba227104f56520610020bc90aae82cd52c0214f30b798759411ca09e53d7b8c1f42db61edb04ed8576c3bb61ff306058582c12161d0b042587f2c2cd6162b05358226c1796174b0ea4855243ee20af10460823c42e8214c10494826d42d6a16690eb485224109a0a4d0b9187b5417aa2e3f049c979cc2bfa228f1980915cd3c02172f0600875742c5e95010b4a9827baa031e312b8f65406142e0c2f060085f2439da095d0b9387c9c294e0a3b0f1d82cec187608fb04fd831ec11520c510638859c414d20aa10e928723c2c819e01862787afc3abe14bf236f85afc137e439f0f9f65806aefe15150bf2858543ef208f931cf859d4befe0c532aff830bc39da095d0b9387c9c114e14a7051d878ec2a760b3b061d82f1c3f4e1e270f5d831ed3002d4010ee7ac003a8030c010eae872542d2a1e9504ef830f4125a09e31ede66006180217c90f08824443b020be104386c00618021d5d0b6995ffc167a0a430b2185ccc3eee16410618913fc2b1957ff860085f242da615233aff87fb4183a1e7704a7824cc2c820c310ec6826342a6a0922baffc2cdccbfd55ffbf978b6cacbff1d5d0a91873b44282172704538529c1476153b059d830ec11f60bc70fd38769c2ace0c7b36189cbfc147a153d0ac19164ae5ff0c010be49c94c2c820c31387f913fc171a099d0f4e93c4c115144ff860085e8413423679247fc314410e170ff8eae85b4c2a460bfd348f9d9d2beff172f10b68b6ca9eff165f10b687ebaaeff0c010be4875742da67bdf0ff28245417e609f30ef9970fc2cea6c7f0ee28745c3d6e178f0f8f8317c2cbe58f70f4f82db4393a0c5d0b938529c14760b3b061d8761c178e15270b33831ec2c820c31049a82e3414e216a10f50876143f5a0c0304295b1fe180217c90b69981fcef7e1e11048887ca43b2e0857063899bcc3e65607f8e6f8277c17be1fdf2c7b98cfc2ebd77bf860085f242da659bf395f87fb4183a1e7704a7823fcb1ee1dbf05b6831742e4e0a3b061d82f1c2c820c31049a82632b37f0c010eae85b4c167a0a430b2187ddc3bfe58f70fdf82db4393a0c5d0b93828ec18760bc70b20830c43b1972bfae5f82bdc3dee58f7319f831dab97f64bf2c7b9ccfc2c9e0c7f289f592fe180217c90b698733c2ffe78af0f9982d9c2ece1f670a73828ec3c76153b0f9d85eec3ff6093b0b7d85904186216a1211f5ccfe867e08cf319fc2db44421433f8600875742da6513f04318318c16da1c9d062e85c9c9c020a3b061d8549c903d513f860085f242da61f3332bb82d9c2ece14e736098590414761e3b0f9d830c42d4217bb0ffd85bec847f0c7106288c772b87f0c012ccf9ce7c3f6e0c4f0f5f8757c297e46df0b5f8d80416ce176704739b04c14761e3b059d872742d7617c70b639167c17c17bdf8a97830042f924cdf062087844122215110b9487ca410ae0c710bdd87eec18f60a3b0f1d82cec178e0b670ea38271c294e46df0b3a99b7c14ae58f70a4b82db412b966df86299eb7a8dbf599f044b5eb7e2cea16d304ae873b4292e7f2f0b0b900843e661ff52fb785fd299bf645f13648252c3fe61f5b31cf859d4ba5e1dcf059b9837aa1bf34d90bee5837e2f9e4b5f0a47858bc185e715f0bff8e1b416de7a0105b697ed43c626c6ea5afc75742da6162f3aaf87e8c10c6083d0f1e9407c18fd755f8a479957aaabf17e30a825957e185e1ced3d9488504dede58ef36375c57e180217c905b68de04fcde383104ae854ec2c8217270a5382c9c154209a10b50828ec167608fb063d831c418a208a90b4e87eb42a261d530b975917e166e0c010be485b4c973e1fed060e8253c39be165d0b938529c14760b3b061d82f1c18f616410618829c41342098ca5cfc773ca73d739faccf82a7aa73f699f31cfd667c105d439f8600873b47062164106189d67e393a7a01049a9e36a8b3f0c3104d09f542b33f0a4d3ead5a67e18021d5d0b3a91c7c392a0a950b4a87a5417be0c3d254f98abc3fbe21bd0baf878c416da571ea54fc548c18a6509f0baf873b4428237810f93854ec3c76092704e385e9c125a17f505fa8278c14a216c2a84fd013cc13f0c6f0f1887db4ae3d5f1f863887eec3c7609c70bfa55c7ecaf61c9d04c651c7e1802521f046785e04c63e164f2c7b9ccbac63f17c93f0f873b412ba378112e88529c2a760b3b0f5d831ec17c23084b48fc75cc1245491f8f1887ee418e21de506288cd7afc3f1ccf3d0082db45b0214a70a9d82cec3d760c7b390f878c417c20a70b90fcdcb4151d521f8eae85b4cd7de0863063195fbcf20a0c010e4e82db45b02153b049d82c9c903f16410b5082eb2a03f15230e7682574114e153b0ed38559c2b061752abf7c31fcc55e) (ReplayFast.packedGroup 6 0x8615d088773c18021d5d4908854bdba21fd118e858570c44a5dd118e9b8523c165e0c011c188de042a76156704ae972dccaf67b290b9387c9c294e17e5060a858543ef208f9051d878ec167698110fd3827ec2f4e0c7b0afb8e9241416160b04ed8c1f5c442172f43b0b3d84393a5c530fc883144136270ff0b208d9e42f420b8cdd08fe0850441da11cdd0874dda0221dcf0476830043aba358f4108a4846152a169504ef82f7d1f4182118a47bc284182a16155c08be04530221dff237b8b6042e4e153b051d824ec16f608fb4208d994c9c19f811b61885ffb702315670a9d8b603302317c91c18972dc5362665306289784c1151d0118ee7a01858022f82163107004795c209e5183e85b6c13b61ddb0ff98582c3a160b8b04258282c2e96a7e0cbf0c7ad4ac6652d2d3f0c54bdddc2bbe14df085cbb77c315f73d7b830bb37c31ecd10a085c9c3e4e08a70a53828ec3c76153b059d830ec11f60bc7055387e9c16ce09fb04e38789c2f4e1567063db27842e1e99e10f9cb67842fca0c150b0a823e539c1d9e1c6309eca333c30bf716b9b3a847f7dc9e1840085f25428215490ea499dcc15021f090ef887224295208a91b3c82e94139deee1860087574293216990467827dc399e37813d7b855243a9267730a9d8593c3ee21e8f0ac385314aabdcae1d4b085f94182a16150fbc823e4291ecce0d170c2ec4d27682e18600875742b825c83056a67386e5fef4e10fc8a958399c3152f5db0b9383e9c36c3143b09cbfc3f22cf60f270c30042f92172f16c091bdc2a7617270f938529c12761567051d878ec16766c31047d827ec2f4e0c7b43b0b3d843f220c510b20822a43f123678e7b0c30042f9208710b18830c411521641053482084ca758761973088ec45321bb618600875742b622d810e4e854ec3cba16a70ab385c9c14760bc70fd385cbcd8627453387f82e343c6a0935045e9d9d593022aed1730826b43d822ef91b3c6958618026c31397f857043d82693b14328b9844761a9618a97830055cc208cf04c085e046f025cb704ae854ec294e1ebb059d831ec17c2a8a0f730c74942a71ae618eae85b4cf652ba610fd18218c107a1e3d0b8785ffca03e40af063f6e9866f02287d2e5b825742a7617270f938529d9d420927051d878ec16760b6704fd8271c2f4e0c7b0afb85cbd18c240af061763186180217c90eae8548cdede1f910faa87b04d2760c710bfa8a194d6e61e7d0b1882a342d1a4b93151f85b0c11521de53f4e681861002f7a10aae6018618021d5d054a85a5413be0bdf0407be0851f43fa8153d07de86109a773374c09fccce5a61eb4d3d0c5f24b96e657b0454aee862c62099d04c666e8618021d5d062985bcdc442e2a14750af685bb420a950b4a826dc101ed50110de6f687f04215f6eed0c30043abaa9a10e4c82a64126e09f776409e9ecb1ee1f790b279e8043c6214a70fdc82cec17ca0c7b248f6a68743421d3716d9885b42bedb1a18406879f4476191a1848487d541659a1a1df509eca383431d370617963dc2bedbea184ae874dc2bee216d0b67b3a863c62c6c0c750c2004180216b70bc787c7c3feea14127bf963dc15021f790f1887a7cf40216210b938529c14760b3b061d831ed7441e2a186248773c2a5ec8a0c150c25742e4e1f2704538529c14761e3b0a9d82cec187608fb04e382dec18f6665305fa87fd4ade61f5506288585509820a70d450cc2142f91c8a1df90b9c852141f0a1b3299eca36143665305978e0c321432d810a9d824ec2f9e148f332997ed37e430c150b0a823b45b02153b049d82dec291e17cf05979994cac6de721c3908305c11da8420c390eec8411da09f6dd90c2cbc2bee17cf060085f243aba16d370909dbdc9c026c130bdd87eec18f60a3b0f1d82cec18760abb047d8211c154e09fb04e382b9c3c8e165d4d1087a74133a08bd0f99822a42e4a0c5115ae87d242d920bf13c0082c542c823d1f0532784862f9266530564830ec12760a3b0a9d85eec3df617270e7d87d9d2c4216310f5892be32c4317c9063883144c8c1c6218fb687c3b0c4316f704f6858db744316410fc8831c3344317c90b69859743d3a099d0f99822a418a289816cc0788873842fc20d110c29c45f3e1670c110c23b42bedfc218aae8542c51723252ce10c55742fe6150b0ff98742c18b61f5b0e4d8754c16a6393f04de8d9630843d58105077e086189215cf0447a60862aba0ad34de0827742bba09970ebb85d7439ba15d305e9824fd7f821f6d0aff6ff062de67663180e8316c14b6165b0ff98302c2c1617f305ad8756c149614db1d248754c77da0b52ede0d256c39459bc1860ba6b03d78315b10b18830c4621d8bc18be4878c58d82fdc1051d823ec2cba099d1e949a7dbfb830c010be485eec3d8e1ce7063887e4418a20a5164c087a855382176704738539c3c760b3b0f9d8221c2a0e16fb29376a7062f921d5d0b69859743d3a099d0f99822a429f61cfb057d878ec2a760b3b044385a9c2a0e1ed9063c87ee4391a16230ef2822f44a126eaee360c529cd8de0b3b0fc8831ec18e19ac18aae82b4d49820bdd0fe9823dc3a7ee2c10fb682ffbc583080105e485bcca37a2b390fad82b6c678a1ff30e8585fcc12961e4b13648552416da7577043f693063edab8c10fe76130618025ca10be46e306145e98c0ec60c9fb43cdd98c18a97a43056182a0c10fc785c7d8e81b0c1849b85add8e8190c18e678597d8e81a0c18b79bbd0474922d8f145ca9904149a5fdcf7a0e4905548258f744a082db42ebe0c77063f8593c3d3efe40e3a0fb5042cc215610e9b82f3c10020a810bf98282c2a161ff30b058742c3eb609db0e4d8c1f42e5e155d16c78a2e4a1be0b52f6a0e49055482b54159c082db410edb541c2a0856dc11be15df05b6b890416bd8541e8a0bc504b1ee894105b685d7c18ee0c7f7f206250616da1dbef8a0c2db537020a7ee8a0c5bccf5ee0b6d053f6850610020a010f20a5203fc8316f310b6a99059c821f7905b6a4a039c830c0132bb82db52b02))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf0f18fe7ac3c650fafb70e878c2f8c2bc64392f078fadc450fa37810a9d87aec2f9efb7136ed67dc63aba97717bb887b3c17c66512fbb8dbaed8ae2307d2ebd65dc618b6095b0ff98742c3b164abafdb8d118ce8a5bb71862685b4442e20ab0f5b8f55c50ae29370e5b8c30043aba1c95054a876d412bd93719bc0854ec3e8e17cf28b185b3c3f9e17790f268d44c159e08910b58925ec39e64cd2eab8f15c460fa857164b8be5c38ae356770b6d615c67ae2f9718be7ae5c66f02153b2189665c6876ee9718fdab49c42f69c9718f2690b8cc2127f1304f88752322e31f3173188523c3a6e0c010eae874bd54e21c95054a85a543d2a1f81061e824f48d26095f75388548c98a6153b0fa38769c2b6ae18104c17a9c613c239bcd538ed1c42c2ae470c538df0c42bedf27185a182094b059d2718600875743faa6e62d138c728c2a861f430bee8796454c1dc718600875751d0244630fea820d49ac61fb4da38ef8c508e209797238c7f3d48e31ccd25319eca308e396310fe787334145ea87128ad97b6b50e315cf0b97824bc2de6d9b105a987d6c29b61ff30b058252c2db60bab0af58596da762515b2629854ec16f65fb5056988a3c5b661f430a5185f0c2c6665b70512830bc5baa67630f0e857dc738226c91d4a74ec615a61fff0417bda046f0279370617854ec159e1e7b05bda32045b664ab71597857dc129a26c90fe18528ca6c61d430b19b42c45ee1d9b18aae87ffc2cc69f3104178a1f470624b3b7b408de04f26e0c2f0a9d82b3cbfae1d6304b185d8c3cf60b7b0ac387d1c97821ecf24db857dd19020c1516d9baac442da23c904a6bb2c56901eab18aae830545b66216d11e4b7cc5a162ecb1171485f744d92171b044d87fcc2c1609db18fa7b2c610020c010be4875742efa32c9045e89b243caa167d0eda874143ee21e4904908a62c3c8216410e84876842a52b0b1fd6882573a1630bc90b32830942fb23a6d04e8824a465922d24ef98caf647cb99f31b23a857dc98a6153b05038561c2f0e1f470b5397ed43aba17e5060a823e4451e2db30fa188f24bf6e1ecf629887d94144a2bd91f2e852f43ac62fa5045e830bc3aa63f8f0fea8544c3aaa17b5062c8200cba261d05042287dc43e121e48e298c2f24440aa1310a518770c5c5231bf136487fcc3f9615ab0af285a94397260790494684c618b61ff318df85df4d4e9be31cb1887f3c399a172f15e79bc8c3a8a15f731db8a0c463019631a8ed87f3bcc630b350e97ba8c38c6314cd1bc0618c62f92095d278989343b46309a10b20668c63d267674f518c24bd6461aa318f328791413723a1d0bac6c8c7c0626c4ce918d2f04659192318eae85b4c3db2c581053c8788c2c061f33045e87f8c6bb9ac318ad582eac3fe6160b0bf98252c14967772f218c562417d1a4318be485b4c9a760b150e9282c9411521f3305ce8788c17d208f30b3c8b87c2b0a4030f018c74642e9afbd153e88305dab02082eefe8c30042f921e312010831c49e2616c10454859041342bba0f3e8d1c8cbe59a7d18e4b822fc149a695afde8c59d52aa20c45059b8773c2a5e0b2f4ae882fcc13e61df30be7830042f9216d30b1787ccc3ece153b049da37443c22091158c063747caa2d5d131c46d7463a8a15f6eae8c523ccca595d18b17b7b44142ed1d10aa285f3de3a2148f04768de042a761ecf44e8cc604de45f1d18a47823b56141d1d18a4785cbc13da383166a89994cdd460c154c0877b462bee1d450b228251511a217e5060a87b3c291e17cf04e785cbc142eebc172687eb462f9217270a53828ec167608fb063d923fc1151f2d18b2e94c845bb9d2d19bc08e0c4b96e657b04ae854ec2e4e1f270a5382d1c2ace0a3b0f1d82cec3f4e09fb0bd3831ed28a1e4d18eae87db45b020b930e4e9714ccaf6153b3b3a82ff43ffa0b8cc468f5544142e37811c188a1f42a760b4704938559cb96e095d0b9387c9c294e0a3b0f1d82cec120e0b6704fd82c1c138e17a7063daa2859aa2172f0a4785f259d4209cf0f67b678505c2bd51045483144124a0c710406829a4a6228760dea8c2e942c62099d17e8a914418e1cd51860087574152a169547d0755463eda172ecaa8c305d8aa1e5518a8aaa6446c01c551850b82cddd2a1f9518e628272372a31e316ca8cd6c418e19951939e82723d2a30c010eaebd14412f215790ebcbf944392a169506378c3443c625f1eff28c523db4a2152f63288773c2d9e0b2f0567829456e2250d3051d830eccca68bc0e328e1644165e1dcf20fb9c5dbb4a317c90b6987fb4183a157f0bbf825bc3d5e0a510eae878c418e217bb0fdd828ec3c760bc705538271c3b1a1ff50b119ca83e8a3162f6a286d146b8621640ea28c573d20a19451ce70a1d8545c1a4518fc8b260388a31d5d2ec987a4cc5a60bfd3b3a661463aba0a9d0f49856b429a61ffd3b3a6c1462a2acf911b0064147162214f30ff2828542a2a0bf304f9877cdf72208610ee7b1e439f2317c905b38539c66da0a3b0f9d85eec2df65a6ee3c8ea6442a5e9490fdc8c5b4dc922aa91049b85adc136e0b770a7b85bdc3e660b670fb38539c1476153b0f9d85eec3df6093b0b7d9dbdccca6163714e2ace042e6e08770f18ac6058d225c6f48c8616462e4e14a7051d82cec18760c7b65486a64616ce14e7051d87cec2f7616fb545064646180217c90b6987ccc16ce17670a73828ec3c761f3b0f7d87fec2df6c69164c0830c42d42b18105f48f4a38d230c010be487e443d82b1814d48c29a44e01ea918ff8829a355231dcf454872a4744420c00c548c5f3c291eb4917648854bc2e5ec1a10597857dce67e216d0fc8adc442d9dec918b699994c12760b2f0a978f9f36923152f3609a5246165e3600f248c29dc3c9e099f0a6f825fc3afe31010fbf82d9c2ece1f670a73828ec3c76153b0f9d85eec3ff6093b0b7d85f24d826d7113329826743c1e08a96c60831456e231e3158c075c46180217c936099994c3c1ed8c10f18831c43f220c510b20822a42d420be8c588c28bdb422) (ReplayFast.packedGroup 6 0xdf8905587caa610020a8b04c58752c1736085b0b2d85ac415623721206d951ec11861ca3267a8208c150241237a44752a611861ea2ca54c30042c823b810ec487a843b09f8a9cc14831143a5e2371769485e346f02153b0fa38309c164e16a70afb824bc3a6e1d570b0c87935b65208611884b2dc41416160b04ed8573db0520a2f711085cbc8b6e1fcf0a479118c9675db2985178573da65216f3183e85cbd8ae214c50f6774ca73a52172f5404916dc3f9e148f22319d0ec2d9a463ace94f88856c51ed298aae82b4d725217830fc1875dc2fae150f0e51bbf242c320c5b1c9cb0d23725315cf7494764a62b567dd756a47a4a63a6e1d570afb858658852fc2956a4828bd9fe2c4c90ff985fcc1296171b0b6db0d243d46557b1030affc52c52b629a8bba8f245c7d96298a4785f3c2e5e71130fe7820bc298a287d1bc087b3c88c6153b3bb987d1c1896563b0605a87c411c614e30ecd8230bf8530861188487584145e87c92619b8884291e17cf0b9787f3c105ee429a59d8a1f488c5c429dc148c4245c86d828dc14c28bd1591d82985178c1f3305381490bc6bcf243a6eefc970148535c2fee1d611bf6780a7ff92083705878758483b9ffc9f7a4b9f242bae1d611a527bf262aba0ad30bc187e0c2fae150f05bcb6f046211e7c9ede482de50e9287c99884875849866a4c8ede4faf2412ad9bc9bf5182003d7932371381e8e92498667c12f9e4f672416f208370beba0323c79397e10aae68f2610020bc952e4875242a921c890a4482a0411e2092904a587fcc3eb61d5305a985c4c6d7da5c98f258742c15b61d5355c482d4bb393080105e4b872412e215710514858a43aee08f72d719fb73c393bec90e97acb2383930945389d95b6ceee5bec98aae82b4c2f061f830619828cc2fae150f0e518586418b6095b0ff98742c2fe6094b0ec5b0d2481b60ae57264974d452498ac9983e8c7659fe1b2c9c8648739415caef4904a2a852569920b4d5e64c5535f291dcc98bf98542c3fe61d0b0b358316c39365f9cda64e03258492c4c9526479326da761fced264c2d3450c5c4c98569930cd61921ff30b458316c81b61ea30ba59144c16862c98d864c252c2db69ff0c864e7d250191e0c98a8591b14be66fd10c064c2d342a9a16d7492087b5b3e939b4977a4c783d0e91af49952e8252c3a96174b0ff98582c3a160c5b044d8776cc6e18749bd5985534169ad581060766d262c32a1490aa682d35f292d9491ab0885c466c2575b182e68d2617d208a8e1a4c596c12b6160b0e858292c3b16c548f6a4d195c2d45ad498ad582eac2f561ff30b058242c2fe60a4b0ac5b15262a92ae490ea47e526113e735b0e4f765279fe21ff30bf98252c2db6307d4ff8affc4107dd14985e482b4c2d8a2d0ed0a4c2d342a9aee48c0a4c523c2b9e0a2f5b24779262d4e15672db17b9274fa20a3ed724c20042d620ab10ba08add36c931d374b24759263c9a444acb24ec12429ca1ce50572857dc3a8a164504a2b61243a5e17cf0eab85cbc125ec2490f6787f3c139e28313f3d7092610020bc90f26906cc7ae24cd321718d44c2d621fc9156085aa540c26fb5059082a042fa24fdd04057e1262a76156754247612610c21d570eb0a1e2350931cd30a6982f8c2bc62782d824c74bc125eef890afb7812610021e4d2d5985ac4136a1eb56fc4c7d04b0e59f89952e9036bdf13eb8904308755c16f21d6118848282c2c1609db183eb88850f13bb8913c7b2dc37713b9710b9776e262de66f373feb7ae2646e2cb88d5c4c5c4c477dcb898400830042aba0ad36204b0c2414021e41664482b5c146e16f310b6b6a05341217571bc0854ec127617870b20a06244d92094b0ea585d2c3fe6160b0e858316c2ab61f5b044d8776c16a61d531c9f858cc9a420c735ac085b8b0313155d0569945dc3a9215490fab823c43e12b28904a58752c2e961ff30b058742c18b6155b0fad8226c3bb60b530ea98e4fc2c6621050639ad60365130bc90be4824a42cd21489046b876943eb208450fc98b6cc7d7a5a930454732262c32c4890b977d2261792092905888ab0429620c4d0be87122610020bc90b79885b5341251770ea485524118217410478b2c243fe6094b0ae585c6c125216d90eb4852c43d16098b0ac58762c1816160b04858742c10561eab0ead8536c2f56095b05a98754c5afe393f0b128cefc4209cb0985e485a2d9fe214b10626875a42fa26fdd049470c263aae16194e8493c8d4502b908ce84c20042e36089b0e4db0a043fe6160b0e8585a2c10961d4b0a858552592120a80dc84c2005b4120a815884a68242e5dc90985e482225f0120928d884c75242a9208890e4485cbca2ee9209570487fcc2d160b8b7c04877c35c130bc905698252c135609290f54be0241316158b0b058242c29b617ab12cf76827c442172ecd04c212c3c96397f0ff98742c15b60b531d3f8c6fb2413155d7e048792c72fe1d0b7ac07f0261792155d0ea48552439e2088904948252c3fe61f5b16128754c2fba1cfd1964710263aae161950047e02610020bc90b54823c456ea14b0d404c30042b021f811bc0854ec3d761f470af0b2dc34013e0f10be7b6fc47ae2f0f0dff8d842485c64b72cff8c2b4c81b65cd3139173fc610020bc90b458212c2d620ab10ea4855242d5217410590875a47b41dbf18b67a23c5fbe2307d0b6db15c43fe61ecf0b45ad3c42d620ab10f12949ec159dfdf1f978ab0c4dd76c57164b887f3db3e2082f2619b97c43a920af1279d797c610960a4b0ff98582c1296098b206d767c62cea287d1bc09118c2a76156766788734c2cc6a1f170f8d764c185da1f185e482b4c3de21d4904258312c14961ff306058582c2916094b0445821ac1036151b04c58596c2d620ab10f5185a8c8c624b570fe487da4a96e1d90f978c7b3d69e21e2505678de042a7616a70ab3b33c43f9e64f1308490b8c3d9a724ee678de7d488c69f710e696d3c650fa378119af854ec295215671a8987f3c88c6232b0e6982c5417c60865147e623c63c9a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x166d06178e0c574b2da58e8ecc57dd64b215152edb687673eb2167505178573c3a5e1d370497930cd01b286d90b36830bc706222112a3b854ec3e8e16a76aac61b662beee259592c8755c54ba45e35c6c885c558b208010600875746f02153b04ae87d1c2d4e17275aac828ec2aaa1d5569388731c178e08bd0b2085ed414ea162105fe82a042b1a1f1110776e3662d9e45e3562c8de042a76095d0fa385a9c2e4eb559051d8731c178e0a7552ac603673fd20ad2ffacc316c11361ddb2ebd67d66145e15cf0e97874dc125efb590417857dd76b2ed59342b9b55c54ba6dd6fdace6d6576b3082f76ac8755b36b31f310b0c988dc105e5a370bea859552231d359def4b44646212d618d1acc2f2415a616650b5287a94125242db0b197b5666f02153b0fa3ac1448876e958daace55643f69d559b99ba55661802b8590eae6956618021d5d0aaa87554117a16410e9892c43d2b30c010eae8de0496763831143e854ec3e8e0c27059385b356cb208bd1fc785ff43ffa09550bd6859043f1215a158586d96618021d5d043e829f43b6a0a350b2087e44d275ba598a8a9f54bb4b337810a9d87d1c180217d52a6d8d7b47609b259aa3a85854f6519259d62cb8966122a7cccd12cc24546c020b670fb38539c1476153b0f9d9056b58b31d5d0e4e879742e4e08a7051d854ec104e1527055387d1c2d9acfa8dc2cc72742faa73e32a6d8d7b42ffa16410ad08e7b360b3b5190a79824542a2a360105f982d9c2ece1f670a73828ec3c76153b0f9d85eec2e8e15a70be3824ec2df6eb990bc6888430f33dea95ae87ee661002da810540a74252411eb998e97874dc145edd98c5ccc75142c3279db4eccac7a47e8a16a30f5187fccf496171b3ec477666125ead98ceccc75146212c348d6ccfe6642af20b790be7b96643f9eea3111b879666166a148f50cc97b6c46e1f999ff4caa66415aee6312349baea35333148f70ccac664bdb61d56d8cce4665d4621d56c8ccde1dc2dade199b6098755b433360930eab8887c2d9dfe998ae7b6c6590329099744ca4a652d32148f6b4cbf6a4181dd699acb1857db2d334cd320d9b732565d22a5d58f4b9da43fe6096b2e8285c6c2db6160b0b2d87a8d8fd2172ec94cc58642e5e1d4510b6b88853412d92967f89018ca2eec34951e4875243fe6ae0976a485a8c3d46171b0bcd85b6c5afe557b3fa98a37c9ab5e899860087574152a16950eafbbc659c32eba8c84cc30043abaaf190e4a82a542d2a1d5f488c8257dde33154d7c8c6bc671a321619738c87f3d84923d7104a2b25c3ce330b35670c85cbc105e1d45221d948dbb63308610be7a3464621217f304058282c2a1646c519b09a715a2321ff306058582c3a161f5b0fcd8276c39367f530b9763466291e5ccd0afb6d46722e2f8a90624874bd28d217cf0a47b8463f23387e92669906cdb992175159748563454ba1ec32e82b9da3a233e0c90aae644663e9a39bcf08cc2b4d97d2ee190619828cc2fae0b79653495e73dc33a7e92e966b866147615bae70cf206549918e19ce0caf7a55e92d61984008557576e20ab10a6882b44b0f682190ff98316c2d4646310ae187b6c3bb617dd06058742cbe661c8b0ba5aa063043308010bf98522c1296a818ce0cc200415e609e5183e9257576e216db0f6d8776c3fe60c0b0e8585a2c3916174b05588534415a2a819fa4482a0390334c337ff48279460fa16db0eed87fcc3a16168b0ba59036bffd30ad362648a9753fd3094b0ba59144c3fe61d0b062d8776c9fa1d7e98a909b5eb2fd31f430b1c79fa62b9e51b2d3f4e4904e225c7e9c4f4855730fd309e5183e85b6c13b61ff30b058282d63d1cbe991b8a95a410c2b3690eaba47a4188a1ce50572874dd9bd2f368def4c5a2c3b161ff30e858256dda91cde98aaeb732563d21ff30b8d85b6c2b9e0a2f2669a7ba5ced2096b2e828582c2cb61ea30b97a27a6d2ca77850bee6c7a62d16166b73b4647a63a6e0a2f0ae7b1da57dd21cc56f746fba73dd2dee9da34bcda33dd350db0fe7909cc83663d712669b73242ea216cf04179e9ec6f02153b0f0382d1c14ce156759748a9742d62d4e92a3dbfaa365d308010aae8252c2a961d4b0ff98302c2c16166b062d829ac11361eb571e485a8c15fa1f2105ea753a62da616b10e88b9da42cd6096b0ff98582c9576165b04ae972dc159e1ea30b9387c9c394e1e43051d878ec3e7617fb05b38279c2f4e0ae704a3a90c43bca1fa5043287ccd0c622d236fd479da6136aaaa90f5a71da613ca307d0b6d8276c3fe6160b0b45859ac1416e04979b4ce0c5fb51b3698aae82b4c2f061f830619828cc3aee17d765348728c127e0c5b04ad9a76c3fe61d0b055f85fcc12961d8b4fc4695a6c8ea0c450b0a87314118a092f0eabb25a42de68a70e4b4c28bc3a6e172f0f678573da8d255db39ce8a9743f9e2b2f379b9b75c105d9e698ad585eac3fe6090b0b8d8796cc4a5b6698bf98282c2a1669c50ff98582c3a160c5b04ed8726caaf59a69855c82a043a825c2ce534c557415a617830fc1875dc2fae1ca3062d8596c12b627af0ff98582c3a16096104a5825ac3b165d3504da6d1a62e5ed4698b799922328d3178d1bc0854ec12761f47061382c9c3b4eb7a90eab7a1a618020a0904e485a842c8291a10b60827042b820a13349d85e2447621e25130077ea705c2693b43b082b0c7a5dcfa9b32b9ccdc2ffa6a74dbd4c7935c7521cc575d48523c3f9e45b7215d9658c887616cd3e9b7aea618021d5d0a9187254152a0c3d049eaea0412bde3a98be78523d0751c3a98aa8af6a3075364757ed4d658c3f9dbda98e92829a3bb530c010be48548c2fca0c150a7ca16a4139216a104c4877841152c5a98b60829a30b530c010eae85b4c3d8216414a5487d643a6209a10b7c965edf30217f10b1187ccc3aa2d981045e7faa6159e17790b6777aa62e5e89d115e77baa62b360c5b6a5473aa63eb608db0a6d87fcc1816160b0bf98252c3b36098b0b2d9036c9576d4a8cd54c7f0c2d4a1db8d554c20042d62) (ReplayFast.packedGroup 6 0x1d2f73fc61e1726720b7b0a9d8de043a5eeb858e9b828bc3aae8b85ec029c44be70b08616d82a261429e60a15048a8d8043ece153b049d9994c7ee2c98515e7ad6151b0b1c9d0aa68cb836b0b088f04978557415a6082f5b4287f4c106608f70fae8274c106ece8505ff726161412e684c4c2f06147ee2de8565fcbaa15190a0c45438270616cca6be05049d82a747addde858447824bc105e1d2f5b4273a16a37a1f5b6c42b3aa36d0b15cf0e9b828bd3509e685860082dec139216a10bc4a101413822600cd42e94e43aadea85cffcb2fe47ee2e885052e85c9c3e4e08a7051d878ec2a760c3b0f1385e9c16f68c8566428af3d0e09cc858aa6ba1a3190b155d0569877742f061f830619828cc3aee17d70ad7933ec3945d8858ff98252c54b9e8858b4e82a75410a153b05bd8249dc10a0a09538278217d60a0c00d042c5f242da61cfb0afd8229c3ece16e71bc0822a43e66389f645c857d43f660c131fb8a9c16579e092f4382c74bc111ef3f9582c76c1617e61cc579827ac16139208ad0b50970c50809f305860085f243aba16d35302af8149662153b049d8249c2ace5d930e4eb44143e6609e3052e8a6442e4e1f27053e828ec3c766b73047d85fec15ce1ff106049c034fbba08a9420287794c3c5d105b06d82d9b220b1d5d04f18a64411a60a7d0f96824b37c0b16d33329830ec12763831051d854ec2f621efb0e7d87d9d91721f32d302c5b4c3c661e93054ea6814adba6652cd02cf5bc180217c90eae82c9c2ace5d934c289d9d411a60bfd0ffe828b43f5a0a5d0ac485a842e4e1f274202828ec3c7616c1047d8a8fc13f608a90ef2829a3080b0c01227b87783700b3f717e5c760174a723ea30b8d8226c39361ff30b058742c2d161d4b0a85896853f11c005f01887f5b000be0310e6b7ffe6156241230a68961eb3ff314cd6318a9fe42a767e6f05bd858548ec5d7f9e88c896851c31e7f98622bcfe34ff314cd1ac79994b0ff31d5d0b69874f4188616430feb853350541cbf9ebbc9868d27f1f3f98b978573c2de6b678c9fce3de414760c3b0bfd8241c16ce17cf66fc777e62f920b490ff88eab43b59cdf98be4a7be4b7460be564fc829743e4e08a70f1d854ec13f6ae7904548562417d21531469c727e6180217c90b4e822a43fe2ae790f64857ec171208ad0a9d85904124e5c30cf7cebde42c2a0be5040a82314399208c90a9782cbc180217c90b69ad3e559f2169d054e822a43e661551573c82b0c2bf61dfb05fd854ec16761f3b05038249c2e0e1ee70b9c9e3f413820a58d67cc5f25c7722ee11257822a369f3152f060085f2413b2b0f9052e87c9c3c7609fb0583ab9e411520be90550859042d823b50d87cc5f242da6169d054e822a43e661551573c82b0c16721dfb059d85c1b5ef30b2f0a97aade31ef317c90f7d85c9dd6f1d7798be4855ec3af60b7b051d878ec2a7608fb04fd8229dd6f3ae7937d16ade6180217c976bcb8de414ba169d68bc822a3c6f317c90f938229c3c76153b04fd82ded5cf2df38f6bcc30042f921ec105a487fc41152169d052e85c9c3e4e0a3b0f1d830ec2a4e0ae70b208268415421dad673c8e784145a2db0e8bceb9e43df609fb0afd828ec3c76153b061d875ec124e8e7904e46b9e63fe2c3a8e73cc74956d718e7985c4822b568a1b67985698755c3a6e172f05178523c4b1e1e4d529c831b4a87a6d570417830bc54ba8c7912d085fcc1016d1195b349a7148d8a1ff3060587d6c3f3647537754910349ca58c79860085f24e2261c9d31908e0c412ba61a332bd8de04f4f6287d116085c9c3e4e14a70e53854ec14761e3b059d87cec3d761e07054385e1c124e17fb04838279c3b7609fb04e385e9c15ce148704a3af6e48ec6161505f28205517721d3105988590411520c09318162ee62f92923171dc8bb85c86208a8f1dcc30042f92155104a88f2bc1151bdb9c8dcbe6e42fca16150bbcbfaa43db2dda94bb88efc42d461ec305c6965ec126a1cd8fcdcc5f2563720be5040a873241192923105f4b0ea41151b1b9f434bbae43d9d91b9860085d4415420ab10ef089c8c2d8215c10f219a4ebdd73d6b9711ca4ae4162a15515b5cc2c9473c1d6b9860085574159e1ed94bb887a8c2d4617430ea187b0c997617dd063c829e42efa1ea10ed287363257317c91770b88e411523df105f47f2e62da61f317318a7ce42a5e172f0afb8523c18da66530617830ec12763831051d854ec2f621efb0b93873ec3ece309f645cc5f245ade169d045485c95d52190b98600875742da615230b5082684e9ddbf398b6082f83be7360f504e467ce6291e152f589c6bce615a615650552921dc2c65b7398f36ba8c3ae731d5d0b698548c184e0b270ed38559c29a60c7d0ac1858f43ffa17ad0fd685b34153a09e31a3664ce6d9ea5ba2f19cc59b5b711a3398a9d82c9cccad8339860085f2417e21dc11f18674e6180217c9061d823ec9ec58d398600824ec16f61641060487b23ca73365d2190694e790324c3312d0614e62f1a22110fe7b64e63c9a0a4d449c8585592737b290eab624e7a2721d57589cfc8e42bedd1398f36829b42e5e1d5726299456c2a7615672fda91bdc2fca0c150fbc823e42e4e1f270a53820bc185e0a3b0f1d82cecc346657b0fd3827ec2f4e0c7b4e70728e63a962a5d79547c8e6f652161538ed748e62f921cfb3798788e62da61de504328cd7cfd3a1f330aa88b6c415861e2d349d730e63c4662d2c61cce0c46f02153b04938559dc0725b29220982574c346657b0bf28305411f2166f0b9387c9c294e0a3b0f1d82cedf7b1e0398b6985d5c13ae632104ae872742e4e0a3b0bfd8279d9fb3c451431887ccc3f4a0b3104f182fa4532208d30e56974ebf7b31fa704fd85e9c18f6f4e0f5ecc2cd587b2cbd98b97a2f66169ab3d8f9ecc2fcc2e5db3d99bc09178c2a761f470b53b71c387b30c5346ec825e42af20b4d11b885b3c964259531cc863766169aa1d94cec820bc6f0238310a9d87d1c88760c2f0b36a49642bed99d98b3a916dda3b2)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17c9040485fc462f184158641ac1643cda0c6d7e5c8275bd02bf1450b1b6a0562aba17dd05419d36c2e35b01591b8b40563f9e90158eab824bc179e8b84e00ac742c2a1625a162a26ff97dfca16d6eff2c30bc14da15f6f7f2e1f25bbc9afe58a698734c2b261e93339d6df9616f2d80530d965f9717ca1c9af3f2ecf942e9a2370e3f2d0a4c164a910514c89f774a6420a5cf5f2f1144153a60db04f362f963a16449361406cf96182e0bcf0497874bc3f9e15cf75c2bf7963e6247dcdef2c55343e7ddde58edb828fc113ece18d6f2f6c15ebc9cde58f26bc515ebcb0c010eae85b4c2a464bcf1c18854ec16f60c27059385a9c3b4e15670b66a6145cdca66712549825742e4e1f27051d878ec16ce09fb05739c14c3e667ddd0ac18a6442b261ffd6b9c988f41692c5a8f372c30042d3a15897ca8876b43d82da30ed72c7935e28a0c6d06176ab962bee151969728285c166e5ddae972c285c166ee2e59418a1e6345cbc3d9582c70b96154290b8c172c746494c5fce585bc858658a91dce5860085a841091ece5860085f248c7617d5332b9536cc9e60b93055082ba41091c4e59c1892f3cbdb6153b0fa385a9c88c67336d472c300417e64bcf2a6d854ec3a621f470b538590488c615c10ada7fd97d7b2b058dfb2c320d6e71df658eca8d1033ecb16f30641b732524828b98c7b2c74bd0ec9f7658eae82a743d2608f305118c3042ea5c765fc24a62930ecb080105e48918d72ca1d65047282b9460faeb252d598f49c2db61edb04ed8776c2d621ff306058582c3a161f0b04258722c1136174b1f51a38650aca1fc90b5485f44164255e2c2b2c20057d4a0bc8dcb2ea29512c9d965cbb8975ec8af60ab1293d85ac312cb082f0be78523dcf4a086d7e928740c19063ea30b8d8226c39361ff30b058742c2d16084b67f88752c2a160ab10b58b0724188a16450e88951ec2a5e16d30ee785b3c2c5e172f0f678273dfd520acf0ed282fcc3c4ac865058a85e747d8208fb0a7d873ec2df60a3b0f1d854ec3e761ec70f338739c2bce16a70a73b3e943ea615e30f998788c11e5c86586238291c2c8e0a3b0f1d854ec120e0aa705b382c1c138e0ae70ab3b3e943ea615e3246873e963aba16d30ec98264c117ad9810f9979e975d4a0c450f0a82454102a152f0ee785b4d9d4a0c530a6285b3c2c5e1ecf04ae85c9c3e4e0a3b0f1d82d9c13ce0ae754d2a96947d4608830b8d9baed434a1ff305368556d034a1ce2d2d2c5b4d98721f330fd98b6c43c860acf4bb887a8b534b16d30b31a86947d46b9290536830bd98726e92d0d2c5b4c8f7681a58459b30e43e65bea58494876443ad217412af16ba976d4acea59fb885cbc3cdafd24db52c5b4c17e6152f0b678773c2c5e9d250a9d8249c2acefca57e92829b4185e1c9d042e85c9c147608fb0bfd82d9c13ce3ec167ec7f2963a063ea30e698534c2e361c9b0ff98742c1096150b7252829b5c3e1e4a5e7f8b07242c8a1ecf04e782f8c6e85d8a58536bf493314b70b71bc07a2962a9a16bed452f8495a6b1c8a5c092a8294621217f30ff985a2c18b6eac4d052c5575024a1f430e48a5dc4154616b10fbe85a2c3d1617dd0ff98302c3d7acf450ae5875ac2db614eb14518dd9c2db1db25c692974855a49eb258eb28239415ca307d1e938276c3bb6160b0e858282c2e963109263d7f49685c6dcc960e4b09233a4b08a7385b825735a4b4c331884b13231a4b171b044d8726c3fe6160b0e8585a2c3a96150b48927e4963aca08e505728c1f47a4e09db0eed8582c3a160a0b0ba5a4496621240daf092cfa8c39362c4162a2604963f96082b0ff98302c2fe61e8b188492aeb9c4b1f430e48bd897b44afc250ff985c6c2db65d211391a1095098af2c553a27689610020b657e1287fcc2fe615cb0b8d85b6cba429ff133919f40c3c429a690b6c7f0962d16fbc542127709618021d5d0e4a82a5439be09df0eafa446412bdd425849482c4ca226a425cde48929c130984258400872c42d621e2136bd8750416829fc50ff987f2c11d60c5b4bf49f36c154616d90f0685f2c18ea1d0b0fb567f162b961d6b0b6ca5fa410560c2b06058742c14b61ceb05519f36c3c1a0c74fde2c20042d161fcb062d8d39c39620aa3046882ae4daf61d414bf464f1617920ad346e2bbb1418ea16a50f52824a42c66149105a1878742de98dc5840085b443f861cb10558852443e226d7b0a9087485838a1ff30ad58316c1546157505a19cbd4ddb61eeb0b328742c125646e2e0e2c2f24129615cb0515824a415b29aa8f762c2004179215e57d62873442da208d10494831d415020ba905a0903d3f58b08010e588aa043e22d7e8f562c7d0c39220aa32bbd872c3e58b0bc90569859942d4a1ea50494858cc112217434662872c4297216b90f1c8ba3415458cc58f458762c18161d0b04158256cbcc61cb905516131617920ad30512830942c6609290be18734439620bd9041c9fb04578a0aa2f062c252c3a96174b0ff98582c3a160c5b044d8776cba425d7ae7a2c5574397a1ebd049c6dd1618021fb50bda8208488e9a745cf34857938e8b092f0e9785f242da6d80572a287fb4183a14bf06008553418ba17270f938229c14761e3b0a9d830ec178e09c705bd857243b92b5450b2087704dea1b5458600856842f42098cf2a2f8965d70a6474e2a2c5c6c11361ff30b0585a2c3a962a5d7ffc6a516b99a70dd30a69c14be28b1ecd060b8773d228b152f79c2a8965b88afa450e818320c110617034538bfe142aba0bff0aff85bdc299eb8050bee828dc39362c4112d07e917448aca4504978223d60b2b80563c27291726720b7b0a9d8de043a5e088f5c02a8113448b1cc530098223c3a5e174d5022771162aba0ad30fff8223def0a0c530e629804c2e9a8045582ca81142fa61fd30419823dc3eba0add04e98774c106e1d6d060d8586c3fe6160b7022c5fcd9471a04584978573dd70980458e81bfe172672157b0fbd828ec3e760aa705b38759caf25f7858497ae0147ee2b0590ae7a1e158f0b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x172f041785bccba42171b0f8d8226c39361ff306058582c3a16168b04e5872ac3a9609db0a858a974125240db671282b3c3a4a0ad30b6997334b6060b1504528769410ca09cf379187ccca22608b30b1982c4d4849f3b58b97874dc105e16f30f81974842e361f1b044d8526c39361ff306058582c12161d0b0b8585a2c15961f2b0ad582f6c39961cab0ea58276c2e56150b152e9036d9c4a59e3691c830bc2a76093b05bdb7aa43b9215c90fb887c2410020c0105e482b4c171215892e4685905282a1e410f67876643ec2f271455aabce42a421e210b19824a472ce0984c55ac7f142bca17f9579c8edfb256bbcb50447965742f1a0c170e9bac053796b0b4d386d772d63e620b2f05e78523de96a71dac65aca42495a5f4b5860087574392a0a950b4ab62d5516a1fdf0f1885d35dd01d8b584af91a4dd4e1e8b58be799f73516b0b354d9a722d610020bc94bf28552429121c8931b9782d6e6e6095d049685c9c13c637bcdf9ac2de5aff23ea3600a8726b5e6b0b796c0273cd7cc623ea30e4d9924cdd75d735ceaa85f432e6b0aed78a279cd618926fb51b89b95530e6b1645641ab0a03766b086d382976cd6128a7772cd9ac314c2de60c8304478557415a61fff0517a58d4134615a30ed185f4c10660b970fcb823dc39ee1f4f042f8777c16fe09ff0fae82b7413a61dd30e7fac4d4161e1519449a820ddcc62086d7eaaae013126b0b790f26bb553626b1d450f368ace4a37ae2c10fad8536c15b6b0590ff98582c3a161d190bf98262c3c9608370f26bf3932c6b092f7d1a87ffc3c5e162f7bea7e8d618921d450f36a50d5c46a0b790f26858643ac20c172171914853ec9e2358fff8595c3bce0bd70eeb8735c186e0be70feb8795dd06ae43505b6a0325292ab058ca1ac7cc57ec9e43585e4bc0d42c320c190ff48275c29ae859504947a0d616f2bf650eab720d62a9216f110b97c0d73faa9a097110b95557faa09d70ef3a16547492d594dfeac7934182ed468cfeac245c156ed1490a6b87935b251f7d58fe7919ec3b9ebdd505bc854bc165e17cf71ea82cdc182e148f050bac16418da15f706178755dfaaac185791c78f5610daa3550eab70f5610029bc93bf982a037bab15f7050b82cddd5aa0b2f060b85f3d73aa85d50436a9754291edae4d2eac523de28aaed4c2eac54bc11dab058dceac7934149a08ed58ea85d3c2aae0c4f46c2bf2e363abaed56f6a87f5c2d7e87f9048a85455cdaa6cf54f2a77b5760b2e6d5712cb64e35dabd6d5582ca105418dafd5504eb75b563f7e0c6d600279b57b5aa1fd73329830ec14761c9d69ca76b56706266530eab7ab562f1a0c17516a853dc3f3e92d50ba6830db25abd8050aa687afb45abef5543aa824546c021f9d05b385d9c29ceb059051d878ec3e760c6d0b138749c2df6e8d56c6aa83557eaa0b8f48a276356126ee815043b7a35618021d5d0e4a82a543d2a0c3d0baf854b5bbf28f14d06aefd55228aab550ba68555b7eab164f7eaab6b9413adef558eae874f4167a0b7705cfb1d55800a086d0636bc5143f7dc755ec02ba2930eabeb5505c782c7d06aa086d5e647ad56291ecb54d5aaf60144405cb55c9aa826dda6aa174d056b74d57b00a2922c9aae0d5410dac354d1aac7cc5c061c3558ba6ae55306abf1456e0a7f5566c02e2592ea987d9b3aab0b2105247b557b2aa09530fad8536c70de1ff30b0582585c089e555840082f2412e215716b248595b72ab08ed708c7655610da1e6d335ebc514161dc955c70cb44646211f155db3489685b2ca171b044d87fcc2c16168b0ea5931eb7cab16190eb0b62933cab1d4d532a970dc2f762a4142087d9562dae09d704ab829b5ab01e6558ece9f34b4cab0c010538859c5e4aa0c31047d8590414761dc1343b729562c9a161956927c956180217c90538859c42c620c31101e709563b9ebc54c12ac7c8dd649fc558b79a5e5378abb4550a798745417e6f3d94bca858bc3a064b3ada2ae51543c2ab854ca2ae41542c5e4b3b062985bcc3a069794dc2adc2dd40aa153b062985bcd2f2a093b0fa385a9c3a066bdac82ac58bdc852172ed02adc2dc2a766b3b0b977fe562cda5d210b8d8726c3fe61d0b04258542c62121d490b78a74232f2b162f63ca79e5618ba1d15042e71e56179e088f05178573db72b17cf79ca831143a8a1dcf0a47aab93e72b1d2f0ee7a0e53a72b1727062e64e5618020aa10f5087ee521718395c6ca825e416f20b375e4a8523c46e282e570ca63656291ef695059bb0653ab2b080105e4b6a043a9255770aa4616562aba094b0ea587fcc2c160c5b0fad8226c3aa60b530eb18e4fda46217dcf0caf3e446c027e6ee0cae52546f024b3b0a9d87d1c184e0b270b53910ec2d9a9b14fb4ac305c125e0b377d4abf2542caa949532f1be253f52b8a954a4a8e0c5162a15f70b0cb7c55e9298a95ca4aac16470628b150b1b859b410ee16557c4a60a562a325ddafe4af7255792b1d190eab7725760b23831458a97b6c12ae166d04eb7d256185e16557c4aa52563a2ae4959f60823ec1476172725297e256180237811c18854ec3cf6097b0fa38309c124e0b270b539d0ede62a1c9d670a85a842c8216c1548a77c562cdaaf1571108c4235e2b166d7110bee631e2b1df31b0082d9c1476157b0b138219c3b92092d05048584b762b15f70a8caac53362b1d5d0bea924db562b38310a47a2c56b2c6a2e4f98ac30043d821641041a85a841542e9150b2a9d0ec2f921d5d0b698727473da8d8512d28b624caf66321043e82034171a1fa90eb9854254c2a1f330ef2bcb43d22b1c9d730a6a4563aba16d32e1888844492a63210e5682574ca760c7d0b93876cc117a0a3b0f9982ff5342a2a3ee70ac7575cc2a743b124a85f5418fa25a4f30ac5b359d01a6158be4829742e4e0a3b047d85fed46919a158b6985e9418ca17736e728e7b3e42be631056b6c857cc621656e90ac7d9454ba094b05a587fcc12161fcb05e59a883b82b0c83582c96af4cd7a72bd0636a105410eed8055ef2650561802) (ReplayFast.packedGroup 6 0xa7cceb16c28bc3c9a25a11eb896acc2d62527b7f546e8b714e2f42ced16c7c8c7d4617cf2e5dac8b514e2f22d85a6b50b3645ba22d30498755c3a32c4e4d116c200417920a2f412abe494621216b10558a15942d522ac1331d7d0b6ba5a17cf6a16f9f343e620a1770168305c2b9e088f6416ba0b53a9a1fcef416c2cd557ea15f6e416c31242c32cfcd0e9b824bc179e8fccf016c5fa42a3215cf04478305c179e1d370497857dd1f9acfcdf9a687f3b1f9b0a2f059a879355e6a1d6174a679f36142ea7cd8ae78305d999a0c495e4ab6f374e9a17e5060a8b6cc7a1e50130eab88a3c111e0bcf0e9b824bd2c62ddcd0417829351d99ddcd85178d6c5314a38310a9d8559d439a0c2f6ff2ad4643a063ea30b8d8226c39361ff30b058742c10961d4b0a8589b247492db35439a87b3d8eca09ced0e6c25742e4e1f27051d878ec11f60bc70fd3827ec2f4e9ce0c766c20bd159a98a50a9d8559c8dee1c9d57f285c9c14761fa704f39c3fc82a6e6550b18a18c3159b0a2f0617b7f956a3208831f5185c6c11361ff30b05823ac18b60b6b04ed8c1f59e99cccdd5a6a9d34182a3d0f0eab8285c2beebf4d25e7854ec1802093b05bd9994c3b9215c970668d6c410e215a10b20897450671e0cd86009df443b829d39570c82d437e9bb0a163188e0c42a760b7b2b1b73d36145e1f430aca82a8c3f863025063a9b36b4e9b0a1754a671d3610020bc9051789b0411a25fbacda6c28bc2eeeb7e4d5a6c54643a320956c5a6c7f0deb19f34d85a6ac3c47d8270b70b7d854ec3e7616a70ab38539c88c67052cea6e95342beded4d8b53b65335a9b1f79047cb4b431a9b178d73f27d536298ade496b869e7d32a9b0c010f6082c234a9b1cc5386d715363d761f47061382c9d55e9d94def249618cf3e9e94d8517a3d93529b088f05e7b36342af21d7905bc85b9429ca17cf0ae7a05379c9a23710b6782b3c105e0a510a66ae5439c9b16756b2688dc4291ee70ceb26c2cd4149a092f11b88305c291e16cf0e9b82b3d949a15f738adba2d3949b0c496a26b9f943aba0a2f1bc0854ec124e16a70ab3ad135bfcab059679a8740c3d9e14d30e698780c6aa5b44dc42685b4ba89b23710ba68de042a760b4706138249c2ace16d30a4785b3c159ec04d4426ed034bb26ebe5344598c8410c2c7e50f99701363aba16cd6ff2b3e3560b214d50e81875f439a5cf8d851785d346f02153b049382c9c2ace148f0b6782b3ddb1ab059679a8740c7d461ecf0a698734c2e360be30f1285f8c2bc61ff313c194384185e084b04e7821850e69ed8d8b69b82d5bfc9cd8d8ae785f3dab19f58d8aae828bd44e1d58d8a47ba6332b1b0a2f78aa8a97412961d4b0ba587fcc2c161d0b7fac7a6374e1af88d0fe7726362aba0ad3051785865f24a8d25652ab2295d51a9f0d188485fcc10160a0b0ff98302c2c1615ab04758316c17b6162b0ea58772c16d609db504682b644142e08d540a7aa362aba0a2f0b4587a2c2b161d8b0ff98302c12161d0b04a58572c3ad616db0a7585f6c2f56095b056ca82344142a8150551853f41686295ed246c28bc3e861c91690a7e236e1061f470b538559dbc9279f5223182d3503e9f08d8b67a2f64169a17d554727823629faa10cd046c5574145e1cbd055e8dd9d46b215e4cf86c28bc2d620ab1136087c44292208d11ed075c363abad0f10b6979c3696b61fced386c2cd59fea890d04978305c3a6ea30d0430bcc3560b2c30d6ff27cc367d461c9b0e858542c4b42c938d186fb435861b0c497e8660c379bcac744fe86f9f9583eaa9450e81b9f43da1b0a2f6ff2ac1643a063ea30617857dc2e36089b0ff98582c10961d4b1364a1cd4139ee7e505c99d8ec6f01890d8f66a47d5c41a092f060bb04342beda10d99f793a4b821b8e0d0e9b828bdcfca5fb50eab858655e6a8f64e706ff795a0298e0d8400828bc2cc215610eb0874dc150217f305058542c3fe6160b0e858316c13b61c9b1f51881849866e7e9461c820bbc41bc20d70fa68837ce6a1656e106c305c2e9a37810a9d824ec3d7609270b538559da81ab0595a06c740cbb25d40db19082575766a17270f938529c14761e3b059d823ec398e0bc70fd3827ec138e17a7063dabfd414eadfd1387f8727599ea1e8d0b18878d534628630d7faf3a8518c1cff58bc687934149a37810a9d824ec3d760b270b538559c182eebf5582c8740ce8a5ebf5e5faaafd75bca6474e5faf7f95b2726ddb1ad89764c180217c91e08872742e4e1f27051d878ec11f609070e6382f1c3f4e0b0704e385e9d6deaccf5053a82a843c6216310b209c3fd0c6208a90ae087a343d2698513369852b5ae7191f58624a5cd3c3ebe7e5371d8de0383ebe7e556f2607d63aba70530ac982d9c117a0a3b0ebe85c9c2b6a0aad0f2e6dbd6180217c945e08727413b282f50b2085b041382fcf50638bb9844e01aaf586008740ce87616cd0e4e85f543b5a15b50b50857042bc182f5e17283003f9eb0c010eae87b042b82b1a117826b3d616f2b4f4e67ac3005b2a2759f5f9c6d3d6145e164d05e7b2064ba42171b044d8726c3fe6160b0e8585a2c3a96150b4fc4623d70a72b058f87ac2f24145e0b030f81974842e361f1b044d8726c3fe60c0b0b058742c2b5608eb05ed8272c2c561dcb05b58276c2a160ad949e28799416caaa310f29beb14604a1d230e68856cc3c3a0928e9baffd9526eb1d030eab9824c8bea153b049d87d1c2d4ee970cebad748444e215aad6bac74dc18021d5d48ba85c54392a0a95058b87b7c3bbedc250fef85bcd62eaa97523498e6f352eb0a2f05bc859342c32db24d8bac28bd34ea080ec8bac24bdf4ea1d2f060b857dd92721f3105bc858651cea178d612a916db1ceb0bcf7b3ac28bd8cea8d257c9285cbcba42ca54e33ac20bc3e9ac254fd3ac28bc18921d2f753a669d6125eea75ee5a82cbc291e17cf495a92b4c3a06088f663a85e346f0238310a9da32d43aae1f470b5392ced32e1cc7585e7a32d4166a4b3b0e9b88dc43aae0c1779da852a41792))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x815d840082f243ffe0a2f5d2e825c42ae216b70b3b825dc16ee14f7590aa8d557b3ae735582c854642c6dba5db62682cbd08b99a5d840087ffc2e0217e70f4b85e5dc0b9b25d860ba4973a4bb82e50ef3649763a6e148f662e82cbc2a5e0b370be787ffc2e5eee9d0f176b1762f9ea81ce62ec7ffc3c7e095f0a9f858fc176e0b3f482e691762f9e176d640e61177c0ba095f0a9f8527c2c7e084f0b8ba417416f216d70e8ca0e7560b1905dc1ceb2073c0bba8b551aaa3e75873a80050aab8779d800a1dd7406488dc5a7398f9d851782de43c9a0c17579a8523d973a1f1f0e6f8277da6aa839d49ceac1642a32080ee5cec54bc3b9e162f3889b4e77073ae39cc9cec31251b39e39dd82c878553ad9c39df90a8257b073b1fcf7eceea2d5aaa1bd9d840082f24145e09710ab8a88350c418d9d8b0ca3f33eb3b1dcf0b9782fcd633a0c495e4abe675cfcadbccfccec5854102a1d576ff291f746f02153b0f5db8074f651b19df3f2b53b3a33b0a2f684e9bcdc166eb69d0a978285d5d3a177f0b1fbba762ddaa81cd74efda75b23a0b2f440e7da7610dafb1cdb4ec28bdb53a1f170a9f82cfc2c7e173f540eb2c75efa9da9d8b97b2275293ad29d0abf85dfc121e1eed540e74a77c53a086d458e78a77b23aec9d0e87a9474145e086104f0b20643fadec9d8517a2075923a170f04308278590320c36ca4ec5f24145e1f290ecb8215c3fce1eed788e8218413c2c81905f372277963a0a170597854bd5039d09d8a7985bcc15ca09e50b9782cdc145ee71d0f8bb1c7410da09ed12be873b5f24af6550e8c85d353041e71d8b768285d8e3bd91d7c8eb69b3f63b0a2f458eb29557a3ae6316aa8b2c763a8ad51cc58ec28bd063a172f545abdf55ca721eed5ae89ff5b063b0a2f2f2d895f37a3b0a2f652abd47429da16ed04ebb9474146df51d85179796c2dadd51d8517b8ce44c7de51d8ea2b8ce34a3b152f540eb2474167df91d8abf85dfd5039d91d8fff8767c2f3e0c5f450e72476165ef11cc48ee8ce53a49f11dd10e8573c3a5e092f0fffa58743dcaee1d0a8b8745c3d6e8a1d0ecf7b876d89a0b3704478305c179e1d37050bb69b32c3b1fff6d0e855e43c5e0a170ee782cddd4d9da1d850b8305cd89aaa1d859bb4875143b16b70ec785c7d5039d21d844782f3c3a6eb01cd10ec2d34d899c21d85178759411ca0ae5183e8f49c2db61edb04ed8776c3fe60c0b0b058742c3e16084b0e458282c2e9699acdc0ec2b4c145e16330e719e083503b162f640ec773d103bda6d2e96ac077cfda0c494bf687f3bc03b0c010be48257599ea17270f9387ac42c620c31051d878ed930208fb04fd87b0441f197eddc76b55b3cfdb467b6df687f3d77da82950afb6efb784aa082eedf6f53b418a61fcf0afbb07b4188a174504628273c3d9e83ed0eab98edda6e983ed85e482b4c145e164d6e769978dfeca5d210b8d87c6c11361c9b0ff98302c2c161d0b0b45856ac17b609cb0e558752c13b6150b152eabce481b639810af2858cc3f8ad424e0f6f0bb42c9adeed0430ab3d3bddb0a2f1c18af3b43a065d210b8d8226c39361ff30b058742c2d161d4b0a858a97481b6ce25787a85b3d29daad751b0082d9c1476157b0ba3877256e8a15c8e176c755cc76eba5938ed6f3b7c5ca8b14ee76c28bc9cce41670a528a9753e1a8d6d787aaec53a9db8a714eb6653b6145efea90fa187245491ae0c57b126e3b6145e1dcf0497874bc2c5eda6d49b68755c2c32f76d607685935b64ad96ce076c28bc105e1f4d612aa75b418a61d456dcabdeb50f5afbacfbb6c31143c2a091579b6820bc3e9ac2551bc08a1f42a76f7ad04bd87d1c184e0b274d5685cbbe6db0a2f0b26b6c959319936d8f9887464399abd6d0b0a8245548e1bd6dceb6a0b955ad99d6d8b97bb5b617e6d42cd6b6c751526eaa2e4c6b6c5f142bca9d7553a2755b7d2da0c450a72875142f9e1d2f0b178773db2db172f05f9bc8b3d2db17cf54b6c74bc3b9ee26d0497858bdd4dada6d6b3685fa43a2a1e150e8c8755d5cda172f05a6b80b35cdb0c5354babd9d4105e178d5c2a759b734da161965ec8314d52eaf675041785e3584a9da6d8b79a6eb334db2db345367a9b612f20b795e4aa29b63aae16cf30499e4846c027b28f136ef1b43a321ccd2f6d858bc7061bc6d8517824bc46e21d570b1785865e0da1d150f0a8fb0411f60a3b0ba3a21b418a616f354ba820bc3e9afc550e81bfe54ac75886df9a685cbbe0dbf7ad0b9782fcc169a806d0b3a9178de119806d84178de0450fa153b2231825ec3e8e0c270593baab3ef5b0a2f0b79aa5d4105e1f4d1bc0a0e550f5b153b62a67eeb63a2a70b6ddd6c28bc2c8ac8b4cdd6c28bc29e60af30eb28239415ca09e5183e8f49c2db61edb04ed8576c3bb61ff306058582c12161d0b0f858212c3e5608eb048d8316c39161cab05058226c2ed6174b74d685cbb335ba22d54d67a6b62a5ec9acd4d6cc4259559c9ad8597b68b53c5a0c496056a86b3235b1d1911b9aa533435b9ead0f9887464c1261fcf0be7b13933d5becad6e568755c6212caad1bc0854ec12f61f47061382c9c2d4e1fcf0be7916dd84aa9aada231baab6e87616cd767272ab610020bc90517b2555f24aeb250b5882ac50acac74d0fe485aa5ae69dcad8bc682d354159ecad8f0a8fb0439f616fb0a9d87cec2d4e14e70be7828bda85a178d5056bb535bc9279f50fa6bd534139e16630a8987b3c3aae082f61eab2063415b0a2f5ff2702b6166a3a495f16abcb43e621e4d75c2a3f335e5bbc95582cbd8b42c2a1f4504e785f3c3aaedfe5699685e34149a7b294c5298c846b62082f0a9da2f0450fa0927649674cb68fba98a531908d6c42a761ebb049385a9d6a5a16cf3d94a34b51782082ec696c59d43c62ccf4da96c2f243ffe0a2f0f9cb24b4105e8b4d7ac6831d4164620a11c089fb6dbec9c92dbf37825742e4e1f27051d878ec11f609fb04e385e9d18c1fe2d8b4e8bf437c5b0a2f05369ebdb3c5bba2d233da29c5529ad62d7b16c5f3c8fba) (ReplayFast.packedGroup 5 0x98a53190854ec2d4e15675ade85795703a14a5045985b3c3e66f765054e95e3413cdb5bd85e482b4c2da60a2f0b3287f14104a09290b198522410e60a490f99857e413c616850a8985d4ba37b0a2f375daeeb4b4a681bce0dec3115037b1f6d46a6bb5b37d7b1d3705e7bf5733d7b0c010be487ffc145e0a17691eb1cf414821e710eb882dc42ee21d29059485f9c2a6e15770fbb82bdc3d020b810f2bac2f4176ee95d545a879357e6a9b4d0f9b87bdc17e6f0bd0f1b858643ac2c21d7e92af95410da0c770e4eb9e542e4e1f27051d878ec2a4e09e70f138ddc59872673b0e967c2f6398aa15cd85ec2cd5b2ba1fb70fa6b9cf5923a973d5aae831242bc216bb04dd828ec1176152705538531c88c6463acb9eff1543dede73d8b76b4d743dedc73d8447854bcd89a162f0e9bbc8f4182ed63d059aaa2d42e5e0bf30597a8cf43b9e9bacd19ec28bd727a1cd70f268918d2b1aa5390fd7822bc153e17790aa6a4e743fee1cc50a8c9fdcc128e1f3b0e5391bdb727b1d5705178793448c6958d589eb78f514e29e3cd89ec28bc295ed355063785de5273a080f0e62854655299de3dd022a4e733c7be7e5724ab36356c7a0bf70bbc877db6c7b0a2f4186758f63aba16d3562eb31742e7a0863063182ccc186ed95d0f5f87d3512bad35d0bff7c8f610dad35d58ae748f63e620a2f66ee853cc15e616f30eb28239415ca09e5183e8f49c2db61edb04ed8576c3bb61ff306058582c12161d0b0f858212c3e5608eb048d8316c39161cab05058226c2ed6174b059ba3f74111ee63104369b1342e5e0c170e9b8773c2c5ee9acc7eedb134111eebdd0a8b82c5c152e15970bcb8315c4e4a17170b76b49759239ebdd8eaeb4f743a7a0b770a9fb9c743bfdd3ddfeeeb0f7598ba16ed0b9770f778e3a0bdf562e7f7762d6e09b70b3b853dc3b6e1ccd76ae73776166e162f0e9bb4d742a5eb35d0e9b8523c3b9e6c4d0e8c85f3c165e0c1705e7aed74111e845d41ceaad742e5e0bf3736ebd6758c6235b13d3d8a1f42a761e7b049382c9d2dbab2dd3b7b857dc2c2adbcccb6ec3125a9d9e6ddc47a8293561bac6311c188d6c4f4f6287d0a9d9994c3cf609270593acb76180217c904ae89744caf617270f93828ec3c7609070fd382d9c13f609c70bd3b23742c2a0be5040a853155feacea14aa682764393a939564c085b0535220c70e46ef56342fca0c1556a66c3766f02515b0a9d9994c3d7616a70ab38283c14da1f3f1e0898c842e4e1c9d45ae828edab1a70530e6382f1c3f4e1f790ad89c3fcbca5bb5d859aaad74299e16ed550e6ad7758ba086d58ae62d762c2a0815700e6cd762e9a6c4ce9aec2f3d516a152f059bbf57386bb1eed04f0b2473fabb162f04978223d9aba6c4cf6aec5db505cac91ce6aec305c165ea45d0fe76d576142e0b370597854bc179e6c4d0be7aa0743dda15f6ecaec59d42c9ad19cf4aec28bc291e3d71662e6257617e616ed448e6c57764ba0b354d2e82cdd02b9a15d8a8c827b532a1)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1fced77ec305c2a5e162f0a4782cdc3ffe1e2f7d7e8285c165e23717d3e7ebf63e621d19050b8773c179e0b2f7d3e825e42af21d790b72853942f9e1d2f4e7e87f3d923ac35d627e98edb39fba8b54a7e85cbc122a0be5040a87315e1fa8a70ca7eea2d42e5e0bf340a6713f6179eb97d0622858543c2a091505f282054291e0b37787ec285d7efa152f3626a03f51cfa0b790eeb603f6165e2371753e6fdf63e62162f3626854bc3b9e17cf73be82cd4165eba7d0abcaa5b3cefb1fcf545a85cbc165eba7d0abc875e4159e16cf2c45be5f5c6fa08fb051d85c9c8fba095cf1bec30042f92f57d0ed8820c414621eb117a98590411521f270f6094643eafb0c010be491f75b2a21791042885905fc5a08a8fcbed1f747061b97df73e855e43af2148f0a97858bc3ffe1e2f059b8285dbcfaa8b50b9782fcc3b9e23710597a46b3bcfb1fcf0597b55b3dcfb148f0a97b99f51cfb1fff0b4b879dc3cfe177f7d3e799f6165e0b3736268285d34f9fa7d8b17ae9f6111e1d2f4d3ec305dd4fb092f0ee7afaf4166a1d37663e82f3d516a8a710be785cbdb8fa178d1079bb5b3b8fb0a2f0afb827b59c1aed6ce63ec3124179e0a2f4f5eaa2d43a063ea3044185c6c3e36089b0a4d8726c3fe60c0b0b058242c3a16084b0f95856ac2ab61cab0ea58276c2e56150b13648c1f4749217cf0b97828bc17e6c1bd68de821b43e6a0a6d7dde87cc5202a939cfddec5b4d792a81bd6ff282f943e8a14c523ee8273c3d9e) (ReplayFast.packedGroup 0 0x111e1d370ae7abbf43ffe1e2f05e7bf6742eda))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 20 ||| neg 32 ||| pos 43 ||| neg 56 ||| pos 84 ||| neg 96 ||| neg 103 ||| neg 107 ||| pos 110 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 20 ||| neg 32 ||| pos 43 ||| neg 56 ||| pos 84 ||| neg 96 ||| neg 103 ||| neg 107 ||| pos 110) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 63, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 4 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 39 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 43 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 11 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 5 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 23 1 3 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 5 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 61 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 7 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 20 ||| neg 32 ||| pos 43 ||| neg 56 ||| pos 84 ||| neg 96 ||| neg 103 ||| neg 107 ||| pos 110)) (b20 : f 20 = false) (b32 : f 32 = true) (b43 : f 43 = false) (b56 : f 56 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = true) (b107 : f 107 = true) (b110 : f 110 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [40, 65, 86, 113, 168, 193, 207, 215, 220] := by
    by_contra hno
    have : (pos 20 ||| neg 32 ||| pos 43 ||| neg 56 ||| pos 84 ||| neg 96 ||| neg 103 ||| neg 107 ||| pos 110).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 40 : Nat) ||| 2 ^ 65 ||| 2 ^ 86 ||| 2 ^ 113 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 215 ||| 2 ^ 220).testBit k = false
      have h40 : (2 ^ 40 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h220 : (2 ^ 220 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h40, h65, h86, h113, h168, h193, h207, h215, h220]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 40/2=20 by decide, show 40%2=0 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 220/2=110 by decide, show 220%2=0 by decide] at ek; simp [b110] at ek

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
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b110 : CertH5.Sinz.extAssign p w 110 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (110 : Nat) = CertH5.slot 45 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (45, false, false) (by decide)).mp ⟨i, (coord (q i) 45 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b20 b32 b43 b56 b84 b96 b103 b107 b110


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (leaf 117659019165736)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 20 ||| pos 43 ||| pos 84 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 20 ||| pos 43 ||| pos 84 ||| pos 107) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  (sz.lift (by decide) (m.pairC 19 0 42 0 (by decide)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 20 ||| pos 43 ||| pos 84 ||| pos 107)) (b20 : f 20 = false) (b43 : f 43 = false) (b84 : f 84 = false) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [40, 86, 168, 214] := by
    by_contra hno
    have : (pos 20 ||| pos 43 ||| pos 84 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 40 : Nat) ||| 2 ^ 86 ||| 2 ^ 168 ||| 2 ^ 214).testBit k = false
      have h40 : (2 ^ 40 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h40, h86, h168, h214]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · rw [show 40/2=20 by decide, show 40%2=0 by decide] at ek; simp [b20] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek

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
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b107 : CertH5.Sinz.extAssign p w 107 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b20 b43 b84 b107


namespace Packed33Bank.L2Data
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
  have b32 : CertH5.Sinz.extAssign p w 32 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (31, true, false) (by decide)).mp ⟨i, (coord (q i) 31 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b32


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 :=
  (Packed33Bank.R0.main (Packed33Bank.R1.main Packed33Bank.L0Proof Packed33Bank.L1Proof) Packed33Bank.L2Proof)

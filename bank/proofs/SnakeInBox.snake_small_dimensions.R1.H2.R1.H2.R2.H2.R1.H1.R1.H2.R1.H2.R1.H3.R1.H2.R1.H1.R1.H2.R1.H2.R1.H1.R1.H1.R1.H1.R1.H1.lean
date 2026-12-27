import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  (∀ z ∈ ([(47,true,true),(35,true,true),(25,true,true),(7,false,true),(11,true,true),(11,false,false),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(47,true,false),(35,true,true),(25,true,true),(7,false,true),(11,true,true),(11,false,false),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed32Bank.R0


namespace Packed32Bank.R1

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
  (∀ z ∈ ([(31,true,true),(47,true,true),(35,true,true),(25,true,true),(7,false,true),(11,true,true),(11,false,false),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(31,true,false),(47,true,true),(35,true,true),(25,true,true),(7,false,true),(11,true,true),(11,false,false),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed32Bank.R0.H1 := by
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

end Packed32Bank.R1


namespace Packed32Bank.R2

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
  (∀ z ∈ ([(51,true,true),(31,true,true),(47,true,true),(35,true,true),(25,true,true),(7,false,true),(11,true,true),(11,false,false),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(51,true,false),(31,true,true),(47,true,true),(35,true,true),(25,true,true),(7,false,true),(11,true,true),(11,false,false),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed32Bank.R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (51 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed32Bank.R2

namespace Packed32Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 738254851)))) (.fork (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 4496384003))) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611))))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))) (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 13087318147)))) (.fork (.fork (leaf 9329238147) (.fork (leaf 9866109059) (leaf 13087334531))) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299)))))) (.fork (.fork (.fork (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259))) (.fork (leaf 1089541) (.fork (leaf 11545476112387) (leaf 37933755179011)))) (.fork (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 20342374440963))) (.fork (leaf 37934560485379) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243))))) (.fork (.fork (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (leaf 90719172731011) (.fork (leaf 90719709601923) (leaf 108312969388163)))) (.fork (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547))) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403)))) (.fork (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 109411541508227))))) (.fork (.fork (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313))) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983)))) (.fork (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))) (.fork (leaf 40134926082057) (.fork (leaf 92918464454791) (leaf 110510650499207)))))) (.fork (.fork (.fork (.fork (leaf 110512261111943) (.fork (leaf 92918464454789) (leaf 110510650499205))) (.fork (leaf 110512261111941) (.fork (leaf 110512261177481) (leaf 118482109776551452418818180)))) (.fork (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283))))) (.fork (.fork (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003))) (.fork (leaf 1155085) (.fork (leaf 42333143932933) (leaf 80999653353768227677749252)))) (.fork (.fork (leaf 81000833945388945089052676) (.fork (leaf 81000834017446539126980612) (leaf 81000834017453136398098442))) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 112711552868493) (.fork (leaf 112711552966797) (leaf 1171471)))) (.fork (.fork (leaf 25840603750407) (.fork (leaf 43432789794823) (leaf 81605370651179753903570950))) (.fork (leaf 81605370723237347941498886) (.fork (leaf 81605370723245044590043146) (leaf 87420906365063))))) (.fork (.fork (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175))) (.fork (leaf 113811198713999) (.fork (leaf 113811198697607) (leaf 113811198828687)))) (.fork (.fork (leaf 79724190736521) (.fork (leaf 88520417992845) (leaf 88520417992841))) (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)))))) (.fork (.fork (.fork (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771))) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629))) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357))))) (.fork (.fork (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (leaf 46731190509573) (.fork (leaf 46732801122309) (leaf 99516339626117)))) (.fork (.fork (leaf 117110136348821) (.fork (leaf 122108149311589196837830788) (leaf 122109329903209914249134212))) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))))))) (.fork (.fork (.fork (.fork (.fork (leaf 47830836387863) (leaf 30238247673863)) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 84023517546408279781031942)))) (.fork (.fork (leaf 118208171532423) (.fork (leaf 122712686017380005652349062) (leaf 122713866609000723063652486))) (.fork (leaf 122713866717087114120544390) (.fork (leaf 13745439023113) (leaf 84626873552489231146975240))))) (.fork (.fork (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760))) (.fork (leaf 84628054252200188107194376) (.fork (leaf 26) (leaf 154)))) (.fork (.fork (leaf 2080612379) (.fork (leaf 6107144219) (leaf 2080595979))) (.fork (leaf 3959676955) (.fork (leaf 3959644179) (leaf 3959644171)))))) (.fork (.fork (.fork (.fork (leaf 6107127819) (.fork (leaf 6107389979) (leaf 698225385127853240133640929290))) (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 10537361547)))) (.fork (.fork (leaf 10671579275) (.fork (leaf 12550660251) (leaf 12550627467))) (.fork (leaf 14698111115) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))))) (.fork (.fork (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883)))) (.fork (.fork (leaf 85837127663781805736230924) (.fork (leaf 88521223397525) (leaf 121506840682651))) (.fork (leaf 86322065875085) (.fork (leaf 121506572230805) (leaf 121508719730843))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351)))) (.fork (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771))) (.fork (leaf 86441664369572614550765582) (.fork (leaf 88521357615255) (leaf 87421577519247))))) (.fork (.fork (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 105014032031887))) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 53330676293663)))) (.fork (.fork (leaf 53330676293661) (.fork (leaf 53330676293657) (leaf 106113677910161))) (.fork (leaf 106113677893777) (.fork (leaf 1335331) (leaf 54428308889603)))))) (.fork (.fork (.fork (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 124805644050563))) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 1351717)))) (.fork (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 29139809902597))) (.fork (leaf 55528894308389) (.fork (leaf 99517413531813) (leaf 95119098552453))))) (.fork (.fork (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349))) (.fork (leaf 125905424130181) (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636)))) (.fork (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359))) (.fork (leaf 25841275035655) (.fork (leaf 30239321546759) (leaf 56628540153895))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))) (.fork (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 100617059360903))) (.fork (leaf 127548389367904913555996806) (.fork (leaf 127550160255335989672951942) (leaf 127550160291368085226799238))))) (.fork (.fork (.fork (leaf 1384489) (.fork (leaf 57727112241189) (leaf 57727649128485))) (.fork (leaf 89462576903014139050622984) (.fork (leaf 92919941079177) (leaf 128104447402149)))) (.fork (.fork (leaf 128104447385737) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896))) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)))))) (.fork (.fork (.fork (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))) (.fork (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444))) (.fork (leaf 130304812884139) (.fork (leaf 130303739076749) (leaf 130304812884109))))) (.fork (.fork (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))) (.fork (leaf 91277957943850287122137102) (.fork (leaf 91277957943849737030778894) (leaf 105015105904783)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131403384971407) (leaf 131404458746023)) (.fork (leaf 131403384938639) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))) (.fork (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))) (.fork (leaf 1450033) (.fork (leaf 35737416622125) (leaf 35737416622121))))) (.fork (.fork (.fork (leaf 35737416605737) (.fork (leaf 91882494582086001678942224) (leaf 106114751783081))) (.fork (leaf 106114751766697) (.fork (leaf 106114751766673) (leaf 132504104607917)))) (.fork (.fork (leaf 106114751733905) (.fork (leaf 132504104607913) (leaf 132504104607889))) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))))) (.fork (.fork (.fork (.fork (leaf 1482805) (.fork (leaf 64325524299797) (leaf 64324987297813))) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))) (.fork (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 103915996995733))) (.fork (leaf 134702859460787) (.fork (leaf 134702322573477) (leaf 134702859460773))))) (.fork (.fork (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195880447467618452) (leaf 1499191)))) (.fork (.fork (leaf 34638307680279) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 135802505322675))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135801968418983) (.fork (leaf 135802505322663) (leaf 132384387839312852956790934))) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453901671256282153110)))) (.fork (.fork (leaf 132386453901670706190794902) (.fork (leaf 1515577) (leaf 35737953558553))) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 35737953443865))))) (.fork (.fork (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541))) (.fork (leaf 136902151184567) (.fork (leaf 136902151184565) (leaf 136902151184553)))) (.fork (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243)))))) (.fork (.fork (.fork (.fork (leaf 138001528610971) (.fork (leaf 138001260044443) (leaf 1548349))) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 35738221912093)))) (.fork (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 106115557138605))) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))))) (.fork (.fork (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612))) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (leaf 69823350956063) (.fork (leaf 106115691372719) (leaf 106115691372703)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)))) (.fork (.fork (leaf 192) (.fork (leaf 4362592317) (leaf 4362592305))) (.fork (leaf 8657575999) (.fork (leaf 8657575997) (leaf 4362543153))))) (.fork (.fork (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985))) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))) (.fork (.fork (leaf 12953575609) (.fork (leaf 12953575585) (leaf 17248559295))) (.fork (leaf 12953559225) (.fork (leaf 12953559201) (leaf 17248559293)))))) (.fork (.fork (.fork (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))) (.fork (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))))) (.fork (.fork (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893))) (.fork (leaf 46734412161093) (.fork (leaf 42336097181701) (leaf 55531042054213)))) (.fork (.fork (leaf 46734143692805) (.fork (leaf 97926681115943859833552900) (leaf 125908377215173))) (.fork (leaf 117111478853765) (.fork (leaf 125908377247941) (leaf 117111747289221))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676)) (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 43435608825863)))) (.fork (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 98531217821735768159698950))) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 127008023060679))))) (.fork (.fork (.fork (leaf 127007083520135) (.fork (leaf 127008023109831) (leaf 118211393151111))) (.fork (leaf 127007486173319) (.fork (leaf 137221566992414602499211398) (leaf 1646665)))) (.fork (.fork (leaf 44535120453641) (.fork (leaf 57729796874309) (leaf 57729796874249))) (.fork (leaf 99135164195684672269221896) (.fork (leaf 128106595147913) (leaf 137826103698209809360273604)))))) (.fork (.fork (.fork (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))) (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 1679437)))) (.fork (.fork (leaf 59929625468997) (.fork (leaf 51132458639373) (leaf 100344827939109294114947140))) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084))))) (.fork (.fork (.fork (leaf 121509793849485) (.fork (leaf 130305886871693) (leaf 130305886822541))) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)))) (.fork (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109791426989293708) (leaf 1695823))) (.fork (leaf 52232104534087) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)) (.fork (leaf 122609439694991) (.fork (leaf 131405532717199) (leaf 122609439662223)))) (.fork (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214))) (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 139639713815581685712470158))))) (.fork (.fork (.fork (leaf 1712209) (.fork (leaf 53331750412365) (leaf 53331750412361))) (.fork (leaf 53331750395977) (.fork (leaf 114912858317001) (leaf 132505178595533)))) (.fork (.fork (leaf 114912858316945) (.fork (leaf 132505178595529) (leaf 114912858284177))) (.fork (leaf 132505178595473) (.fork (leaf 132505178579145) (leaf 114912724066449)))))) (.fork (.fork (.fork (.fork (leaf 132505178579089) (.fork (leaf 132505178546321) (leaf 102158438020455122562727954))) (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191138354948751506) (leaf 1744981)))) (.fork (.fork (leaf 51132995510293) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 134704470319301))))) (.fork (.fork (.fork (leaf 134704738771141) (.fork (leaf 134704738771093) (leaf 141453323896930263275028676))) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323878914215296663700) (leaf 141453323896928613806145684)))) (.fork (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 52232641470535))) (.fork (leaf 52232641470487) (.fork (leaf 52232641372183) (leaf 103367511432038939215151174))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638))) (.fork (leaf 135804653084887) (.fork (leaf 135804250415303) (leaf 135804116164807)))) (.fork (.fork (leaf 142057860602721072089546950) (.fork (leaf 142057860575698924233867414) (leaf 142057860602720521998090390))) (.fork (leaf 1777753) (.fork (leaf 53332287348761) (leaf 53332287332425))))) (.fork (.fork (.fork (leaf 53332287332377) (.fork (leaf 66526963769417) (leaf 53332287234073))) (.fork (leaf 66526963769369) (.fork (leaf 136903762043093) (leaf 136903762043081)))) (.fork (.fork (leaf 136903762026697) (.fork (leaf 142661511833270045606740120) (leaf 1794139))) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811)))))) (.fork (.fork (.fork (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771))) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 53332555767885)))) (.fork (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741))) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 105181121517887267174711324))))) (.fork (.fork (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053652125))) (.fork (leaf 143871470702081848601378972) (.fork (leaf 143871470702081848601313436) (leaf 1826911)))) (.fork (.fork (leaf 53332690001999) (.fork (leaf 69825498701911) (leaf 53332690001951))) (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 105785658223678075989245982) (leaf 140202699579599)) (.fork (leaf 122609976598687) (.fork (leaf 140202699514015) (leaf 144476007398866557538582686)))) (.fork (.fork (leaf 1843297) (.fork (leaf 53332690051153) (leaf 70925010329693))) (.fork (leaf 70925010329681) (.fork (leaf 106390194929471084095537232) (leaf 106389051217826615441096736))))) (.fork (.fork (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))) (.fork (leaf 98) (.fork (leaf 226) (leaf 7181475939)))) (.fork (.fork (leaf 7718346851) (.fork (leaf 7181492323) (leaf 7718363235))) (.fork (leaf 6913024035) (.fork (leaf 7718396003) (leaf 7181459523)))))) (.fork (.fork (.fork (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 16309330147)))) (.fork (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619))) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15772442819))))) (.fork (.fork (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003)))) (.fork (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 130307766132963))) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130307497681061) (leaf 134705544192197)) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 1892455)))) (.fork (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279))) (.fork (leaf 131407277777123) (.fork (leaf 128108608643271) (leaf 128108608643239))))) (.fork (.fork (.fork (leaf 135805726941411) (.fork (leaf 131407143526567) (leaf 135805190037703))) (.fork (leaf 135805190037671) (.fork (leaf 146893563953245979992965286) (leaf 1908841)))) (.fork (.fork (leaf 66527500755017) (.fork (leaf 66527500754985) (leaf 57731273269289))) (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 57731139051561)))))) (.fork (.fork (.fork (.fork (leaf 66527500509225) (.fork (leaf 108807751488355205487820840) (leaf 136905372803303))) (.fork (leaf 132506789404873) (.fork (leaf 132506789404841) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835915945) (.fork (leaf 136905372803301) (leaf 132506789388489))) (.fork (leaf 132506789388457) (.fork (leaf 136904835899593) (leaf 136904835899561))))) (.fork (.fork (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 136904835670185))) (.fork (leaf 147498100627510491568734376) (.fork (leaf 1925227) (leaf 67627280851043)))) (.fork (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723))) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728683)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 110016824881924623630630988)) (.fork (leaf 110016824881924623630630956) (.fork (leaf 139104396091621) (leaf 132507057823949)))) (.fork (.fork (leaf 132507057823917) (.fork (leaf 139104396091597) (leaf 139104396091565))) (.fork (leaf 132507057627309) (.fork (leaf 130307497500845) (leaf 139104127393965))))) (.fork (.fork (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 110621361578709332567834702))) (.fork (leaf 110620845065368920025317422) (.fork (leaf 140203907735783) (leaf 132507192058063)))) (.fork (.fork (leaf 132507192058031) (.fork (leaf 140203907735759) (leaf 140203907735727))) (.fork (leaf 132507191861423) (.fork (leaf 140203773452495) (leaf 131407143362735)))))) (.fork (.fork (.fork (.fork (leaf 140203773255855) (.fork (leaf 132507192107217) (leaf 141303419363561))) (.fork (leaf 141303419347177) (.fork (leaf 141303419314385) (leaf 149916247450678124873580752)))) (.fork (.fork (leaf 149916247450678124873580720) (.fork (leaf 149915694034844014924660912) (leaf 149916247450678124873384112))) (.fork (leaf 149916247450678124604948656) (.fork (leaf 149916247450677025093320880) (leaf 1990771))))) (.fork (.fork (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179)))) (.fork (.fork (leaf 2007157) (.fork (leaf 112434676557187077582389332) (leaf 139104933028069))) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664330421))) (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 113039213253971786519593046)))) (.fork (.fork (leaf 113039213253971786519593014) (.fork (leaf 113038991888536552793096246) (leaf 113039213249465437307715638))) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))))) (.fork (.fork (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))) (.fork (leaf 140204310323415) (.fork (leaf 151729562420147570182111414) (leaf 2039929)))) (.fork (.fork (leaf 113643749955258445950812216) (.fork (leaf 136905775554777) (leaf 152334099125940578825339096))) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))))) (.fork (.fork (.fork (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))) (.fork (leaf 8389615731) (.fork (leaf 8389615723) (leaf 8389615675)))) (.fork (.fork (leaf 8523833459) (.fork (leaf 8523833451) (leaf 8523833403))) (.fork (leaf 8255332459) (.fork (leaf 8255332443) (leaf 8255332411))))) (.fork (.fork (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818))) (.fork (leaf 17114833147) (.fork (leaf 16980599003) (leaf 16980598971)))) (.fork (.fork (leaf 17114816731) (.fork (leaf 17114816699) (leaf 16846315739))) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084829) (leaf 68727732019293)))) (.fork (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805))) (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253))))) (.fork (.fork (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455)))) (.fork (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967))) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415)))))) (.fork (.fork (.fork (.fork (leaf 140204578824383) (.fork (leaf 154147487882384119948886206) (leaf 2105473))) (.fork (leaf 70927023611969) (.fork (leaf 70926889394241) (leaf 70926620958785)))) (.fork (.fork (leaf 141304358969537) (.fork (leaf 141304358904001) (leaf 141304224751809))) (.fork (leaf 141304224686273) (.fork (leaf 141303956250817) (leaf 4210947))))) (.fork (.fork (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))) (.fork (leaf 4243717) (.fork (leaf 4210951) (leaf 4227341))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243725) (leaf 4292877)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4210967)))) (.fork (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121))) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))))) (.fork (.fork (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4243741)))) (.fork (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4292895))) (.fork (leaf 4325663) (.fork (leaf 4260135) (leaf 4227369)))))) (.fork (.fork (.fork (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4309291))) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909)))) (.fork (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911))) (.fork (leaf 4227377) (.fork (leaf 4210995) (leaf 4276531))))) (.fork (.fork (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))) (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4260151)))) (.fork (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))) (.fork (leaf 4358465) (.fork (leaf 4227397) (leaf 4243781)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))) (.fork (.fork (leaf 4309321) (.fork (leaf 4211019) (leaf 4292939))) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211023))))) (.fork (.fork (.fork (leaf 4260175) (.fork (leaf 4309327) (leaf 4211027))) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797)))) (.fork (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4227421))) (.fork (leaf 4243805) (.fork (leaf 4292957) (leaf 4211039)))))) (.fork (.fork (.fork (.fork (leaf 4260191) (.fork (leaf 4227425) (leaf 4260193))) (.fork (leaf 4292961) (.fork (leaf 4342113) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))) (.fork (leaf 4358499) (.fork (leaf 4276585) (leaf 4227437))))) (.fork (.fork (.fork (leaf 4292973) (.fork (leaf 4211055) (leaf 4227445))) (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4358521))) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358523) (leaf 4292989)) (.fork (leaf 4211071) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))))) (.fork (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4407687))) (.fork (leaf 4424073) (.fork (leaf 4473225) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))) (.fork (leaf 4538769) (.fork (leaf 4424085) (leaf 4440469)))))) (.fork (.fork (.fork (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4407707))) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))) (.fork (leaf 4522397) (.fork (leaf 4407711) (leaf 4456863))))) (.fork (.fork (.fork (leaf 4522399) (.fork (leaf 4424101) (leaf 4440485))) (.fork (leaf 4473253) (.fork (leaf 4407719) (leaf 4456871)))) (.fork (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440491) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4555181) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4555183) (.fork (leaf 4407731) (leaf 4522419))))) (.fork (.fork (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4407735))) (.fork (leaf 4456887) (.fork (leaf 4424125) (leaf 4440509)))) (.fork (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4489665))) (.fork (leaf 4522433) (.fork (leaf 4424133) (leaf 4440517)))))) (.fork (.fork (.fork (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4424137))) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057)))) (.fork (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4440523))) (.fork (leaf 4489675) (.fork (leaf 4424141) (leaf 4440525))))) (.fork (.fork (.fork (leaf 4489677) (.fork (leaf 4506061) (leaf 4538829))) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4506063)))) (.fork (.fork (leaf 4538831) (.fork (leaf 4407763) (leaf 4424149))) (.fork (leaf 4440533) (.fork (leaf 4407767) (leaf 4456919))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424153) (leaf 4456921)) (.fork (leaf 4473305) (.fork (leaf 4522457) (leaf 4440541)))) (.fork (.fork (leaf 4456927) (.fork (leaf 4407779) (leaf 4440547))) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235))))) (.fork (.fork (.fork (leaf 4407783) (.fork (leaf 4456935) (leaf 4424169))) (.fork (leaf 4473321) (.fork (leaf 4424173) (leaf 4440557)))) (.fork (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713))) (.fork (leaf 4506097) (.fork (leaf 4555249) (leaf 4424181)))))) (.fork (.fork (.fork (.fork (leaf 4440565) (.fork (leaf 4407799) (leaf 4456951))) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))) (.fork (.fork (leaf 4522489) (.fork (leaf 4407803) (leaf 4440571))) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259))))) (.fork (.fork (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 4456959))) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 286731)))) (.fork (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11543863340) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12214255627) (leaf 12214951990)))) (.fork (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))))) (.fork (.fork (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13690830859))) (.fork (leaf 13691347020) (.fork (leaf 14227767307) (leaf 14228217940)))) (.fork (.fork (leaf 14362001419) (.fork (leaf 14362435670) (leaf 745483))) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187)))))) (.fork (.fork (.fork (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795))) (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 16107266160)))) (.fork (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))) (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080))))) (.fork (.fork (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))) (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416)))) (.fork (.fork (leaf 11543928876) (.fork (leaf 11678146606) (leaf 12215017526))) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459))) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13690830867)))) (.fork (.fork (leaf 13691412556) (.fork (leaf 14228283476) (leaf 14362501206))) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315))))) (.fork (.fork (.fork (leaf 1794195) (.fork (leaf 876563) (leaf 1925139))) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883)))) (.fork (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675))) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331)))))) (.fork (.fork (.fork (.fork (leaf 16644202616) (.fork (leaf 11274616867) (leaf 11275624488))) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203)))) (.fork (.fork (leaf 11678277678) (.fork (leaf 483363) (leaf 1531939))) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))))) (.fork (.fork (.fork (leaf 1335363) (.fork (leaf 13690830883) (leaf 13691543628))) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 14362632278)))) (.fork (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))) (.fork (leaf 1794211) (.fork (leaf 876579) (leaf 1925155)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335403) (leaf 1925283)) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 942115)))) (.fork (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819))) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 94569274638376))))) (.fork (.fork (.fork (leaf 95668786282536) (.fork (leaf 100066832859176) (leaf 11274772520))) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776)))) (.fork (.fork (leaf 112161460944936) (.fork (leaf 116559507521576) (leaf 117659019165736))) (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 11275165736)))))) (.fork (.fork (.fork (.fork (leaf 15771959336) (.fork (leaf 131952670539816) (leaf 11275231272))) (.fork (leaf 16308830248) (.fork (leaf 136350717116456) (leaf 95669054717996)))) (.fork (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516))) (.fork (leaf 13087637548) (.fork (leaf 112161729380396) (leaf 117659287601196))))) (.fork (.fork (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 11543601196))) (.fork (leaf 15771992108) (.fork (leaf 131952938975276) (leaf 11543666732)))) (.fork (.fork (leaf 16308863020) (.fork (leaf 136350985551916) (leaf 11677425710))) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112161863598126) (leaf 11677687854)) (.fork (leaf 14698266670) (.fork (leaf 11677818926) (leaf 15772008494)))) (.fork (.fork (leaf 131953073193006) (.fork (leaf 11677884462) (leaf 16308879406))) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166))))) (.fork (.fork (.fork (leaf 13087719478) (.fork (leaf 12214558774) (leaf 14698332214))) (.fork (leaf 12214689846) (.fork (leaf 131953610063926) (leaf 12214755382)))) (.fork (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))) (.fork (leaf 1597627) (.fork (leaf 13690830907) (leaf 13691740236)))))) (.fork (.fork (.fork (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 14362001467))) (.fork (leaf 14362828886) (.fork (leaf 1794107) (leaf 1531995)))) (.fork (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))) (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139))))) (.fork (.fork (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))) (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13690830915)))) (.fork (.fork (leaf 13691805772) (.fork (leaf 14227767363) (leaf 14228676692))) (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 745539)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794115) (leaf 1597531)) (.fork (leaf 1794243) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931))) (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723))))) (.fork (.fork (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379))) (.fork (leaf 16644595832) (.fork (leaf 116561923440716) (leaf 117661435084876)))) (.fork (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 13691084876))) (.fork (leaf 15772254284) (.fork (leaf 131955086458956) (leaf 13691150412)))))) (.fork (.fork (.fork (.fork (leaf 16309125196) (.fork (leaf 136353133035596) (leaf 14698578004))) (.fork (leaf 14227955796) (.fork (leaf 131955623329876) (leaf 14228021332)))) (.fork (.fork (leaf 14362042454) (.fork (leaf 14698594390) (leaf 14362173526))) (.fork (leaf 131955757547606) (.fork (leaf 14362239062) (leaf 876635))))) (.fork (.fork (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 16107044955))) (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747)))) (.fork (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16643981403))) (.fork (leaf 16644792440) (.fork (leaf 16107044971) (leaf 16108052592))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16643981419))) (.fork (leaf 16644923512) (.fork (leaf 16107069552) (leaf 16309420144)))) (.fork (.fork (leaf 136355548954736) (.fork (leaf 16643981427) (leaf 16644989048))) (.fork (leaf 113) (.fork (leaf 1275109379) (leaf 2348851203))))) (.fork (.fork (.fork (leaf 2348867587) (.fork (leaf 10939949187) (leaf 37934023614467))) (.fork (leaf 37935634227203) (.fork (leaf 108311895646339) (leaf 117273036364967636236304517)))) (.fork (.fork (leaf 83022725570691) (.fork (leaf 91819355463811) (leaf 24740957888517))) (.fork (leaf 96216999387271) (.fork (leaf 14844950634499) (leaf 28039358603267)))))) (.fork (.fork (.fork (.fork (leaf 117110136283269) (.fork (leaf 100615985488007) (leaf 118209782210711))) (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571)))) (.fork (.fork (leaf 6107160603) (.fork (leaf 1812094987) (leaf 6107127827))) (.fork (leaf 14698127515) (.fork (leaf 14698143899) (leaf 12550627475))))) (.fork (.fork (.fork (leaf 14698111123) (.fork (leaf 103914386186389) (leaf 121506572230797))) (.fork (leaf 55528357437477) (.fork (leaf 55528088969221) (leaf 125906229502117)))) (.fork (.fork (leaf 125905692565637) (.fork (leaf 126943852662114104741478532) (leaf 126945623585576177102004386))) (.fork (leaf 56628003282983) (.fork (leaf 56627600613383) (leaf 127005875364007))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127550160291364786691915910) (leaf 89464347826477860678582308)) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 89464347826477860678565896) (.fork (leaf 128104447402121) (leaf 128105521160357))) (.fork (leaf 128152926073696271925018760) (.fork (leaf 90068884532267569981440010) (leaf 103915460059301))))) (.fork (.fork (.fork (leaf 103915460059277) (.fork (leaf 131403384971431) (leaf 29140480991253))) (.fork (leaf 64324987412517) (.fork (leaf 33538661720085) (leaf 64325524299813)))) (.fork (.fork (leaf 65424633258023) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158))) (.fork (leaf 135801968320663) (.fork (leaf 35737953558569) (leaf 66524816023607)))))) (.fork (.fork (.fork (.fork (leaf 66524816023605) (.fork (leaf 106115288719529) (leaf 106115288703145))) (.fork (leaf 132990990575935767857922200) (.fork (leaf 68723839311925) (leaf 96114251522628260181950494)))) (.fork (.fork (leaf 4362592313) (.fork (leaf 4362575921) (leaf 17248559281))) (.fork (leaf 55530505183301) (.fork (leaf 55530236715013) (leaf 117111747322053))))) (.fork (.fork (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 136617030250594996665729156))) (.fork (leaf 56630151028807) (.fork (leaf 56629748359175) (leaf 113812943986823)))) (.fork (.fork (leaf 118210990497927) (.fork (leaf 44535120453701) (leaf 44535120437257))) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 128106595147973)) (.fork (leaf 137825513366366805143617672) (.fork (leaf 129206509478091) (leaf 131406606491851)))) (.fork (.fork (leaf 131406606491847) (.fork (leaf 64327672045637) (leaf 64327672045589))) (.fork (leaf 64327135043605) (.fork (leaf 134704470204565) (leaf 65427317907527))))) (.fork (.fork (.fork (leaf 65427317907479) (.fork (leaf 65426780905495) (leaf 142056975131983386175389846))) (.fork (leaf 66526963769429) (.fork (leaf 119311441764553) (leaf 142662397308512430458568856)))) (.fork (.fork (leaf 142662397308512430458470552) (.fork (leaf 142662397308512430324252824) (leaf 139103053717661))) (.fork (leaf 140202699579551) (.fork (leaf 6913040483) (leaf 6778806307)))))) (.fork (.fork (.fork (.fork (leaf 15772459235) (.fork (leaf 16309379299) (leaf 15772442787))) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101)))) (.fork (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509))) (.fork (leaf 107598678076773038304034852) (.fork (leaf 134705812644067) (leaf 130307497681093))))) (.fork (.fork (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607))) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (leaf 108203214782563847118569510) (.fork (leaf 135805324288227) (leaf 131407143526599))) (.fork (leaf 127008828350631) (.fork (leaf 132506789159081) (leaf 147497805479605312215908520)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138004481728715) (leaf 110621361578709332567638062)) (.fork (leaf 132507192107241) (.fork (leaf 141303419363565) (leaf 132507192074449)))) (.fork (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 68727597867109))) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013))))) (.fork (.fork (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 64328208916533))) (.fork (leaf 151125025727869210456785076) (.fork (leaf 69827109511271) (leaf 69827109511255)))) (.fork (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095))) (.fork (leaf 66528440148023) (.fork (leaf 113039213253971786519461942) (leaf 140204310192311)))))) (.fork (.fork (.fork (.fork (leaf 151729562424653919393988822) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445145505848))) (.fork (leaf 113643749955257345633878072) (.fork (leaf 141303956300009) (leaf 136905775456473)))) (.fork (.fork (leaf 8255135803) (.fork (leaf 16980599027) (leaf 16980599019))) (.fork (leaf 17114816755) (.fork (leaf 17114816747) (leaf 16846315755))))) (.fork (.fork (.fork (leaf 68727732084797) (.fork (leaf 141304224768221) (leaf 141304358985967))) (.fork (leaf 141304358985951) (.fork (leaf 4292879) (leaf 4292893)))) (.fork (.fork (leaf 4210983) (.fork (leaf 4260137) (leaf 4358441))) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4211007))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276549) (.fork (leaf 4342089) (leaf 4292959))) (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4260199)))) (.fork (.fork (leaf 4243821) (.fork (leaf 4292975) (leaf 4260215))) (.fork (leaf 4325753) (.fork (leaf 4243837) (leaf 4424069))))) (.fork (.fork (.fork (leaf 4489631) (.fork (leaf 4489647) (leaf 4440499))) (.fork (leaf 4473267) (.fork (leaf 4473271) (leaf 4473273)))) (.fork (.fork (leaf 4407743) (.fork (leaf 4456897) (leaf 4473299))) (.fork (leaf 4424157) (.fork (leaf 4407775) (leaf 4424189)))))) (.fork (.fork (.fork (.fork (leaf 4522493) (.fork (leaf 11543085075) (leaf 11677319187))) (.fork (leaf 12214255635) (.fork (leaf 14227767315) (leaf 12215148598)))) (.fork (.fork (leaf 100067101294636) (.fork (leaf 116559775957036) (leaf 100067235512366))) (.fork (leaf 116559910174766) (.fork (leaf 136351119769646) (leaf 112162400469046))))) (.fork (.fork (.fork (leaf 116560447045686) (.fork (leaf 15772074038) (leaf 16308944950))) (.fork (leaf 136351656640566) (.fork (leaf 15772319828) (leaf 16309190740)))) (.fork (.fork (leaf 136353669906516) (.fork (leaf 15772336214) (leaf 16309207126))) (.fork (leaf 1925339) (.fork (leaf 64) (leaf 96))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 15] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 23, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 5 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 23 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 3 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 3 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩, ⟨extraU0, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 36 1 [37, 38, 52] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 63, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 46 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 50 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 27 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed32Bank.Shared0


namespace Packed32Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xcd834da0a6d01360e36831b6046c186d0436801b07eb707d603d686eb41758075b0ed606d6816b43358135bc03583d5a0ead03560d56c1558055a1cad06560256e18ac08ad005687cb03cb6072c1b2d059680cb074b7c1a580a5a192d04960096c3c581c5a062d0d160516e022c1c2d0616810b020b6002c1fcd07e681f306f3782f300f343b9a0dcc05cd867302734039a1ecc0ecdc0d98359a0acd01660e66c1998099a18cd04660066fc3e981e9a074d0da605a6c06983a9a0d4d02a60ca6e094c014d0f268393019361a4c0a4d0126871303137811302134009a1f8c0f8d81e306e34171a038c1d8dc1b180b1a198d04c600c6c3d181d1a068d0d460546f80a307234191a048c188d8223002343e1a0f0c070dc3618161a030d0e860686c0a18321a090d00860f06f07060306868341418041b0e060606810341018001b87fd03fd40fea1bf40bf580fd077d41bea05f419f5fc13e803ea1ef5077a037ac35e815ea02f50e7a067ae04f418f5047a803d07dd60f7407750dba82dd00dd7875d035d40aea19740975805d079d41cea06741a75c14e804ea1c75063a023ac30e810ea00750fda07daf81ed06ed4176a03b41db5836d016d4336a09b401b5c3d681d6a06b50d5a055ac0568396a0cb5025a0c5af045a005a87cd41e680e6b0d9a059a80cd43a681a6b814d064d4126a01341e35838d018d4346a0a340235f870d030d4086a0834003587f503f540faa1bd40bd5c07a83baa0dd502ea0ceac13a803aa1ed5076a036af0d6a056a80b5439a819ab026a0c6a8235401a83eab83d501d5436aa0b5403558755035540aaa19540955f00aa0f2a839540ca834ab052a012a8715418a808ab8215001543f2a0f94079586e502e54072a1d940d95e0594199504ca806507a560e9406950d4a82a500a570e4a064a812543128112b004a0f8a83c540e28362bfc1628062a1d15068a028a86456091401150f0a8385018570d0a050a808543828182b020a040a800543fc81fcbc0fc837ca0be501f20ef2c1bc80bca19e504f200f2e1ee40ee5037286b902b9602e41ce50672813906397c11c801ca1f6507b203b2c36c816ca03650eb206b2e0564196504b28059079960e6406650d3282990099787190319408ca0864006587e903e940f4a1ba40ba5c07483b4a0da502d20cd2c1348034a1ea507520352fc3548154a02a50e520652c0948314a08a500520f92e0f2407250d9282c900c961d240d2502928649024978049078941c4a06241a25828900894384a0c240425c1048004a1fc507e203e2c3788178a03c50ee206e2f817106714138a01c41ec583b101b14358a0ac402c5c3988198a04c50c620462c01883e8a0f4503a20da2f05a201a2875141a880a8b0ca204a2805143c881c8b819106914148a02441c45831101114108a00441f85fc1f080f0a1b8505c201c2c3b081b0a05850cc204c2e01841e85074281a106a160a8402850e42832101217862102214010a1f040f0581c106c14160a03041d05c1a080a0a190504820082c3c081c0a06050d020502f808107014180a04040805800107fe41ff207f81bf9c17f007f21df906fc02fcc33f013f201f90f7c077cf037c0d7c82be405f039f3067c027c863e411f001f387de03de40ef21b780b7980de075e41af205781979f825e005e43cf20e780679869e029e404f21c780c79c08f030f20879003c0fdcc1f700f721bb905dc01dcf0edc06dc816e43370137300dc0f5c83ae40d70357382ae00ae439720cb804b9862e022e401721f380f39f039c0d9c82ce406703a73069c029c864e412700273878e038e40c721a380a39808e070e4187204380839e00381fd907ec81f606f660bd803d90eec8376017670cec04ec807643db01db3036c0d6c82b6405b039b3fe0cd804d90c6c8236003643eb307ac03ac86d6416b006b38756035640ab2195809598056079641cb206581a59e0a5802590e2c831601166085800590fcc83e601e670dcc05cc80e643b301b3302cc0ccc8266403303d33e0e9806990d4c82a600a661c980c99024c862602267004c0f8c83c640e303633058c018c874641a300a33c3230123201190f0c070cc0c3034320a19010c0e0ce0c180419040c800607fa60fe807e90df482fa00fa7e1de80de902f4867a027a601e81ee9077481ba06ba705740174873a419d009d30c740474803a43ed01ed3c0ed036d20b6901b40eb4c1ad00ad2196904b400b4e1e680e690334869a029a602681c690634811a061a7c10d000d21fa907d403d4c3750175203a90ed406d4e05a819a904d4806a07aa60ea806a90d5482aa00aa7872a032a4095218a808a9802a07ca41e5207281b29c165006521d2906940294c3250125201290f140714fe06281a290514808a070a60c2804290414800a07f2707e403e486f24179007930ee406e48172433901393c03903d920ec903640d64c159005921cc906640264e18c808c9006487d203d2607481b4905a480d207527c1a900a92194904a400a4c3c901c9206490d240524e02481c49062481120212600481f8907c481e206e2782e200e243b120d88058986620262403121e880e89c0d1035120a8901440e44c19100912188904440044fc3e101e1207090d840584c06103a120d0902840c84e090801090f048382018261a080a09010487020302781020202400121ff00ff181fc06fc417e203f01df1c1be00be219f104f800f8c3de01de206f10d780578f80bc073c419e204f018f1823c003c43ee20f700771c36e016e203710eb806b8c0ae032e2097100b80f38f07380338869c414e004e30e380638811c430e010e3801c07ec41f6207b01bb182ec00ec43b620db005b1fe19b009b100d887ac03ac606b01ab1055880ac072c706580258862c4116001630f98079881cc436601663c06603a620d3102980c98c126002621e3107180318e1a300a310118870c030c604300831001887f403f47c0fa037a20bd101e80ee8c1ba00ba219d104e800e8e1ed00ed1036886b402b4602d01cd106688134063478234003443ea20f50075186d402d4406a21d500d51c0aa032a2095100a80f28c1ca00ca21a5105280128fc38a018a2045104280028c3f201f2207910dc805c8e03901d9106c8816406646099001910f4883a401a4786a402a4405221c900c91812406244112200901f11c1e200e221b1105880188c3a201a2205110c880488f8044078441c2206101a1182840084438220c100411c102000221fe107f003f0c37c017c203e10ef006f0f02f00cf08278403c03dc30770037086b8415c005c387380338409c218e008e1803807d841ec207601b61fc16c006c21d6106b002b0c32c012c201610f300730e06601a6105308098071860c6004610430801807e8783e801e8437420ba003a18768036840b4219a009a1c03403d420ea103500d50c154005421ca106500250f86280228401421f200f2181c806c84164203201d21c1a400a42192104900090c3c401c4206210d100510f01100e10830840840104300100fe083f040f80378382f000f043b820dc005c186700270403821ec00ec1f81b006b04158202c01cc1833001304318208c000c1c3e801e8207410da005a0c06803a820d4102a00ca0f04a000a0879041c800c830d200520809043880188381100210400821f800f8181e006e04170203801d81f06c002c086604130003030f40074081a043500150380a0072041902048018818220002043e020f000701e1b000b0101808740034060500190104808040078070700030086804140004030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2bc98f5382e9c3f36095b0bcd87b1c739125c98fb982f2a73931fbb15d84a7261be20a8b0bc5892241a112ec9846185af41b3126c9862e836ec3d4e2b4906cc8bd842e260b7d1700493262ee60af30fb985bcc14561e9b1b444bd2610321fe3054249d262d7a1f689da4c5da419b12b498b138249c3d4e17230f898258c11852549860085ce413420d3898a4c29e43ef12149864087dcc2ee52e498bd38219c3f36165b0f538371c6c112249862e87c4c2e26372104b185e9c3c7a1f9b05be836ec5ec12f898be187b0c12312789867487c945b112b89862e823642db216bd0bb44b6261b8a0ba90f8c8e6262c961e4b0fb985bcc15361e2b1b44cbcc415c926898fff8275c2e0608769944c7fa4103220b09e44c596c1b8d2c898bb08250269130cf30b85492263c3a0dc89c44c200418c21e6106404822614ca0d43049285b626e13179d0f0e8f82276130c930f638371c40421f9b0b2d87a9c10ce17130f898378c6e8121098f7e8c7c27c131f9d1d0885e726c130c5d0b89888243e252a099a908328a64131f0d06514882612c63c098ff1878f258130d4906d84d026124e0b270fcd8596c2f4e0da71b904ffc610761e3b0fcd82d6c3d4e0a6717504cfc618ba1f350b9a82154476135f18551897c6194616431c204a7c612b60ba698f8c33f415b921f186f88224c2f8a1fc515f049bc63f361e669d78c5d8c1a652af18f868eec265e30c5d06498590c12861e3d04e982c745b6128f18b7987c2a61e3085d044985a0c3d060af49bb8ccdc418b92771844987f4c2fa60d5899b8c7cd42e6a08550b6a878f26ae30d070f8387e6c12b617a705d38dc827ce30c01057087d84128126718651820344f6209269938c37c411260ac9048e87bc43ca639a105854a1c6128e0ac71af0481c6137a1e3c9fd8c37c4636208929bd8c316c1af527b18fcd87e1a77630ad50b9a4aec65ec233b19d988366247631ed50f1e4f6c665620b2696d8c304c3d8617b292d8c200410ba1f1505c64c6c62eda1f6d15f04fac63e6a26e11b58c3154128126b18fb982c2a7563167106404aac618f20a649958c596c2f7522b185518c10419452cb1869d85d22696317c11858492c614ca172904c882f42616309a104a0482c63c7a0d6904a04bcc61126087306398794a76630c01062e859a414d23d318f1e830641281353186008bd841b321fe90f348250242630c010b70823841281363186d68a8424c63085d0fff82aac18361e350b9e877f258630801042e87ffc122a0d150f0b8345c2c6e09370bfb837bc3cbe0b5f0baf8337c2dbe1edf06948fc444ca228d10fce85e7479a21e351b68c22ac2d561f7304f982a2c11163a909e68c2114148a094f0b8182f7a71a33f5106004a3463dd616f30555878d27ea32c810be382d6c15c21f6106ad8250266a308930f29834743fa60bd30f38829e417521f7898a8c5e6c3f361f5a9f28c2bc413e20b8504b84994618020a65063c878d411560aab0b5587dcc2de609f3054587bac11161f9d0bce8ea44108a0a4504a782f7c19c2176105b9825042f360a5b06ad87e6c2cb60b5b04938219c2f8e20909d48c37c413e21ef10bc48f24615920d089648c37c411261e1d0b0e8a2461a120aed0f2948246191a2b809f88c224c10e60c730f2982a6c3ee608ab0f1a48c462f360a5b06ad87e6c2cb60b5b04938219c2f8e2b809f08c280c17fa1e3c9b08c5f1c3c7926119000825027423161d17f04a8461ab62a010bcd8296c3f36165b0f538219c6e4128118fcd820ea60230a1d060e8bf827fc3087904a74bf861be208930676823b457c30d090f298362c17e6099a96f0c32443d1135e1864983274624139e185328317410f22f6106cc8328c1ad23f609370c31742e6a1f3504ea8bc8245c31f7304b54f38618ba0dbb049382a8c19462f6106cc85af47ec3097d0f1e4bd8614ca087904cc49d863f3609269db0c249c164e1f9b0b2d87b1c2f4e0da71510495862f360a5b06ad87e6c2cb60b5b0f538219c2f8e2a209d30c37c4112608ab055587dcc2de60a8b054d87bac77421f9d0bce8fe863eda176d1bd0c3424123a1e529dd0c37c43c520929068448e862c3a1e529ed0c2db43f3a09b5122085baa73431f73054d4a6863cd60cf30b754868619e61e6a9f50c596c14752ea1862e89284192526a18fcd85e9a75430c550f9a4aa862e3a0a289950c598c1a6522a1862e87c4c2e2609631560492863e26171306f185f8c414309d30531878f25e4308550f1e4dc8618ba0c930f8985c4c2cc609631e90c8d0413a52d2199108324a6a430c5d0f8985c4c12c620c09890c7d34119a0a330bf64b8863d120941051d8596c14b52a219e608324a64430927059387e6c2cb617a706d38e0863e2617130b3189b0240430c930f638371c3f36165b049387a9c10ce17230f8985c4c2cc634c092e0c324c124e0b270fcd8596c3d8e17a706d38fd024d830de304e94eb062fc6177c9560c5f8c3c7932c18b21878f245831799059c4f3062e2624c11a60c5acc13a524c1862e87c4c2e260a631060c79f43c793f418f8989d046e830c3304e949d0618ba1f130b8982af4468309e30f1e4f50619da0d0896a0c20ec14761f9b0b2d8249c1b8e2d8105514f9061126096b054d82f3474830c1d0f294a9063c2a32418b128274a44830cf30f3582932588317990f21878f248830cf305d54e10613861e3c9420c7dcc1b553041862e8324c2c8609431b804de0613b60dd093c0c374c13a53b818f2887a2257030aa316c08328a47030aeb0fb985eaa5b0309c3062e8324c3c7a0a4305e18274a43030bc304a18274a5d030dc505d4835624d030a9104a04ea0618ba0aa306518790c1b861e3c9640c31742c0617fd0f1e4e20618ba0c9305518328c3c860d431b80c78f43d8609d29d80c2fc414ca16db051d8201c164e0dd105e882a8c3d221f590f44830a43c292e0186008317414d216691c004a80616b617c69900c2bcc440316f30f454f00614ca0c930f39835cc13a538018f1e8a006128217c71000c2d6c1ab5) (ReplayFast.packedGroup 6 0x1f9b0b2d8249c10ce3c0104514f65614ca0cfb04fd87a14130a16450b3c4c65618e20d0890cac21743ebe09df056e4da5610ba16a3067f82b72552b172106404ca5611560aab0b5587dcc2de609f3054587bac11162f64904ac5dcc15e62f158fb985bcc3d1620e49d8ac317411461f231e008780c6fd12d158532858547cca083b051d87e6c2cb6092706e38c8543d1a0b430fe18228a642b0c5d0f1f85e7c167e1e3d064687f0c3c8608a2980ac364416861ed89ff2c364416863dc49bf2cf59414ca09910b48887943f360cdb1372837441bca3c0112328806442d121e585f882994107635e91bb249b9618020c5d066d8249c1ba20ca30451891943e7a16a10f1e8af64407120e5858582bac5ecb3e450fce4dd961802179b063d85dec1282179912a44f5963f86175104e88336c3f362965863d85dec2f3217389f32c2fc414ca0b290b9487a2274cb083b0b1d87e6c12b6097b0f3d87e642db1246586008250462a209e09832c34c41a11206585a887a227f4b0a65066d87b6c3f36095b0bd38301c5f8923a5846487bc27b4b0ab90b5c85f3a6b4b0dc1046c4969618020c5d0fc387b1c3c7a0c95054a8323417e926a5860087d6c464a37c49952cb314180122a5862e8220c3c7a36690613492961a6238a5853883202514b0b0b04f84c296191a17510fe18228c6cb21f389392cf8947a493b2584008d494180133258b3c82a12464b1ec104f04f4962d720ba915b44d4962f620aa10f788278416160d4110a44f8962c96094b0fb9827cc2ee60a8b04458c512444b2c251e12c7e6415b12c2585f88299413a20d510f44878943c2a0c39046c4bf1678021e149be2c30043eb6097b04f0837043db123c58fcd8336a7b8b1ed904e88d7161af60c5b056d4e71615d630b918e2c7dcc1bd521c5853c85de27d8b171b064d87dcc17e6177305458322c628922c5840082b043f292cc58b5087862698b0a65064985e9c3cce3c0104e982f0c163a0ba50bd949d1619263c0116344ad1615361e9b04cd87dcc2de60bf3058582bcc528b0d8b18a2c27c46a321ef09f22cea442f392e45860087b1c2f8e1f9b05ad8336c1b760d5b05e883744133234b106cc4a11678022b809822c20041be20a65042e87ffc12020d0105808378417c217e10ff08359c3ece0c17048b8265c3f2e0a5704ab8780410122cb9063c85b34710a179d057587dcc1bd636389c42c300414ca085d044987fb43efa15fd047e85bf415ce0add06f582fac2fd61f73067985bcc16160b4b0b65828ac15d6171b06858332c3d361f9d04768794c6f720cb30b99822cc2d6a0c8d05228784c48f217d9041c832e411d21ee70f7885ec44cf22779060a8285469f23cf90f4c829a412820bd504a8837443f420cdb0fcd85d6a79f30c0106708b22269f3179b052d8356c3f36165b05ad8249c10ce17c71c4049de618022f610b4c833842ec2094117008216c14b609c306ea8316c2cb608470b43832d41be9267986dd85eec3f36165b0f6385e9c164e3c011048491e63ffe2fb9057287ae412b20b791d344bee61af23a689bdcc2174112608fd0b7e82b741bd60beb0bf587dcc19e616f3045587cac3d361e350f298587419a926b98676823b455730df1044982a2c153637a0965cc20041a020b01054b882e4617316fd131c482e611260deb0bf587dcc2de60aeb0f4d8a4e266730893045582aac3ee616f3054d87bac52731f9d0bce823b474813e398fce8c0442f3936398b7e8e8e24c73085d1d1cc23f415b92a3984008217416da09951ed087e742e2a08b5057587dcc3d55203984e38371c18b6165b0fbd859ec43312bd9862e87e9c10ce0c67062d8596c12b61f7b06e3879ec58820b389f6cc37c411260deb0bf587dcc2de60aeb0f4587a6c59b31f9d0bce833b411da37a0946cc31743ed21e3d0bf485a625eb3095b057d4dd666cd21e3c93acc34243e921e8895acc2c742f65335984fe82b7246b30bf105328324c1a8609d30fd2878543c4a0b590f44823442e71365997748249a4cb32aa91e004e96612ca0d6504728bcc449920a9b04cd87dcc17e60b0b06c58f66240b30b6d0fce8be6615d61eeb0fb985bcc2ee60a8b0f858f66610020df104f887bc42e6208b1188c4c666157a1e3c90ccc300414ca0c930b508328442d20b390fd28a7a42f313c99842887ec45391349985e282cc415ca0cf10bbc8581414f13f198b858bc6619e617ca9b8cc371414b12719851487a2276330a6506a28d8c442612319842e821a4167a1f789a8cc20041be21f3105988c46619021fb106844f8661876163b062d8256c3ef61e7b11604c8661002085d06548b0661002085d045487c6416ed28198fe182c343e4520198fbd8316c3f4d2fe984e98dfa63c7a3c8904334efa664d21e7495f4c7f0c42d133e98586835d247d309431d544f7a612b60b8696f4c27b42e9135e98bd287a224bd30a6705ad878ea53d30d4304e94c7a619f609fb0b3c832125dd31f9b0bbd4dba61a121f7305454eba619261f130b898798c4d813ce985d4824ba59d327a904574d3a610ba0893054187a0c136a163e9074c8da419253f69860082fc418621e310b848a1c256d3085d043e87c6246d316b306d9878b25ad31e9b17984d5a614ca0d4506cc8a88453e21fba90b4c3004194216a10f9c4d9a63f361ec69334c9a8478013a699f28830742f3932698551889a6130e0c5b06934b1a613a60bc30451491a64d421ea69c34c7dcc15362f309834c7f0c641120698fb982c2c3de12fa986e487a943ca527a985d48273a77530bf1053282f243f921e149ed4c2fc414ca1e4905a48785273530c630fbc4a6a619261f130b898d4842cc616b306e38eaa613a62aa98b2d8219a65530c5d11148c4a43d4e0da705d387e6c2cb6095b0f6382c9c3f760d9917b0825f43c7a16bd064682a8a7a5316c104f88d2242fe5252985f8823345812174c9894c7c4c6a420b6304b187b1c3f360cbb06dd87da41b31222986008af246a421ec70fcd8336c1b76092706cc8bd8413420c8d0f6885d641545)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ead050f8f3f63de209f10b3887cc4190138fd93668ca74194622dd11584fdf614e6397c97bec356c54023f9c93bec32c413e13b7d853285fbc18f22e7d0fd982dcc133e0c451cbec2b9414561f7306f58f9f64212085c973ec2434155a08450afe8267c46da30bd040f8bef4143e247d8f568b484761222a11bc687a9a7f7b3cdd042e4bef643ba0801042e87ffc15fa09fd056e837ac2fd61f730b7982c2c169608ab06d58286c13561ef104f8859c419020ac10fa0833043c6a0c5905aa8310c116a0bb4985ec200416da0995109e88774627a1f730455859ac15d61e3506ce823543d9a0c810b5882932627b363d042e484f610ba263d0fb98d8f61bd63cdc931ec200410ba08ab06d5859ac15d61e3506ce87ef413fa0add05f587fac10360cf304f982fcc19d60a6b06f9834744b6217550bba8293419021f4106da4c77616da0c4c90eec21741be60bf3040d8f3724dbb329d13668328c710222dd92348a6a279bb09fd057e82b7269bb2c4d126ecb17471bb0cdb04ed87e6c16b61ec70bd387c9c4561275d849387c9c3f360b5b041d8276c5abb0c0114ae82fc24abb167106388ef3252bb3e6505e88374412a20b5116f0825024cbb164905d84e97619261e6304898274c3d86177c962ec300417e23e65125882f441ba2314d0f444fe762f360a5b0fcd8596c124e086711584ce765ec239cd06cc4f6763d8e1f9b1acec249c6d39259d86008ca2418b9299d8b06820741b39219d8fb9832c451492e9d85858e9b26d3b0ca31ae682a8a753b0ca310c082a8a653b37ed064948a765e3a0aa3049382c9c76c21f9b0b2d8be542f4e0da718f64bc764b82164304a18e3d419452b1d8b8787a3c731232189e8ec217411261f311d3682c2c2e161f73067982a6c2f9608f9057c82e8c3f520acf1798488767e3208f89e0ec7dcc10552c1d862e8328c15461e7d18cc4a07618022f6106cc879a42f4209409bf6c7b1c1b8e1f9b0b2d8249c3d4e086716f6c328c15461f130b89830cc698131ed862e8324c3e2624ed0b894dbb618ba0d070f5387cd42e6a1f130b8987af41afa1e3c9276c358c3cc63d209476c278c13a530ed862e8324c17c61fe310504ddb676323aad0fcd87b1c6ae233cc91b6c299410ba1e4504b78f1b474da0b0b0b8587dcc19e6082b06f585f2c6f593a6d8400827c43de21f311c524f1b610ba17730479837cc3ee60cf305f982f2c1856081b1bd6c8c6415ba1ee90bde87812675b0b4b0ba587dcc19e61773054585c2c628929ad86518f734154521ad86e38b9145d5b165b051d8f9924d5b0c7106e44eab618020dbb0683826643e6a17350bd08dac2495b179b06ad87e6c16b617c71e704fcb618020cdb0683837443e6a1735062a8368412813d2d9798893241536099b0fb982fcc161629449096c29943c8a16ef04828d46411f13a2d86f8829943c8a16ef0f7882cc410e20d089216c9b34194629a90f5387e6c3d8e17a715c04df363d8e170719e64ef3660ca0c8095e6c31c43de133cd9f5883002479b0a1d0fe64f7361a861e431c7a4d736128616431c7a4e73618020c5d0f34825a47a613ecd8fcd820ec7cc936cd8674837624d9b25c11a048ed845f2932cd862e85e9c10ce1f9b0b2d8249c1b8e32c105514c33610020df10b8d8326c3ee60bf30bb982a2c19160d0904f887bc46a9b0d311d58495366b1a081a9ca6c2a9413d1294d84e483422629b16910f28825027c9b364d05324b936132a3da09b26c2ba42dd2086f04d2833ba649b086f055285f62789b0bc30bd94b13610762761051d878ec2cb60b5b06e38299c7b192f8d853388ac26f1b1f9b0bd388242771b0b6d048687e72671b1e150fcd87fea7b1b2c8111584b6367d420dc69ac6c2fcc1be5258d98e282baa731b085d164687dcc1616171b132a82b742fd6081b0b7982fcc3d160df31ecc4b23610ba17730545837ac7b320add06458995417e60c9a9b86c23ac19d61f73067982c2c11e6168b1ecc4b43611623d289a86c2c3417860b229c86cd15418b9290d955c82e72621b0c0105f8827441ba20991055089c62741b15fd04bb4a83611260a9b05cd82acc3ca52c0d8b528794a681b0d630ffc490363f860b389c06c270c3fc6177c9806c2114148a0bce9ffac37c410ba0ac9048e87bc419160bf3064d899543c2617bd0f71497d67cca0dd09cfac7f0c2e7129f586498327414660bec9f7ac5b643f32175104e849bd618020c5d054a8377c7f6a3be9133487a1a69eb1ef1127ac9ac4105538f5862e8324c178609c317f44fdd62db2235505514ddd61bd62f150bf54edd64a6a09d295bac300418ba0895054a85e7c16862d3492bac2fc419260d910f4682a8c124e0d270fcd8316c107609871f32829b412da0974963ac35841901347584e8891d63e4e0b5b04ed4a1d6141a09c30651481d62ea21f989fdac300418ba0895054a879d2776b0c01123282f043dea1e749edac2fc415122ab49adac7a341b2209d10f9185b6414721f989f5ac2e445bd12eb58f468364412e926b586c885b62756b3cf915d84aad618020bf10608858442d120b57125ac5b64780226a104bd4c2d6606a17f8905ac5e9c10ce1f9b0b2d836ec14b63bd4959ac7e6414b6165b0b3d4f4d64de20926969ac7a341b223be8929ac7bb475e1393586dd82eec3f360c5b063d835ec3f320cd8931ac217413e20b0b0fb9837ac74713c358f6385f1c3f360b5b06dd8356c77a930358b7d87bec3f360c5b0bcd82eec77ab3cf906cc4af5616860a8d055148f5610ba0893054187a0c176925d586f8820743c3a30651f284875610ba089306d182e326dab0df104f887bc41a6208c9068448b5614ca30d50fcd825ec124e1ed90ff285c8a61ab0bf10532820ec2f4e1e891e00878942e461ed911aacdec41a4d3d55840088254552a1ef092aac7e7444aa179c94aac2c2c1a560aeb04f887e54109a1f9c932ac217411261ea304d18784a44ab1f6d0bb68aae258ab0ae30fe64d1565f2a1e3c922ac22ac15561f730b7982a2c3dd62f6497cac7b1c1b8e) (ReplayFast.packedGroup 6 0x17730640830843f2209411db5821ba75370801178d833b477561f9d0fb9825942ee6160b0465832042ca2092106ec4bc6e10020df1068489d2c15161e21103448c6e7cc6080106f88299446222e6b1e7587dcc10160b0b05a5836ac108a33eb068487a2c2de60af306408f7ac165e0b1111ea82654117e1ef10b388e9b4137e32eb06774afae132a31dc99f5cd7ac16223deb85d48dc625bd70ac90f784d7ae14ca23d504ca822fc108a1ef10438831c45d020cef04df82cbc65d71e450f5689b7279d708010600837c42ee60a8b0465832041a120c210fa482504649a3b6b85f887f0c2ea20ca3049387c9c3f360b5b041d8276c3d123e650648827425cd70ced06ce87e743fda09650bb28eeac3ee608cb0bec821bc3f86175106518249c3f360c870fc3832d43fe93bab86f882c2c1b5617b506c4827c25b5708010600837c414020d4106ca857f42dfe222b109588c441282095104228dcac5e561f730545834241a220d311d81827c469120baa9795cccac1001372b8400821146a561f731995c2c2c1b5609f10fa082ed26a57178b04658abcc57e609650bce484ae100216eb0f75833cc2de60bab0f858ff8c1769222b8400837c47b960aeb0b7587bac3ee60cf30b7982a2c17561f0b05da87d041a220d09046482bc27b970df11bf18f52c4e961ec9046485e741b3a176505b687bc41616088b0fb9827cc2c1608cb0b95831ac12d60b1b0b55829441b1a1e3511898b15419a9274b86f8831441a121e0b067985a2a7a970df10bf88344418a23b0314208582a629708010600837c42c7e0b751039828041a822ab117be8250412a220f30fb98582c1516178b046587b2c2e56338b14858b62c2fe20c5099c5c7bac2de61f0b13894b62e521609891f458f98a73170b4306c8895d468ea0aa29f45c30042c2608450698827c42e16088b0679827cc2f961e6b068d85aac6a1608bf06318cc2c10de1fc31bb98328c3d42275c9985c8c4c2fb20a790b32823e26a1717950f1a891cc19a9290b86f88342455e6179d06ce829cc12ca0d650bb285bfc57e60a511b6a837642e160cf3060585d2c2ed626fd0b76822442f2a0b1916864afce14ca17d906e4821bc2f620871063887f0c19de09bf06518204c134a0a19049387e6c7b292af386f887fb43d9209c9050e85f64137e086f05ea87f0c4ce120f3858589c4a7ee70c5d06de879526ee70bf105328324c3f861f5106518249c1a4e1f9b062d820ec3f0e17a710f28599c3d12080d05a187fb43e3a0d9d04e9835b4124a32a09a39c5dec3e7124738fb682ac41b3a1ecd0526481ce14ca0c7917be8f98c100230b3054585a2c3d161f73067985bcc16160d2b045582bac19d60af306408211413e21ef10fd8859c42e420d1d0f1a83674109a1f949c59c250c1bda0d749859c200478660c810bb9823cc3ee60cf30585822ac16d60aeb0f958e4ca6a670c7b06bd8f09272670df10422827c43de20b310684831c415920cd506ce878d4109a16ec9e19c200418020c2104a085a44108a3c93058585c2c3e16088b0fb9833cc2de609f30ff98582c119608eb060582e2c2e960b2b0f758252c2d562f530f908348417b2086f0fe185d44194609270f9387e6c16b6083b04ed8f99413a12f538400837c43c6a1f951c29824843e320da91929834242e221f490f6487e442f3a086f06b287f0c3cb20b2f05a188b5264a70df10bf887db42ca21f9d04b28376270a70df11ac985fc43eda173106ce87e741a3a0d650b388292411421f11058c829626b270df1068485c443f6208a1047482c647c9a0ae90b2c821bc165e0b43185248a4e108a1ef09e49c37c413e21ef10fd8829c42ce20d090677826fc2e622b13045f49c4e108a1f3104f84ac4e14ca1ead1e8948c4e3e4a36cc9e89c791471f92d1394898fef26a270df104498bcc459b129138bf58fb64422716f316b44f84e1be23fa104494d84e123a0d089309c940c7e0638131e098884e50261e9a9e09cbcc43f3a2f31164885e7270271e8b1409c5bcc602717eb1fde4804e3ee6313c9ff1c7d045fc7084504f84df8e10020df11471823043e820d111e7182db4108a09f1058585c2c3ee60cf3054585f2c1a360d090631878742f3a0d65057c4f38e1be20d9d1a74878746dd20daa9471cec0c1b560bab0fb9833cc12160a8b0bd585c2c7ac625d506ce4f58e1be20ced0684878742f3a30f10bb28db5242c72e631f31c57f42dfd2e638400837c42c263c2316d1832042ee608f3057987dcc19e616f30585836ac15d61fab0f4585ed419da0d090f0e85e7461e2176511d24b68e1002175514918aa8c5e460a8b0b4587dcc19e60b0b0fd58211441452aa3840085ed43f3a0dab05d585d943ee60cf30bd585c2c41470cf50f1087bc25e470df10676834243c3a08510bce87dd412ca086b0fd88372413e60c4a9491c37c415d616eb0fb9833cc151617ab05d5833d42f6a08511ea04f08e10020df119c185d545b860aeb0f7587dcc2de60a8b0bd587c2c19ea08510f10834241b120af096e1c37c459863ac30f5a821243c6a0d090455878743ee617ab0fba4eb0e1be20d9d14ce8787446860d089661c20041516168b0fb9833cc161608ab0fd5878d419ea1eb50f1087e742eca1ef091a1c37c410921f8906c487e7412ca17651321826543c6a34e91220832aa4c87080104f882c2c2e161f73067987b2c105617ab058d85f2c1a360cf506718318c12421e210582829e411f133838400837c419021773047982bcc3ee60cf30b7982c2c15d60d0b0fd587a2c59061e1d040e834241b123e509641c37c41b3a179d1878821242eca23a506844fc0e1be208930fd6821b41b393b0386ca88f5256070df1044987eb410da17bf06ce8940e4b1a3fbc9c81c37c41126090905a285d143e8a08c5066287f5c2dee1eef0f0f8347c163e0c9f054f83024132617931dbe821146ff92ffd8b50825026ffb0a651fbe8267c16e60c791fde837ac10361f7305f982c2c1be60b0d055688db475fa277d040f49bf62f520a589d7ec200471fa))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdf105f885dcc15e60df30fb985bcc17e60b0b051582bac3d16081b04f887bc4173a3fbd1b4a85ec43fda0ac90b4f825fc15fe0d3f06848da7413120b89049382b943f361725041d85cec7cca34870f444b13e1ada09fd1c274913e632a1ef09c27c200410ba089314bb828041a8229f70b5187a8c13460da305d185a7c12fe0aff069f8b1ec157e1f7d10c7c300417e22f7d1b4e82504124e0d27059385c9c3e4e09510fcd8316c2cb6095b05ad8e62c10760c7b0bbd827ec2c8e1ec70fe38251c11b60c0704ed822bc2f323e6516ae827442f523b250f5085a841322240d0f44859bc401e16ef067487c943e321e051e0e8592a401f0a65062e879145626380d06d2832142f1a1e3d18f4878542df21ef91cfbc2954199929f78400837c411260afd1fde837ac17d617eb040d87dcc19e616f305f982c2c2c960a2b05b58292c3d160df304f88f664198217890f8c834242dda2f570fe982b926aef0c5d1b4e8280c3c7929779e6b8f9dc1a7e3fbc9f3bc20041be2085d044987df415fa3fbd1b4a8268c1b46169f04bf82bfc2d262f7d1b4e8249c1a4e1f270fcd8316c16b6083b0f6385e9c3cce0d3b04c38276c7cca2d5d1e5b832042ee61f73058582dac13e21789065885bb2796f0c0105f8829941842228704a082efc2d220bc104e08274467d20b51197887a242dca17489e9bc20041be2085d044987ffc19520aa90f47835745832164b0f258252c3ee616f304f982a2c11961e1b058d87bac111609f10f788a75c153a17890684831c4199208c9043885b8c563a09d90fe985b0c541929d786f882e7415920b3106844bb5e7bce2b67116b49b5e173a09f10f78834c4792122d79fde8f35e1bd617eb040d87dcc2de60bf3058587a2c1be6314497abc22947299375786f88224c153a1f6d0bb68bea41a113d5786f88224c3ca616ed0f998312415c9315785328ee5c3f660b7315b38995e7cc60801042e8c03450ae0d15058a858dc2cbe3857994a878d250af3f970f078940c7e053f979ef38e834747537979ef38e8345a253b978400837c44d2e17010f8087f44136e2597863b8fa5a732f3b8d05b682654448216ea9f4bc21145d2f09f1100982c2a4d2f0801053282174442e0d15058a837bc2cbe1e5f05af85d7c2dbe1edf0f1a822ac15561f730b7982a2c15361eeb1a898bcc43f3a179d0afe82e7c74c22fdb05ef832343f3e0c5f063c8d49c1b0a36d0910bcb79c3c1e170f0f4782114702f32190b258792c12961f730b79827cc15160a9b0f758222c5e622f649ef3c57f42f1d2de794f385a8c3cfe0cff1d1d4a79e14ca085d04498c4ec3d4609a306d182e8c3f26085306ab859dc2d3e097f057f8597412ba169306c98909c108a2095063c8cd9c56cf15fd05ff4cd9e6c4e080105328869c19022c7b055f8a99c3c8a16ef1d3687ea43e62170b178c833e254cf3067069f87a346a4e0bbf143387dcc11562f7a9433cda1c1be1306786f88b09c1b2a0abf1ed387dcc1516096b0684889ec550d3da78585822ac15d61ef10f1a85e741b9a2a8690d3c200414022287129382efc14ca0c7916538b09c48fa0abe9653c37c41a7e1e8d17be8d49c157e2f990fce85e746da223270fb982a2c529a207a9193c2c2c52aa2d279eaa878d26a4f1ead1c7e4949e14ca1e450b77829c42dd23a6d127a834126c4f0bc519434989e15d61eeb1513c7dcc2de60a8b0f858c512584f3b8d14d08afaa484f0a650539825941aca176505ff831e410020df105328cc1c650e38c7050088a1c177e34c70b778791448fa0abf05b68afac6e1a2f9906ce879ac710e0ac9067985c2c3de134c785388d3d4590d38c7840088d1c7ef61f31064085dcc15e61f730b7982c2c3d163a2c91a3c20041be20bf105328ba1c19021773047982bcc3ee60cf30b7982c2c1796166b0575835ac3d1609f10f788afac1a120931055f87d2444f60ac90fbc82efc1b3a2ce90f568ec2445420d6d1ff88269c7cca1e89062d878943d222cb09743c7cc47ef536878545825ac44f60d089543c91f4177d328785988fdea450f21fb0b38881a2590f0a7104824d21e16a20a289243c596c1b4d388784ca831343cd60cf3065585bac3c6a0d9d046a85d541a393307869f82c346a0d3d0785aa820741799350797be8b2ec78f60abf157d8bfec177e2b130f5685bbc71fa3f7b05988e01c3ee60b0b1d368c8047459380786f882a2c1056096b1b3d834225ff70df110fd87dcc16160d2b05b582bac13e21ef10fca878d41b9a0d9d18fdc5e242dd921fb840085dcc12d60c810b388235410592afb86f88e5ec177e2f7b0fb982a2c1056096b1b3d834241a623f7b910e827c25ef70b0b069582dac15d609f10f7888b141a621e350b76837341b39397b958985bbc3f523d1d0fbc897242ee5367b913d82efc562616ef04388241244f70c7111e64f1ee60f62c7b8bca8d1ee116209f10f268a1ee4342170a983dc867440f708010600837c43ffe177305458232c3c360c811ecc830842e1609410679879ac6d760d091e4c82b0c757536bb8fb685cc42c993abb8fa48edac2cde0ae90fc887f62597708ab065585aac3ee60cf304f985dcc1516082b0be58222c425a2b3b8400837c47b321ef104f882afc71fa1ead12ae82efa62770c8d116d8ac0c74752e3b8f898b0742e25263b91098bcc27477084519ed4a8ee2ee60af30fb985bcc15d61e9b0fce8f84c2f39283b854d87bac40771f9d0bce8bf6e1be20893060e8287451212bdb86e98794a67b738131fde837ac2fd61f73176d4976e18b609a69cedc316c128d29db85a182a8c44d22eb49f6dc5c444ee12edb8b7987a6c5e6220e49d6dc37c43d920c50996dcac0c5a2522db85328217411260c83054185a0c3d06098305298215c176e171f043f829743cba1e9305c98c52c156a0c7904008b6ac5f360aeb0b7587bac3ee60cf30b7985dcc17561f0b064088c441be2205b1e75833b42f6a0d8917f14816e10021e2111494be6e463608010600837c442c6084511888ea6c3e9208c90f7882c2c3ee6) (ReplayFast.packedGroup 6 0x231104938349c164e17270fcd8316c2cb6095b041d87aec19f61fc70bd38799c1a761efb04c38329c1b4e0c071f328b57440be094104a885f542d4209d11cc58e0347582177d04c88f3a443ca1f6f0b5f8238c2f5e0ce90f3887c643f9a22e10b255998618ba369d3bd08249c2c863758a530c299410ba08930fff8ac744c7616a30f518268c1b460ba30f2b8355c2cee0d8f0b4f8277c12fe0aff04ff82ffc1a7e0c7915af96884fc4177a186008299418ba0c931b4e8cb34124e0d27059387e6c18b6165b0b9d833ec3c0e1f870f6382f6c3df6160704c38599c1b4e1e3d06b182c4c8d421e151f3f9d104136617f916df87f0476ea0bb0a350c2fc414ca0c930b7285894144a3abf04e987a243d663486ae50c300414ca0c5d064985b7413860bfd065188c44453a0927069382c9c2e4e1f9b062d8596c12b6083b0f5d833ec3f0e1fc70bd38799c1a760abb0f7d8261c194e0da706038f9945aba205f04a082da412a217d50b5082034701a3a5d0bbe879e43d6632410bfc5f88659d232871fbd832c43ef20abf05e587df43ee63806ad10c2d0c1b223f7b065882afc884209c305fe8228c4aea34f9049382f4450225400a210ce47c663e2c5d1f32950029043097b06bd87e6c18b61ec706938d5dc138608a2a7e0c300418820a4118ef87d5a8f830c0105f88299418ba1fff246087ca42d5209a90fb38339c2dae0df7068782c3c191e168f06c782e3c101e0c79346082dcc527e08f705a18364415b2097b06bd82dec3f360c5b05ad820ec2f4e0adb069385e1c7cca274504e88228c16a21ef50f44837b412e964c18f29834241ba6098905925a3062bfa1f8ea460d2904122e0bf704af8277c45ad7f41853282d0c1b221e750f438261c1b0e17870fcd8316c2cb60b5b0bd38349c2d760b7b13a285da4124a1ed8a6a0c7e9c14ce0c5b05ad8211c3c76206505fa5a50617e2083b103289692a2830b4306c8879d43d0e09870bc387e6c18b60b5b041d831ec15b60b7b1f329e10294831fff29c0827fc14ae0a8f3e20c31fc45ad5c4186e282b92d88309730b398274ae8830a650f0a87fe42e0a1e78bc20c29941b220c251f7a5210617a2169114af541061be20cc90b64827246eae0b9cb7c0c20041be208930664834242f120d3105ce8320419661671068e54e0610020df10532831745bfe0d0106f082f843fc20d67060b8265c3f2e1e5704ab85c5c18f22bff05b98ad7c3efa3fbd1b4e88c441bd60927069382c9c2e4e1f730fcd8316c2cb6095b058582d2c10761ebb067d87b1c3f8e17a70f33834ec3df6098706538369c180e09f10f788f9945aba47010f1e8590ca6024c010f7351c0618020c5d0b6e8270c40be2ffd218054c06a8020cb1044b50c0618020c5d0b6e8270c17fa0ca311888249c1a4e0b270b9387e6c18b6165b04ad820ec3d760cfb0fe385e9c3cce0d3b0f7d8261c194e0da706038f9945aba205f04a085f54701a3ac10bf3879c4152d4c0185d48371418b15401860082fc414ca0d9104e88254416a209410f4485954138209ed0f128fad41aea3de9059d4affe2bfa175699ffc31743c7a22a51ece4b7fe1be20893177f87eb410da1e0f0b3f8940c17392eff85328bb5c2c260b7315588c4fa65ff0c5d06498590c12862fe89a7fc324c41fe0b2304e989a84124d20ff85e182f8c6a1a3d350bd949dfe1b1221c49dbfc37c41bd617eb0fb985bcc15d61e8b1b0982e7272ff0c9304e987d8c13c60b129f3fc324c193a0a030b218da74659a0927069382c9c3f360c5b0b2d833ec2cce08c706d3879e42cf20d63114e82c4c17c6081304e9894d417592dbf85f88acfc1ac61eb104d8825241a9225df0bfc4bafe71ea390c9b5fc7acc101926bf850982c4a757f0c0105f88299419260a250b128358c3d1209d3058985f2410520bc306f18203417421fd49d9fc7c7413a52b3f862e8249c1a4e1f9b062d87b1c3df6340d0f1e4a4fe4e4a39de989fcc77c6abe0ad70b3b88b5a6c7f1f9b04938e8fe3efa369c951fc317419261e3d1c8688fa41b8d343f8ffd8301c3f36095b0f6385c9c6aed3fdf9eef8316c138e3577049387e6c3d7609fb1aef4f77e137615fb1aefcca94190925df9fb9835d273bf085d1e6b8cd6263bf0c0105f88304414220a890b448315c16ae168105c087c5c56be1ed104f087d6c11b61f9b0b2d87b1c2f4e0b27104882ff46aed2b5f84ed8fc7c16b60bfd0f938da726abf3d37120f4957e2f8a1f6d05244a57e18020bf112588374412a20b5117104997e12a209409d2fc374417a209510b488250278bf2b81065187b1c5a821f9b066d8b57260bf0bfd143a4817e18020bf105328324c1502169106e082f04138209d10ba882d443d1238b304e98278c453e17b304fa85bd42efa16750b0c879147b51229f853285b943dca0ba50ba482c4c3cf209ed05fc87d8a7e3f0cdb04ed87e6c16b61ec70f938d5da663f083b051d87e6c2cb6092706e38d5da723f0c5d06ad88c4416b60a031b084b87e18ba179b06ad87e6c16b609270be3878f41406164305514907e10022c4f1b97828041a820c01042e8224c19261f7d057e827f442de396f0fb9837ac7f7a36950f518268c1b460ba30b4f825fc15fe0d3f17be8b1ec6d3a0941055f8249c3e4e095110c787e6c16b61eed041d87e1c2f4e09db1f328b57413a609d10f5082f0c3f6a17f49cb7c37c416160aeb136b485be18020df105f88299410ba0893054585a2c3d161f73067985bcc16160aeb067585fac13e21ef105ce8fef46d2a08b10ff682b2413460ba30b4f825fc15fe0d93069f8bdf4157e0d1d1b4e82504431e1e71049387c9c12a209ed0b7787e6c16b6083b0b9d8276c7cca1e8906d28c4326e5f0801044987df415fa09fd051a8eb3c1902242f054585a2c3d161f73067985bcc16160aeb067585fac3de20b9d1fde87ec42ce20d93068e490be10ba0893136787dcc1bd63fbd1b4a87a8c13460da305d185a7c12fe0aff069f8949c43f62b3b05df85c2c6a4e0cf3055f879ac189926cf85858c512759f)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc01062e87ffc2d521ea904d485a3c101e08f7057b836442ea20b430fe182b64167260299774825ea80530a65062e8324c3ffe75c905c185e0c18ae17b7047f82f743c7e0c6f0b97836442ea22d153e08827441bca60c9066d5d72618020a650fff94b24de9208770f3b87a042f02173706eb82f5c1b220b430ba887f0c8ce208a3059387c9c2cb60b5b046d8276c13c21ed0a964c300417e20a650fff828442c2216570f8b82f9c13ce1fc305a19fd2411467c11049382794c1931f9b0bbd85ce2fe930a650ff28f6d2de930a650fff92d24122e0a5704ab85c5c3dce4e7106f352d2614ca1fff3c248585413ca3e65041d830ec1476163b0f1d87e6c18b6165b04ad82d6c3d0e09270fbd8371c3cf60a67332487cbc2f9e76498bcc959262ea239f4b324c31743ffe72490bee857fc5a2a1e6eb924c3174889274490bcf82ebc412217510fe19d422e8930d9105a18fed48f6144498fff9a122f0931fff37c49a12613fe1fb7054787c7c19be7c40a024c20847ee57f8985329b10419256f89853283174f3121edd0bee82cfc195e1e6f06c882d0c2ea21fc304e89f0442db609db05b98596c16b60a270f938220c3e45798985329e224f5120de50ff2828547f4a4e890b1785f3c13223d64a744c7a44fee209d105a185d44175d7a89be4499fc43d220baf0ba8857f413a24ef10b9f5f226145e162f0be7826442ea209d10afe8ad7c155d7889860082fc414ca7bf13184828bc2c5e17cf0ba887f0ccee217a50f44820ec7c321f9b0fad8336c13a20dd10b4885a8413c16309b3f885e7c175e17510fe1994249c117509990a859f43e71650985f882994192617a50fd287a2410761e3b0fcd82d6c124e0a6714f48228a9c130c5d3e048336c13b61f9b05ad85dec3d8e17a70f9387ce4642a167d15c05f026180209d106e887b0448ca16a115f48c2943ef60d43062d97e44150e0cb4a804c300414ca52f104e8837443d8224650b509abc457d167f186009c3c418b97bf1860082fc414ca0de50ff28285478023fa50bd387e9c14ce1f9b062d82d6c3eb61f7b0f1d87a2416a209d106e887b0413c22be905d7836442f9d6ef1841d87a229de30cdb04ed87e6c16b61ec70f938c17c64296af1985285dec3eb2338ca978c299419b61edb04ed8fe943f36095b05ad824941076177b0bd38301c3e4e235913a25c3c6c6e25591044a82a54a2817f718532837943fca0a1537585ddc63d12099104e859dc67aca37e514b287e6c19b6092704518250c98a16371860083174ab220895054a8360413ba7f40aab8c29943ffe0c83042b82edc111e171f0faf821fc3efe0cff0b1f82cbc10de4e7186c882d0cb56217512338c37943fca0a150b0a8fe9413a17271869482114f761627185f88324c107617a73a388ecfc3d117471864985e9c3cce09d305f18f132b0e30df12fd88224a90e3607106f85c1c63dea16f50bd9581c61516178b06e483422bf630c1d050e8af829f63083b198f87e6c17fa359ca3d8c3644b5617bb1853287ffc96a20915068b824dc2fee1eef06f78597c3cbe0b5f0baf8337c2dbe1edf05cf831e4dfa25cb138d8c3644b5620de50ff2828542c2a6eb19e008fe942f4e0bd104e887e6c12a226a4ad58c2994ab2217e51f32820ec74ca1f9b0fe1902c2b9630c2f2a689a2c43c760b5b05338f0042bfa48b105ef5a2c67cca7f30a458c20ec663e1f9b04e1902c6124e08a2bf98c300417e20a65064987df42bfa0bdf05b98da7446220927069385c9c5aba1f9b062d8256c18f6177b067d87f1c2f4e0987060385e64d462175104a882d4419a24d9104d7825043d120bc11c59879d413a616f513c482dbc174a34feb518c300417e209d10b488264448ca1e890b5087a841542240d04d7960c4701a278905b7560c614ca7fd10b3c89e2416de1e4506d28ff7affa30a6504a299982dfa309430b218e3d4d9a2095105a89af447cca7dd0b5e8c20ec3c761f9b05ad8249c14ce48d0bee8c2fc414ca0c5d0f4482644a9a20bd10fbe857f417be0b731b4e89194124e0d27059385c9c3f360c5b0b2d8256c3d760cfb0f6387f1c2f4e1e67069d87bec130e0ca706d38301c40be1e3cb668dad44e1a209d12a68c336c13b61f9b05ad85e9c3e4e48d19e008e8fae1a30c01062e85a4410ea7251066d87e6c2f361f870f63825042fea17d50f1e56d46e4a209d0b5a8d394414c94b5185328217411261fff328887d7419060a8304c18294c2ca61797042b826dc176e088f0b8f87d7c10fe1f7f067f858fc18f266512728c58547cca363f041d5994614ca5a5105b98f98ab4a35591059792946675a3deab928c5a441322087514af83344bf222464b628c7c743d114c518600831742d220991043a8a57c19a25f9104a08216c46220c5b053e8211c2fe95f91860082fc414ca0c930f5082a842fea084706238316c12b60c3b0fd3822ec3d1209d30f8e8219414514d9184a88334477695591862e82d0c1b224f112b489f04413a2398b04e187f0c19b60adb19ff87e6c18b60cbd1a9955a4618ba175105a8912446d3a08a304e187bd467fe08bd065e879d43d0e17870fcd82d6c18f60b7b1e125124617e20a6504938349c3f360c5b041d831ec1af61e890fcc878942db14f11860082fc414ca2b5f24108274417a2175104a882d4448ca0dc1180a82b643c4a1f990f44879ec12b6163ab288c37c411261fff350882d142e8a1f4504628205c3fae16f704fb827bc3c3e0b1f0f8f8327c153e17ef0fbe8dff2d423080106f89d0442e021fd1063b8ba5af8230b4306c88d1d411454c118b12894d2e8230c0106f882fc414ca08930fff91f043f660c730539825941aca1e9d253085eb418da1e9706cb85adc3c1e0d0f048f8257c3f7e0c7f0b3f879fc3fe20c3f05bf831e456be4ce11c8f8cc7c7cca2d5d3b7082d0c1b22482104e88254416a224650f44837043c4a1ed8bb70c7ffc125e30130b798282c3e96161b31708ba0413fa0842b170c30041222171104e89b3861a82265ea670c300418ba16dd04e182ff46d3a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fd50bb8820643d094885866d8276c3f360b5b0f6385e9c3e4e7b99115853c167f3a3cf9258287e6c19b60927162e897a445614b05841d85e9c58ba2475115850c1614ca647905678593c1b9e1ed704eb8273c15ce08cf04a78213c169e0b770fc29e014182a0a150f7283714840a0a7304b28239419ca2f3105e78932415361e450fb98ba74149d42058532943e41a520c4f3a2c832e4dc720bcf0f228293af00b0d2928029a01612ca0d6504728f4b2a00b0a653a2c82f3c16e62b5f27d88f994908256792afc85c941b8a7df90627832e4e7f30ae51264828ac544e1e2abefcc2fc414ca17510bd29ddc2ebf309910f44557e617e20a650f0a82714a1f20c4f065c99be4b94266610b128289414061e891c7a8bafc16a25b50b37cc300417e20a65371c8293cfef20d250f4482d4413a21691123285a84154231e90fcd8249c6d3a0bfd1abb8ff7c178e2f590b3c543e63f86175133b8503e619726e38bfbcc300417e20c9326bc8249c3f3617db067d827ec2f4e62713a38859e413a60b09058e87acc2d0a0aa10bb8535e66d3a0bfd05018d5dc71ea2ebf04e382f1c547e7251062d8256c17c63d6504dd857ec15f632a51992559e6180e343f04ad82ff42e4e369cb53cc23f4f3b14a79853285e9c14ce1f9b05ad87fec3c766c799f328785298f31fc50be285bb452196479860082fc48bb217d10618828c42c621e3106b382b5c186e09370b5b82edc2cee1e770f4085e042e12173706eb87e1414ca4dd92edc83514bcb20d76aedcc29941a5255b905b990ae2ab731f7d1b4e899e4124e0d27059385c9c3f360c5b0b2d8256c3d761e070fc38351c3d8e17a70f3382aec3df60bfb04a38231c1b4e0c07265c90ae6e8b20d76be5cc299412864c10b65cc5bf473194cb9862e9ff641b8a40b90b6e87da451b2169905eb8206419726e390beb502e618ba08930649832743c7a1643271c8274c1ba60a633eac87c4cbc721f3705d6832c410260c2d0516827c42fae0b0b0f8587dcc2de60a9b0f158794c194a0ae5065c82f5c3f8617510406578e63dda39f6b71cc7c94ef314e3985328324c12a60bc30592930e413660de30f5982f8c3c2a64590fea82464101a16d1202c530e614ca0c5d064e9f5642e2609bd04b185a64175a34c5058e824643f4a17b2bfecc31741926229d2dec8274ce7b21e3d04b48358c10095bd98532858943cc61ff8b9ecc327413c67d5905b182eb41baa0b1d06965376612ca0d650472833947a5945d9b06c9e362f3b316fd185c8e6341bd60beb0bf58206c3ee60cf30b7982fcc16160a2b05b582bac19d61e8b0f4d837cc3de209f1216c9be0415c942d9844987f142f8a1e530b768edfae9b30c9b226c82fcc191544d995e68c332f1b341e938d49ee64508a70d98bd388f14e1d160d9862e8324c2d4617a30fd18255c14ee098f054f87b7c3cfe0cff059f9a564bab20d853eac829142ffd7d59bcac82992bab30a652aac83514bcb217feaaacc2994bcb217ff3cacc2dcc2e060b12b4acc7a9c1b4e1f9b0b2d85e6c107616db365457966617217eb0b7987a2c77423cd6b32cc338479f21f690bcd87e6c19754a598bcd8296c3f36165b066d828ec7cca4840b62cc34a498b30a453a2ccf35c6171545986b88aa82c8b31fc30ba88a592f0b30dbb0bdd87e6c2cb6179b041d85b6c5ab9405997ca9ae64f7320b27195882662ef330ae51264878ac51e23a6cbdccc31743ffa7aa8b5ccc7c8c3ffa3b14b9ccc300417e20a652f4c8290418220a110b0882d5c3e2e16e705a19326413a217e50b6c825ec1af61f9b062d8349cded15e9986009cfa42c8217d106b382b5c186e09370b5b82edc2cee1e770f4085cdc13ae0b4306c89e26499330cdb04ed87e6c16b61f2737b45e26614ca7c190fcd831ec3d8e17a70f339bda478020d2705938316c2cb60d7b04c38329c1b4e6d190fcc85d4413a21ed104f285f94614a0899180a5b46614ca085d0649882242db20ad904e982f942fca16e50612859a413a20bd1175f82a64177a0d290fc28f35c15ba5a190b7e835dab433397f04f194864e0e21e74a90ccdc8413c60d4d05895f06614ca097b050387a1c124e48193d94827443da20aa30bf2945a290330c5d0ba891fa411460aa3063e87bd43c061e75175a8bafc3dda1e54a3f4cf004ce520c670fcc8256c3cf573e9853283174cdd20b430f2182d3c167e179f38d4907a43c7a1ffd143a837943fca0a150b0a8f0047f4a70e8a0f4c7b1c1b8e17c70fcd8596c16b60cdb347459ba614ca4ae906e78353ce3620b4ea574d5da41b220b3f0bcf9c6a4ded21f9b066d9c3a4780276a906e385f1c2cb60b5b3474c28ec1ab64ea8b874c219c14ce165b05ad8296c3c764ea8b7b4c7b1c2f4e3c013b5455da618020a65062e985a4112a0ddf0bcf89bd47f6a1e8704c385e1c3f360c5b05ad820ec2f4e0adb069382dec7cca274505e882494a2d30a99180a585a6e3525a69059f932a411460aa33b5487f0c3d8e59a90fcd936a2b4d30a6536d4837943fca0a150b0a9e1a42ea21fc3140c827447fca0cdb064c87e6c68e578699d32901a43f360cdb26d48274412a257a8a034c5e6c18f63cf90fcc8b1746b8a16d8abd4d4ea42f360a5b0fcd8596c19b6097b0b3d8d6d2a7530c011e7c8250414d2393506cc5b6a63efa0aa2a6d4c336c12f60bd1054c8f3e4566a0ad8acd4c29942fca3a651f325c6a6124e1f270fcd82d6c2f36083b04ed93aa679f22d5cbb54c317411460aa3063e9eaa63c061e3cad54c7b1c1b8e17c70fcd8596c16b60cdb051d8356cd9533cf9162e532a614ca0de50ff2828542c2a3c011fd28219c17a2165b052d8f3e2c1530d193938822e43eca0b650b5c82ae4aae25b28b394c29943fca24b4bd94d19c414c95b29b1149b4a4865255290417834bc805143298fff8227c14fe4028b694c31bc3d5e1faf3ae4554a617e20c930fe1938a480520a6d0b36825b4147e0b430ba88bad43fea27b10f43538a617e20c93056285b143d8a1fef06c885d4416861739301485b62c453) (ReplayFast.packedGroup 6 0x4db5860082fc419264ab5355a95054168a0ac50f628305c106e1ef706f785c7c2d3e7ab50ff791ad43c9e3cf927ca51ad61a526514bd5ac2d0c1b223f74b55ad0b5419254ab586499d0d485aa0c01062e8224c19266c352d2a82d14106e1ef7048f85c7c2d3e0b530fa98793c105e097906e29a6543d8e09c72e4a8f0d43f360c5b0f57836a419b60dbb0f438589c124e1ea704dd832e43f0a099905518328c3e2631290474825f43f0616bd06618218c150217c104108230c12321ed1050285e443dea167506b69f0d42de60acb0f4d8366c3fb22f3104198b032f86b09cb0fe58c522d86b3cf90f27890b2e86b0d19296a821847ce25ed52e6a9ff547b4a16b9041789b343f860ca2bfeac2174a7aa43d50bae87d742f2e09b70b8f8e3f4155a0d290b1f82434627553d5840b834a4720543d5bcea85d9c11ae1ef70f078e3f41a520845055693052f3ab6e5524ea8305cb4a949d58694890b41bde084505569f05462755ed584cb82adc121e1e1f0f2f821fc12fe0d2f0b5c834a4108a0aad210a54b5619267cd5216ac7b4cb4a97cd5aa6a973562d3e08af1c7e85ae4a22954d5a26a8305cbbc944d5b46a85ae4105e5de4b46ac37c411265355048482d142e8a1f450462833143fae16f70f778347c181209930bc98e3f41a520b611dbe54d5686aa171f2ef250d56d2aa08d70f7b8783c71fa1ff7069482114155a0b6104868e05ad2ab6e55290a85e141bde091f0417834a416c24d14b72ac20041be21f010fe8834a4155a7a5585b08fa5ab4ab0c0105f88299419260979290a85eb414da1e6d04b68265c172e0ab70f5b8243c3c3e1e5f043f825fc2ea60c79358a9fc54199e3cf931ca93e5657921f130b89982543d8e3c350fcd829a4124e094111148328ac72b0c0134ca87b1c786a1f9b0f238249c3d4e0ca31894820843f821f4cb4cacf3843f360aa72d4a8596c164e0aa306518d484134e0ba7062d8256c15761fbb2d0a56a5618ba17bb06d3826642e2622a11b0482df414255c95860087b1c786a1f9b066d836ec124e1ea704cc8328c62521e390be087b42c12b2c1d1ed88aec2fe2b17853d8a57c5619b609db0fcd82d6c3d8e1f271d4051c563ee626b8bd8ac34a416c25d14b58ac5e6c1ab61f9b05ad8249c3d4e17c7150457456ea2a0d2f268ac2ab4527d751594ed828fcca2b0aad30725145619b616db0fcd8596c3d8e0da711505445611260c530f2b834fc121a0d2905b082ab462ad5615860082fc418220a110f685685618ba3cf906cc8e7844e9152158532831e4485942159dcb9f056c1ca6814ae0ac25941aca3d2ca60ace05c121a1ff6aa0ac29942f7226dca20ac328c5a420a5f13665a0563c1a4b50a40ad839474761e0d050692d42802b0b0704aa8316c2c0d6fe58400827c4494a1ef0abf2cf9c4bbc967e58fce85e7411da3270adf2c20ec5ab96be58bcd8356c3f360b5b068385f1c6ee17de5a57282f42bbcb51e53af29f3945ab975e5841d828ec3c761f9b0b2d82d6c124e0dc705338a112a3cb0a5b132c88c4283cb0bf125728fcb417a20dd10fcd87a443ca26ef0a372c30042e6a33f106d08a00295cb0cdb0b6d87e6c2cb6179b1be65f39619b609db0fcd82d6c2f3617a70f938f00478bd78e586008b88417e168e5860083174112a0c95059a58396121a32daa072c7f0cd2ca6d650ba8890342ef61f7b047d87e6c18b60b5b049382a1c148e3069065a824d42fe97d6584008598458e96d658ba8890342ef61f7b0fcd8316c19b60c3b12fa5a59614ca0de51e00880641a7161658f939f29416b60b511bc05b9962d720ab93c445d9964a9a30b8ab32c300414ca0c5d39cc96d14122a0895064a82a54122e0b170f1b834dc17ee09ef04af87d7c13be0ddf04ee87f742f3e0d4f05179ee94e74a1fb306f282dcceb8a17df06d7832e41a520a45353c5ee9614ca0d8506a2979642fbd73a585329ef142e4a09e532d2836bc197255a5067290692ab4b0d292f52596963f8617510bfa87e1c108e1f9b062d8336c18767df8a0d2c35942eca3d2caf52c7e141b8a78a4a752c2fc4bf8a56a586499ed1413a60d2704a18316c130e0a74b952c5e9c978a1f9b066d892c2f94b0bf1049387c9c3f360b5b041d8276c49621e88bc52c37c4112624c90572828ac2c561e2b049587dcc19e616f305f982a2c11d60deb054d85dac3e1609eb185c85f7c2e06412538928794c1ba6552505ce82bb4489d552586f882fc43fda0a1d0684826249a8244c4b892c224c15260c1d3b125049611260a5f3e1282a4cf44a762585ce958961be209f11ecc8c7eaf44b0bf10ff68aae4131269410fcd8249c9a827b44be12c37c411261e53321282e745bd60d1cb212c37c417e20d6d0bb682bb410be0d090f5687d245a427b452fe2c5e9c14ce1f9b05ad87a1c3c7675f90b3a5ef16a38a1703362c85f7a978b0bf10bd38299c3f360b5b066d878ec40ca0dd0a6e2c2f0c56b175c58fe185d442fea084705238316c16b60a7b047d9d922a38b40c5376285e9c3f36097931625bb1619267b45069385c9c18b6095b04c38301ca98a44c504a1824cc14e962c58efd87fec3d0e092705518250c164a54c584c88f6a42ce944c585f88324cf68a09d3049387e6c10766c5134a05031614ca4a793da28249c2e4e1f9b04ad820ec180e6c78bda2cea7419255b45860082fc414ca430504208378418220a110b088784416ce08e7050b8345c1b2e085706ab82d5c2d020b810f84822243e2e16e704f39eca4910a09d10b14827942fca0c150fc29a014c48a17033a2c87d5ac48b0c5d0649832746d3a0927069382c9c3f360c5b0b2d85f6c2ef60cfb04fd8781c3f0e164706a387b1c2f4e0bdb0f7d8581c130e0ac70b338231c1b4e564905f3832e4e8b21f5720c2859e41b8a6e390ff39b2145e9209d30f1e8cbfc14c61e753eac87c4c14aa081305d65061619264a85114e8274c17866c850ffa85fd416e20b1d0bc69cf643fa94a8584a19f2e43cea097514fa82ec47ee60c04b642c324c17861ff50bfa82c743d66))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x26271d3687e742f3a4715058556e763d1a799d340652e76f43a1e8d3cce82b3c109e644d0fa787df414ca3527060a87b941b8a4204bccec5c0ce819599d868c9aa74f43a1e8d0fbe82994772e16b91ed282cbcc89a1e2f1a9387f0c2ea20c150f7299dc2d53b3a3b247a832343efa3b973af282ae47cca086f2f8a87f0c2ea27d1cb24eda034175e17513af297c547cca09d10f489b992c13b170f32a683464108a38170b5c82ae43eee0cf7268e82ad43efa0c8d0fe185d44ebca5f151f329f47613a21e9132849f0229a3b48f50ffb5d47611267a1d06298795c1aae0c770b3b8363c2d3e09df0457834fc121a461d330e834642d721f7d134b59876981a09cea30ed3034bae97a1d8fc29d072b43b0961053083202943b450d0b0f5c8761be216093b06588761002085d0640887ec11aa17bd13185d07610020df127f685c043e0217d10fe882d9c19ae08370f1b826dcba9a4c0d1f4b87b5a9fdb0df10449997b43f5a086d06cb85adc3c1e0d0f048f8597c12be17bf05ce82bac3ee60deb1fde957b6981a08ceb2f6c224cf5da16530bcb8215c176e088f0b8f87d7c165e163f04869dbb416c2454cbb76d3034159e16b90fbe8ee5af5db080106f882994deda0d0105808378417c21fe10b048359c3ece0c17048b85c5c3dce090d21a69d8341a8a0ae70b5c8371417520c59100982d2adedb556d0bcf85cdc2fde0b9f0ffb8203c3fde1f1732169f5b4141a636d8f06982a4c0997d6db226820fceada3a3b05a75d5b69d5a0a64aab6c37c411264a6d05a285d143e8a08c506628285c186e16f704fb87bbc13de0c0904c985e4c3f9e634d29a685ae43efa2e7ca536dfeb410025c6d0f7b837bc121a664cae36d91b4122a0d17049b85fdc9a99646d84008243416c2096105309693419021f29047382b5caa997fad840082174bb5a1f290454832a411ce0ad70f7b82fdc3eee090d21d6995342d721f18a1d6c592ceb9a1e4aaed6c200410ba45ad068a82c54121a3856a2d6c2994ad5a0dd70517820bc11ee09e7048698394c89a084f0f1793ab62e060d45204655ab618020a65062e8324c121a60e53226882543efa6f2d0b5487aa41bee17770b07832341a8a1ead0b4c8b4841b761fbb065187e6c12b60bc30bd382e9caf6a09d2b796c300417e20a65359682904151216e73c9685a5ad65b0a653696828dc17de1e4f0b0f83234ba5b0d4525865b4b618020a652c968590413ae08b73c96c351448f9592d8449837144c4e1f9d0bce99f945fc226b9065987dcce7f20b0b065c8e9b4a45a7a2d8532930343e9e0a4f0f22891f2a45b0c01053283174192a0a9506d785dbc191a09a53ae2590b6981a0b6105a75e0b610020df127e685c043e021fd104db831dc12ee0a4537e6c5bf44c694fcd84499673410a61e5705ff829cc148a26550b8d8226c19361f730b7982fcc15161eeb06458bd92eb9b1f730b7982a2c15361eeb1a89567361be241cd0f0485e5c2eae0a7318225073610027c4d2566822043e5208e7056b87bdc17ee170f26068de5c16ed4acd840082174e99a0d15058a82f7c3c6a0a7305228ca52e99b085d04499dd3415060983042b82edc111e171f0faf85bfc165e0a45260682b3c2d724a50bba6ca44c61720d7706cf85f7c3eae1f8f328a9cd36981a0bcea9a6d30342c9d634da6069b5d2869b0b613ea6d303415cd5d4d85b09b536981a1ed6a6a6c2d84ea9b4c0d04a75553617ee654da60682dda8a9b085705db8223c2e3e1f5f38a6d3034159d514da60682d3ac29b0801065b8783c2cbe3f0305758258414c22148b326c258414c20c812d26c5dcc15e61f730b7982bac3d161e9b1a895f1362cbe1e0f0bdf859fc16fe39c51f8159136ce1a5f8ca226c2d6c1ab63cf8ac26c200410ba0b150b2f8b0c2a09b0b27142258136141a090d39cc90c12bf1b0801104a891543de209f13946859c415160c810fb982b0415d61e3506e685e72871b0c5d05b1825a478120b12a6c6c2174103a0b550bce82bac3dd61f730b79831ac12d6263106c685ef47a0d7e8d84b2835942eca08e51798893241536099b0fb982fcc16160d8b3946c7bc4de1a09f0b146c2d041901428d8f92942341616170b0f8587dcc19e616f30bb5878ac3dd64c790572522361b8a40f8b846c7c944991508d85c2879c43de1408d8f5699ed454227e0cb786c20041be22bcd1aa683422ce1b0b0b0f8587dcc2de60a8b141d52c363d5a67b4b986c7d2418c9530d85068b572c61b3889045682bcc499216f304b287a2c5475550d864697792ca1b2f7d126e514363d5a5f74bc86c378c9b89590d9f0883172d21b0c01062e826641b3217e905f4882c2fc1b740d37ba578363e26171305be881c2ec1b080106f88340416020de105f085f8410221e09048b85e5c2c021e01040499034981b0c8d3c6c5d0363d1a5aa927825903615ce45f50f9696036901a400cb406c2d0c8f61480d85b6826541b6a201306d55003644262f311fde82bf413fa0deb05f587dcc19e608450585822ac15d629550f9587bc42f3a4df50f1a8373419a94df5844987e742f3a176d11d0517d6112e7f75059687ab4152e0845131d983d42e2e2213227a82c349f623e652ac88fef43dce0deb05f587fac4a061f730679827cc3f3a179d058582f2c19d60dcb060e8cd443de144f5840e82d542f3a2381047a523d616860d910f4696ac2c1eb085d105c8f372feeb1f7d2fbac3234cf696f759e7c95dd42c464d74abbac300440423409112485c8c3d4e73b50fcd85e9c6ad20d69195482502baeb0b6104e75b5d616c2164ea6bac300418ba0c93393a93ed43f361ec711248269c174e0c5b04ad82aec128e1e270fdd83664673a16bd046187da42cc61e330fe0820841599727586008324c57920d430b89889243d8e09c706e387e6c18b6165b06dd89b24108e16870433826642f4209a1065a8274c3d660c0ca7dac7a9cb76a57b58b3187c4acf6b6b1526da51ed618021ec11ad256ed618ba0dbb0b138bb22e76b0c5d1a90878f4174e097d04ad87eec1331) (ReplayFast.packedGroup 6 0x6d632eb1ce8ec3d9d6d638532835143efa1fff353187eccff1217a70433882d43f36165b06dd8296c1b8e3cf904cc9a4344b3a3b31053782bbc3f0a488d0f975a98e3f0a5462a531c299419260b6321c682c4c2d320be304428a90298c70d991ce682662a8c71fff34be968f4197e0dbf0f568a8448a2a3cf934028825419261fff295e8989c1ada179d1b689068c2e1a093f33f28bf844d720b330fb982c2c13e23a6d049887cc415de3d5504098b9243c6a171304e987a54134e16631ced82b32834742bd1ff88b572bd472ab12b1198a8c95465aa32e5185d7c3dbe5a22ad51c320c19fe5a22a551c2d14163e0a9f3fe158a8e1bee0c8f05c79ff0ab94754a30f7b87c3c131e5ec2aa51c299418ba0c93262c9788cda465a23061e85e8c3f4608d3066982d5c3cee17ff05b985c0c1a8a0b130f538369c3f36165b0bcd820ec2db63cf93e91c32345ab95d238f468b172da470a65062e8324c107a0d8305c182b4c2da60c570bdb87bfc16e617030b9183234e3515e23bb119688c747616cebb11ce8ec1b9d562386878247c3f7e1e7f2f615688eff860b450b0b828dc3dee0df706f782fbc123e171f262c8367c8846170324115108e14ca0b7338118351490473a3b0f275c08efcfa0c1f0fc2968f494397fc3860083174bd861f290b5487aa413ee17f7068782c3c111e7e7d0507958f414ca1f7d1d1d9bd0c2eee1f8f06a285a6416e60dbb0fdd87e6c12b617a705d39070cf47a160ea0e1c324c3d5a3820af61d6b0c2f5a0d970b5b8783c2cbe095f1581957b2b5875b4305cb87adc121e1e1f0f2f8357c10fe54c2ae61c29942efe0b730b81974b2a9870a650fbe9bd0c2efe0b731d1d9f9f4818570c38f4587bac3d36203aa061c7cfc199e0c8d27a15bd0e148a6042a7a1c29943f0a5a3d302187afcba5a177eada1c200410ba4143048a83454162a0d17049b87bbc16be2c310f1a822ac2d561f7304f982a6c11162f31122a8323479a25de4a0a1c3004c3061641056b830dc176e1f853d215990e15e62201151d5e90ed2fa5a3d0f9b822dc14ca1f7d3021835dc16e60a651d1d8275c1a8a7583331e87dcc2e6e0b0b0455969343de27f8304f85810e14e63775185c5fe0e10020a65055a8a44c61720d7706a287cc419020a710b3885c842fae08b70f1a8204c3d5a1e950b898976c7ed1758386f582a6c61722f3106bb99134116e0a6505b989a24f259618386f88224cfffa17450fa282314198a0a170b7b827bc1a3e0c0904c985e4ca90608e526069320a85071ef1045082c2c3ee61ff2a641c593c3efa3902aa41d120c108a534ca241d1c0c2fde0a652b818593c3d1a1f7d0afe8e40c133e16b9055c82dccc93a1fceab81c7df4ec06740ca381c2ad4ea066e0329a68fef413fa1f7d06f58edf43ee6171905e58246c73517503840082654771a0aeb0f7587dcc2de617730f8582aac3de209f10f1a822c455296e03a606857f42c9d7603853282854780217a7043387e6c2cb60dbb052d8371c79f27b9904cc8aec41b32690d12ce87f3c2d5e096f065c82b9414561e2b0fb985bcc2ee61f0b1d365fff614ca70fd0fd9837943fca0a150b0a82dcc78023fa50bd38219c14ce1f9b0b2d82d6c1b760a5b06e3878ec3f0a6efd042b87d7c2dfe61fd0b1f9e0b42bfa64fd0567587f63d1a2c5d1e7c8995c159d6efd9bba9b3f495fa08e705fb87fdc3d1a2c5d1e7c915f295fb3fbd185c85f7c3eae173f05e7973f63d1a6ca8b67eddd3411ce0bf7227e85e3ac9fb7b991d5a513f63efa15fd05bb8f3e4576241ccb87ede5f43efa4f7d047382fdc2f1e15fd32a653df6f6fa08570faf85bfc2bfa714cbdbed0df4148a300d0bef87d5ce81a774d0b9f50df6d00a37751fde8c2e42fbe1f5739a6555f63d1a5aa93dcc515f67bce0b76bcbec584cca7a497cb4bede6f4dcf9497dae5e969f417ee1f5f042f9f9f6f37a1f85373ecbe6474b209f11d3087e741162084d1693569f63efa4a7cb53ec7a4441114a7da606991f4d8fa585d056785ae4b73a0b2eb63ec7e148b7a174f06078e8eac8fb5abd2c3e9fef48b79587d842e8224c15061e832c2e858fc11ca2e4cbfdec21742eca08451d3082ddc169e291304ca82db4771a1e35057585bac3f7a1f73067982b7418d61e6b069e82cf45472773d0626516f64efa79bd858587c2c3ee616f3054d87bac5e622554a0dec37c41616170b0fb9833cc15160c6b0f3583424171a36baad5ec7f7c117e174f060798392a57b1f9d104a8989a857b17c72226886b2b97b0c0105f88299414820c110508858443c2208e7042b85a0417021f0904448325ca27a170306a287e14ae79773d85aa88752ae7b0a6517cc8e964771a5d3d0f8b8279c3d1a488504e8827942fca6244ae9ecee343f3a1f1706b687a3453b5653d860087e34d47a0a4104738215cfc7a513d8b7398394191a4fc0bf1ec29942e060d452b1e891f48c79563d8bb29a012cc7b1e8d1a93518f62d2e7a3d8fc299132b47b7e8d32265a8f618020c5d362e82254192a0a950b4a82fdc3ebe0d8104ee910f42e06783ca21ed60f4f07b3a3b06a7560f614ca0d1906a29ab74145e1f853dee500f6192609d30f7695a92dfbb1ea706d39df763f36165b0bd382c9cf6897bdd86499a014c89a7a1d052f87a343d5a2d21220a82a8c128666dd0fcd832ec1b761ea70f8985c4c16c616b3040987da413a6176f06e285a6481f20daf0b1c98b1494f166dd86498351c2f4e20e904e95ab7610b22b752d268a44c3f0a68050400837c41126755d052f87ab44c4e1f9d0bce99f946e120ced135c8bc6c5fc20d090fb9832cc11660c8d0b458262c161644150679827cc74da1ef10fe18342c19960d4b04b8836bc17320b21041c5d57610020df1042e93634ce1a3e39199c82bac2dd61eeb0fb9833cc2de60a8b0f55831ac175608b506c6988741b2a1e350fde886541a7a0bb5068887d041a120c7105785b176c13a1f85342e823943efa5c152606961764d2e0aceb42ec8254b33a4b9d2dce945343efa4c0d056799134f45a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc53230556d2e3c1e165f0b3f8ac0c119d534b97989c30ac697080136a582172fa9708ab1c348e982da970d15058a878d2ea97664b0bd687a5c1b2e0cb70b5b8247c2cfe1f2d20a598534b445414b8506824343c1a0c3f2725d7794e81a564b843094c2acc97790b0506822b418020bf10532831741926090d0f069162c14da166d04b682e5c3d6e0d53051f8a76c99c6658b06678351479f265b317b08366499164ab30f8985c4c3d8e09c704de82df43f360c5b04938229c13760847065187d8c3f863531140e8246413420bf4b2c5c2d84c151458b85f88299418ba0c933385834641a8a65b3304582b143d8a1617051b82d4c3fde7ab526718f3e45ec20d99264587c4c956609bd0f6387e6c114e09790fb15322e3d4e09a706d387e6c18b6165b0f6382aec164e708b99ce968541545608bab328ca7410c23ce1235987e6c2cb617a7282659c2e9f82530b04309cc2c16c24b0b84eb97792e6170b610f2754c2ec1521e4f364950c2e1aae16770b4f825fc121a1e0d069f9d034baea6c92bc85c217411267bf3046e833743d460da306298795c1aae0c770b3b85a7c12fe1f2d2305db02c139e5d7504228c55c5f3208e50b5c8ee34115e5b9d069f5b02e1002700b04b0829841902740d0bb9834fc3ee6166b15f55c02ee81a0d3f15f58b09c2cd61e6b0bb287dcc19e61773054585c2c7b317bf38400837c414ca08ad2f39923cccbe617010f8087f44136e55f306a291dcaabe77a550f6b597ceb1e649f306b382edcd3e75cf33e59527ce10020df13d798340416020be10408858242f2e16010f0082b9c16c2580cbd79df3ccb5e7085d044985d742ca6171f056782d84f2f97cf3ad11973cedaea72b304008258414c20b6105bb8253c190158f3853283514dae548f384008300417e2084106f082a2416ce08e7050b8345c10ae5a7320c951dce10020df136b985f443fa208310504820dc136e7db33a0682cdadae7080124b98359c15ae0c37049b82edce5665a1d3e59525ced4e608612d11985ce1be21609060b9d832bce7080104cb82adc121e1e1f0f2f821fcb9465a73b95996872d4e70801042e91ecca0e6175d0fae85e5c2e3e5aa304b0829841902740d0bb9858fc3ee60b6d04ca836ac69d15073a0398305c98194073afd982d1498195fb384009cacc981a1ef706f796874b94547b38400837c43fa208310504820dc136e7db320d982cdafb670b6d04ca8e65c149a2f311cd0859aacb670dbb0bdd87eec3f36165b04ad87b1c164e0ba7171d506ce161a62e306cc82c34c5c6329d37ee92acc5ec146b38bdd8369c5ec20d992559d783418b972b385798844ccc8562b38f5785decac917cb385569238ab9670a650fff831e43f721eceaa59c7ffc1b32099934868967415de1f852446829baa1670c0106dd8341c6dda0d9904cc87cd42e6a17c7041085e844c217b338649834d41a0e17070f8394cce3f36165b04ad85e9c164e0ba716f6534ced1ca0d07058385c1c3e0e08870fcd8316c2cb6095b05ad85f6c3d7609fb055385e9c17b60abb0f7d8201c164e0ba7043d8328c5ec20d990fb48324c906609d30b5982ecc5f1217130589826b413f20df90b428eea42ee1483385f882994192609530b128798cfab21f1304d6836b414261f05044296f644cba1e14b5e9caac497a746133f495cf4e108a4792a9e9c5c34127d63d3853287ffc2d1e0b730fc75b74e14ca1fff063c823faaba70a650fff831e42bfd79d3863a87cd2b3a70c5d04018240c3c7971d38686824faa3a70a650fff91e4c2d460d570b3b8363c2d3e09df04bf82bfc13fe1f7d2e6982ffc16e67cd305569334c53cd7cd38f869584ab9a716ad1f628995299a70a0d0f0682434a70164d3860094e4ce1a63e7120f289a04fbc970d3862e85e6c10b61f9b062d8336c1bb60d070f2387f6c168e51e30fb082b84baa61e3d04b1821541a260d350b16894a2baa70bf10f6a85f8c1a6a0d1304a6824b43c5a082905b85a54e14ca0bb91f3897a4aa2a77de51f3882b842f360a5b0fcd8596c19b60cbb04bd859ec13a2207515c45a94e2d9a508d058587c2c3ee616f3054587bac98a56c53b5f296a4a98a70df11f3882b843ec2179b042d87e6c18b60cdb0fed87cec13a21f710f489e3943e920a29068487fb419da0b9ca3c9c20d4155a4814adc9c20d4155a651532c98e8eaa7271ec70be387e6c16b60d5b1f388fcb29b2738d1162e5d64e1b227ce2aac9c2834c151659385069904a8b2761930646982a2b3270ca515ed5a64e14ca1e450b898c3b43e2561938f069064e155a6182bf49c2634ebc55e939f3282f441ba20c0105f882a443d223b8104a056a4e141a3f2d257287e6cb7c952938b018348c3c4609230bfe8e432d92760a90b6795992e927083b051d878ec3f36165b05ad8249c1b8e2f8cb849c5e9c10ce1f9b0b2d8249c1b8e590d14d653c4e3f8617513e0487a4413a1471386f885c6c19361f7305f985dcc15160c8b0f78821c4dfca0d08b689c37c41b8a73f90598833241a114513baf287f0c2ea23e6504e8940243d226508b089c7dcc2de60aeb0f4587a6c78254e138532831e4a82556138532831e4ebc54613964087b1c1b8e17c70fcd8596c16b60cdb051d8356c7ce27d22b609c2e74179a0aed1eab5504eefc60a64b209c7834c151441386f88224c2fe217310fb6827c4173a1f0b068e832cc2de61e2b05e282b92efc76de306f287f94142a16151e008fe9410ce0a670b2d82d6c14b61e3b1f389748adbc72f7d2b718d372ebc751e52bf25578e1be60bf3040d8f9f2f3c7173112af5678e2e621f6d04f88a1ec149951e39d508cfc48dca0dc7175683742ddc70a65043c835146a4d56e38532831e45efa3e70bd71c341c6cd23570b571c7e6c2cb61ec705938d7c2c5c70dbb3bee85eeaf9c70b43056c88d5457a94ce38bcd8b87c3f3609c304938328af1c71fc30b9c8d964194548e3853287ffcbd4615ff0b2b821dc151e168f0f8f8227c19be0adf063f829fc3efe08ff262c877fc86c61fb92eb150d8e3ffe) (ReplayFast.packedGroup 6 0x16f333da87a6c3d5a2f3138618587ae7f776fb0b81964344d1209cf05738253c2c9e0acf0b738233c16ee1ec706e385f1c3f36165b05ad8336c14760d5b298697b2cb49a60eabb7dc37c414ca0893213d939ec1a8a667b06b382b5c186e09370b5b82edc3e6e5fbb048687834186a0a0d304585cdc3d5a62e337ee822dc1b325ecb06d485dcc11e60af30f7987e143ee60cf30b79827cc16160bcb06b587a2c3d360dcb05358363492f60c1d050e8794c1a120825059885bc42ef21e71053c525ee179a17cd0471879c411e20b13053c8218c19f14e7b8467971ec141a742ab33dde9ec1bc24c0cbd3dd3034142e0d1706cb996ec121a0a0d3215509ee1aae1677330e571eee376547b06f08359cfa99547bafdd8593c159e16e704eb82ddcbd960c8d2d2682d3ce92677eabfddc7a6ca6955fbbbbdd8285c186e4c0cbbddd96ec981a0ad705db87cdcbd961773057996934191a1f730b7985cdcddc60aeb0f4587a6c937608b6b2ddc239c10ae5ecb2d2683234c85549bb9798880eae3770d17049b9d532c3770a65355d8785c1a2e163706f78797c2dbe1edf04a7821e4c09a5a22b55dc2994d97617d105b3820dc156e7cbb853b9a2ec3dad6cbb8532922ec2d460d570b3b912ee2d3e097f04e79a2ee10f24c0ca45dc2994de76733b05a28285c3c3e6ceb0b275bcee14ca0de106b38305c132e095705738351410f2604d30b95ccee17e20a6506498aac4887617ad0536859b412da0b970f5b8243c10fe0d7f0f9f8333c2e060d453e59904ee141a090d051f9338c53b675ab1e7c834bc5ec20d992c35830043d8e09c70fcd8316c3d0e08472a1d8250412a217a105fa550ee2caa16910b3a510ee18020bf105328324c193a5b5b056285b143d8a1617051b87bdc123e171f0f4f832243ea60c1f0f279f2cc2e060d45050682434cf6a1fef0f569ead499c675ab26158587c105e3cf90fc28bd841b321eaf3f46823a41b520cb92146835bc3fd2259d04a087b1c138e0dc519d6835042d221f9b062d8336c124e08470b6387b4419460aa3044e85e443dea1f8306ac95d6c2ee61ef30fb9827cc10160b0b05e5828ac1b9634990b8855d6e10020c813f35859c485055b5bbe5982834121a1e0d2b3254d6e14ca085d044983464c2b60b5d0bae8294c2f2e09b705db85c7c10fe0cff063c96bcc16c2479ab0adc37c4a4b6090905a28205c3fae0c370f778787c193e0a9f36ba8299418f2479b2da15496e88b60997055b8243c3cbe097f05b09bdac191a5f6b3e595116e10026b9b044085d9c11ce08d7056b87bdc3c1e1e8f04c78303c16c20a65063c9a8f48f376193050682434d9256b9ba07590e6c182e08370b4f93d2a87375feb15588323416c2080106f89e66c3e021fd112cb5e66ea3360de1068b8355cc1ca4fc0a8cdc217480367c9b046e8795c14ca429b0b5c82ae4115e166f2dce87df4ebca5f151f3293c4c3dca4512a14dc7df45bcd7c9b8400837c417e20a6506499f2cc16021e09044b9c8741b0a0c150f7282f943c8a09450bf39606c156a263b3a8e983d4e1260a972f0d8a6b4ebca5de504938349c3e4e1f9b062d82d6c2e760c7b0f33835ec13b6790d27898274c3f322089353e91ed419a21e892a2c89192bc370c9305fe8280cb21a391f0f638271c1b8e1f9b062d8596c19b60cbb04bd8259c1476167b16ae93c4cf21a1f9904e991ed41a863b48ac0dc5c5ccfe21ee7287c85ae44f120de6a00dc5a8c12ae7cb2aff5c5f441ace167727a55dfaeca1a0bfd2c868b87c3d8e23c52e915afae18ba0c930fc69e3ac2d4617a30fd18234c19a6095705ab829dc3cee098f054f87b7c3cfe0cff0f9690bacb5d60a0d04869574c167e56eb05b08373aadd70a650b8183514d2b20b12ad75dcaccbd956aeb8fcd8596c2f36083b0b6d9f48a85d70a653a758373cd9d7087930269f2cae9d76f6b287583234c1527cb2bc75c7df49ed558eb850682434c82548eb8f0682d84a61550eb84868b44ac1d75d2305a7503ae3c1a0a0d2fb5c2434cb156f6b8f068984a9ed70a65063c99daaaed717852e2059dae17e20a6506499d52c165a5aab0bd6829b42cda096d04cb82e5c156e1eb704878787c3cbe087f04bf999ac1a8a0ccf2f39945aec1ca616b8506905ae3c1a658abf35c200418020d55046a82fd4d9c20c80b335c3274bce60a0d0f0682434cb160a3f14ed8333c99c60d2f1e7c9c4ac175a45ab3ad58bd841b32706b2c35da434d7560cb90fd75c1ae18021ec704e387e6c18b60a070f438211cf55616750b4882b4412820bd505fa5aeaed21a259d0fd787e1411de0dc50f9289324bd965c15371c5d6ae18ba0dbb357185eea8b570c5d172291aac15b616db04ed8316c2cb60b5b055d85eec3e4e0d9926318e7844e920aa2a355ce97c18017aaba02483002b55753cb0506824343c1a430b3a55962ac1bc20d67060b9392c2e2d74ab8be882d9c106e5de526069592ab1570bf105328324c193a1635305494c2cacca0d4505a282b142d8a1ec50b0b828dc3dee0def048f85c7c3fde7ab52671820bc79f24c2b0f57832e43f0a2f991d2c8dc34d856712b05d685b34f455712b8ba387d1c118e0cc70fcd8316c2cb6095b0f6382aec164e1fbb38455e8ae88264a2b10ce82a2a94570df11ecc834243e160aa53e15c5bcc3c565c40b615c86742ee54c2b8ba89e38ae8571e4f0b7392c2ac8575615244287c5af0573ce1381587e6c197262b2b815c317479c21f9b0bbd959243d5e47cb0bdd8596c164e25f13b5451f2e5ec20d9912ce87e141b8a708d06b754f2ecb960b45060b820dc3dee0def048f85c7c2d3e41cab2e5dbb2c2fa20d67056b830dc126e16b705db859dc839772b33f65df2ccbd975a1d04005bb2ead960d9706ab923caad97085d26069cb2cb9960b5d04db93d2c159d72cb8400837c412021e090f2b927cab9975b4b2c65858dc3dde16df04a79f52c16c2634aac65c20041be240cb0b8087f4418ee55f2a065d7d2cee9669f2afa5c7a3c16ee4f4b85b09f2caee97085d044987a8c1b46))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fff0f2085aa43d5209a90673837dc191e168f05c7826041bba160f0fc798f4c2eee0d4537ab518de946e75e2bd1bc3464bfad5a37869496934bd954a37a9238b202e46f090d3e1b8ee847db230b8be1bc7a2c2de617eb185c530de5efa7493126e550dedbc62c4d164087b1c2f8e1f9b05ad8336c1ab64d92b01bd7c9c3dfd4037af9387d5affaf5f270bff57f5e156a4dd70fd9829ccadae080106f887ffcd3ae60e50fe8820c43c6e0ab706db87edc12ee7db335cd5375e121a79d72f6b9975eadae69d730725e75e3ffe71d70fdb5a75e3ffe4ad7052b5c75eadae5ed72f9392b5c12ee60e4af6bc3114edae46d730725db5e16c23044ab6bc7d9c19ae60e4a36bc20041be21fd105b09bf3295af5f270bab5cb5e2c260c8d306b9735c3ece6a96ae6bdaa5c18020c5d0f9485aa43d520cd704fb85fdc111e0d8f0b4c834a4de2d60d78649836ec2f7653330fdd5bd5e2d9a5a972dab8283aaeaf08ad0b968283cb52e160eadabc34a4115a49970581826b4b72e16990bbb82114131a59570b5c82ae411ee0af73ac990392b2af7b9704308e2242ee608f3057987bcce5661f73067985bcc13e60a2b0b3582bac3f161e8b0f4d829ac5e6225b13bcb8203ceb2608f72a2b87a9c7d9a4856aa2bc37c43e2608631b5d83424a082576aa42bc369c174e165b04ad85b6c164e1f0705e89e74c15457797855a82b5455e240153d995ee5e74b251d2adcbc324c1b760bbb0bdd87eec3f360c5b0b2d8256c2f4e0ca7059382e9c3e263ae90fb1830cc131a0aa2a4cbddc5c2eee17030b4c836ec2f761f9b0b2d85e9c164e41cb334bc2834121a7b45040756a5e952e6a97869497c9a952f0c01062e87ca42d521ea90fb38335c13ee17f704478363c1a524897058185c0cee2e1776a44bc2994812e0c790b4c9bc5a812f0dbb309387eeabe2f0d45378bc5ddc9e2f08353b8bc2ab416c2516b3e5951c5e3ffe5f27052b87edc151e0cdf056f82ab4aa2d43178532836e49a2d5d178532826e4d2194d1799d882662ea2f50a7062e5545e14ca5ee728f382834a22e5cb3068c82ee4c3cd51178fff9b05c8c2e6f670f679879cebce59d315088f9c4eecd4617862e87ffc121a1e0d049f9962c3d9e5aa928539299c54223cf8b60bc29943ffe0d85060a87b9417ca0d450f22825143d9e0aef15a28bcc4a3a60ab90b5c829bc3e5e47e730729bdaccb1547e78fff9d79cb3a677671f3885e6c3f361ea73269836fcfdce093f0ba89a94aebcf1ec706e385f1c3f36165b05ad8336c14760d5b34a95479e106a7cb2b0f3c7ffce28e1f2ebf73c3644a2a55ee784309759ca9ce0a65062e87ffc16c25ecb0f6782bccb49a0d450b79824fcff760dbf0b8696aa4d2b250a711505539e14ca0c5d0fff8283416c21ecf06a28243494ce093f06018340cb5521e3cb7b3c7c0c6c62376cbbb3c299495ca7b67060a9b14af6cf2a113d7194c345b1a33ccb9b3c7ffc197e08ad36b39f59efe4e5d6785b0972cadacf0a650fff9e59c1b0a0d45263387b3af2cf1fff3a339b19c3d9e1f7d3f339a99ac2cf0cb10fc2827c2fccf088d285990af43f36179b041d8b574f0b216db12439a51ad4cf41cb2533c7ffc141a090d049f90af4d2b2785934a35b19e108a4c6785b09129ae8cf08610fbe8317419261fff325387b3c106a7cb3050682434127e17611e7c90af4d2b2179b042d8296c4ac217130f8987e6c18b6165b04318336c1b761ffb04dd85fec120e08470b53828ec10ce0cb10fc28f9945d42699304f89229c1616170b0fb9833cc151617cb295382be41b52169905be82464142617511b5f54a9e1be20a65064982714178a1e150684826ccfbf2730cb253c2114894f083528759bdacab26697ca453c31741afa1fd4a853c300c1a061e3ca053c22345ab97f27adc9972cabe4f0c0105328317416e674c7048a82254192a0a95048b82c5c3c6e0d3705fb827bc17de095f06af87d7c11be09df06ef836043f0209dd0fee9571c18f20c8d37135849e3f36095b0bd382e9c83856e2785329b71c1a9e170306a282994df8e7b333e5982ab410c25ecb0bb982bcce5665a4d0fb985bcc10be179f057587a2c3d362f31101d87e74882a0d6d05e1900f49d4a0b2939525bf1e165a67c7256395f1ebd964142b3e3c5dcc15e672b30fb985bcc10be0aeb0f4587a6c3d5a2f31101d8297adb8f083527a55371e2ee6611305795571e14ca0a0d041a87834121a179f063c82ab4cb16566506a7821842e067ac73da28299ce54a0b5b0f1d8f992f58f0a6530b282ca4f9494ac78f709a3949a660d070b8387e6c2cb6083b1f328ec02e98f0c5d06499651c1b060b83056985b4c3f2e0c5706db85edc15fe5b47058185c0c2d9e4f4b050687834121a0aad32c556d1edba61723049387c9c3f360b5b0bcd820ec13b67d2304308f3e47ce216cf3e5982ab4b1d55947841a9291ad28f0d99255982662e28f16b939e95451e2e6216f0b0a3c20042c4208f104e6832042e820a4cbb23c20041b3a3fb10638837242de20a2131465291ed7d60aad32235491e3d8e0dc70be387e6c2cb60b5b066d828ec1ab67d22b223d4d6cc376086115588299418ba0c932dc385e8c3f4608d3066982d5c3cee0dcf06a29f5643d4e6aeb06d356e1ec70e17d105b3820dc156e6d4cb1c3c2fc414ca0c9325439cfec2f5a0a6d0b36825b4132e0b970f5b8243c3c3e1e5f043f825fc3e7e0ccf0b818351482765ecb0579832342de65cc30f4d94d2c3d7d4a8785f88299419260b45056285b143d8a0c170b0b828dc3dee0def048f85c7c2d3e0c1f0f2785c0c1a8a4ffb0506824343c1a0c35125699ed43fde1ead3d5a87e14bd96096105309d6ac9856161f041785dcc11e60af30f798bd841b321eaf3c1587dcc19e616f304f9823a41b520cb90f638202c16960bcb051582dac15d61e0b0665835ac3d161e9b06e5829ac3f362f3106c68249c15460ca30fc18330cd00e0bcd05ce9b04c7db63d56b403c37c475b60c1d050e87f641a1221f10f9289dfc1ab14ffbaf6582bcc191a) (ReplayFast.packedGroup 6 0x8993d5597fbc1b220c690b348b80413a20dd51d608e5fc3dea1f430f3a57fbe3ffe1f2f0bcc832e414de17513efc824e2f7df169929f782a2c97df1f7339f7c2c2cc2cd53ef86f882fc418ba1fff1ecc82c2c2e161f730679831ac1bd60b8b0f35896c4f5de1e3d337787cbc19720a6f0ba882744122209913cf189d62cddf0d910ba188892f5df0801042e831743ffe0bbd05be85fa410320add0589829bc15de0b9504319678c189a347b20de82a74190208710fc8921c2c1df0a1d1356503be3ffe5b4f049f57dbe8ede0df70bfb82c3c111e536f363751dbea96e5f27267b9f3dce16e6faf29b7c2c34badd636fa85b9983c179d7d6f8fb39a75abadf4c6f2737952dcc06e69d72f93933dcd79e17df287b82f3cdf5e0a65055a979bc18f266f6af37c299418f270cea737c300414ca0c5d0b5487aa43ece17f704478323c3f1e6c6f378b821e42e06448f0b4c5b1beb69e080ea637c2994102a686f0fb385fdc111e5f170fc75a1bea96e603734eb97c9c99ee6bcf0bef93ebcdf5f5b4f0b9f53ebe156a69af220782f3acf5f0a650fff946bc19061797042b82edc111e171f0faf821fc3efe7af70b1f9d83c14ca0acf063c95bdcc2d647f6b4d7c20d4f1ee0b6122c9546be10020a650fff9e2bc141a6caf0580837841ace1f67060b8245c132e1f97052b943dc15ce0c79247b87834b69e658ab657d1f3c3ffe17f706f785d7c8a5e0cdebc57c200414ca085d0fff9ecbc122a0b15068b824dc2fee0def0f2f85d7c19be540f347b9d4baf65f15fd3a07829943ffe0de106b387d9c182e091704cb87e5cfaee0a56ba97c2994b85e15fd1ff0514be14ca090d05cf831e4d45d492f85f785e7c161a6a2eb097c31743ffe0a3d0b518255c131e1edf067f857fcffae47cf3a07568be106a5bceb517c2004e85e0881047382b5c121e50cebe17c57f416ed5c2f8fbe857f4c69e434eba17c200410ba4b4f048a82c541a2e09370f2f9ff3c10c2540f337b98db2ff9f66f72be79103c129e658b3c7b55f3e3c1a1f7d36c751f3e2c6a08fd365c56f3e3c1a6b4eb5e7d7c9c1aed4bcf8fbe97a3ae79f0a650fff877fcb99e1ecf06a29cb3c106a5acf2d549d45c3f0a59cebce7c7834c81d59cf8fff9e16494b25d1706cc82664862e0a6f12ce87cbc15de54b3065c837143e4a7acf926497b2ab59f1fff049f82434c4ed72cf8506820d43ffe7cb32d1b94f4ab99f1fff3c679333ef46e53d32a67c2d84ded660a921b15e33e1b5a57372a8b5a33e18ba0a3d3feb5c33e91d678f6a867d2d3c3e520bf704c782dd4191a48f73c6c82ddc16c2658f048694c2ab69f090d307b5ad3efaca530aa5a7c2914e8b276652f6558d3e2c6a604ca1a7c300418ba798f20a787ca42d521ea9066b837dc2fee0b0f30a79bc5c161a448f0f4c5853ec1ee080ea0a7c300418ba6c4f048a82254192a1e3705fb82fbc12be0d5f3927983dc2f3d724f85869713c166a0d072c4785c1ab89f76652be35b13e18020bf128278304414220a890b449b43c3d1a56153d948e372a09f5f8f0be882b5c126e740eafc7db63c106e1ef706f79bc3c156a5b8f33078793ab71f0d192af19f59462ae16b9055c820bc3d5e1fc327145b63eaa1a0ab73107857f4199d658f85b097a8a8b1f60f7059b5e63e10020b0106f08359c3ece0c17048b8265c811e5e8f853287a34986e0de50ff2828542c2a3c011fd28219c14ce165b05ad8296c3c762c5cbe47c7ffc2fa20837055b836dc3f6e0a7722075123e1b76266931715623e3f36165b0bd382c9c7802608f85869ed12811f080106809cc3abe1f650f2b875bc3e3dee0def0b8f9c83aae1f16ad298782004b09a51e7068085e5ce61f60f70b8b54c3e102e16f70f778347c80ee17eeb687c239c1a2e0857290787c5aca1f490f060b87bdc1bde171f3a075243e14ca1fff2b07837841ace09970fcb8295c12ae760f843c9103aac1f1ee13e595983ec41e1ef706f785c7c2d3e740f3e7b5c83e3fde520f8b56983dac41f4c0d04878797c10fe097f385b9d03e106a67f6aa07c21845861640fa6e39fb2a881f0a652abe9d0341bca1fe5050a8585478023fa504338299c2cb60b5b052d878ecb9f967f7bb329fb2a8fef54b73d7b858fc14ca085d05ae952dc195a4ef70567821e414ca557d3a06837943fca0a150b0a8f0047f4a0867053397a8c2cb60b5b04308296c3c765d22a77bc299418f278f6ab7bc2a34cdef4e132949950daf5ef0d290b5682994c5ee0c7904869e3dac5ef0a65345d82b3af9ef5f2706cf573debe4e0976b67bc7ffc9ced4cf7af9382f7ae9ef1fff0f9482a3cbe4e178ebc7bc20d416c25a22b47bc31e497a548f7a31b8e344ac2550f7b45d82992c1ef0df1053287ffc106a5d7706f0858243c120d670fb38305c122e09970fcb8295c3cae09573d1b9f5ded1760ae6aebbd05dcaaee15fd24bb915daaaef09f706c795b5a8aef1fff04ff87edc3e3e65d6a4bbd32dce96e5f2704cf9e8da82ef1fff203b999dcd4ee4e7784fb87c7cbe4e099eb33bc30043ffe0c41201b8595ad4ef6277066b8343c1b1e58b6b13bc7ffcd8ee0adf2f9385f7ad8ef1fff223b827fc3f6e0c7f3b9b511deffae5f27301b942dc179e0d770bbf8367c98194077853287ffcd76e17d105b38335c106e1e37055b836dcf9761fb6b5dbd8edc13ee0d0f06c79c8dac76f1fff26db827fc3e3e0c7f391b536debd6e79b7061b827bc163e76b6bcdbd06dca36e72370b3b82bfcb96d51b78b5b87efce56d41b784af8277ce46d5eb7850b8365c1aae7236bb5bc2994b96e72b7391b82d143c3e0a9f345d8593ae56f0a650bd68247c3cfe68bb0467572de14ca16a3225d532debe4e0b7eba5bd7c9c17fd54b7af9385bfac96f098d2dc9821848c6d58b7869497cdad16f0b0f053f9c2debe4e177ea85bc2994be4e087905e75fcde8e2e7366af9bc2ab4121a08353b9bd68dcf9655737bfc485e9c10ce0a670fcd8596c16b60cdb052d878ec814d433785069e362fa6f0aad0486968dcc3054d3786008299418ba)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x440f05677430610ba089347c0829cdfa821ea304298795c18ee169306c9834a4148aca41132a85c6c3e36089b064d87dcc19e616f305f985dcc151608eb058d85dac3dd60c8b2f65b4104e9b25625238987834173a3ff5068e7f5061be208937f2087eb410da1e9706cb832dc2d6e0d0f048f87efc3cfeea410532a3e0414e6f2410694b2904173a0c3f057587dcc2ee67ecb2f65828343c1a60a9063c9103c119dfe418694829943ffe8f817920a910554820de106b387d9c182e09970fcb8295c12aeca410b8b831e4881e15fd05737a907e4826bd2d520d2d3d1f01ca41c7c0829ccb69df241862e87ffc122a163d048b878dc17ee09ef04af87d7c11be0adf04ef8377c1a520a65063ca3e0414e60cad2da7924bb48831fff0be882d9c19ae08370f1b82adc1b6e1fb7053b943dc3daeb0418afea3e03a0838f8105398bd93c08317ad04cb82adc121e1e1f0f2f821fc12fe0d2947c085ab4969d8f818fff834a4d9ee66773a7b9f5bcd16e1fff31bfb5a041a32a98104ff857fc3f6e08770b478227c19be0adf063f87dfc11fe0cbf0effba605b3020dad3f9b9fe242f4e08670fcd8596c1a0e0a5b06e39674c3ffe3e7119e685a348d6a093eecc0c7ffc155a4ccef4c0c22e4df3da981b467a460419ae17f704478363c9e2d9181b59f973dc996e6bcf3a5b9f3dc99ee54b72f9385f7c14ca0c79325b9f4dc155a69aeeb40c7ffd8d02988135e7821db8d030c010532831743ffe637f0b5487aa419ae0df70bfb8343c111e0c8f0b478363c171e1f8f050798f4c2eee1703043c83514e5ae16992bab836b41b7617bb0fcd8596c2f4e0b27334b9823cfd965a4d04076620617e20a65064987ffcc6fe6b3f2dbf827fc2bfe1fb7044f8337c15be0c7f0fbf832fc3bfe1ecf06a2972cceefe0aad37bf9fcdc3d5a0dbf750082394e79e5acf396785d8419c23cf934ac96aa4e1b2179b042d8296c3cb675170fcd8316c2cb6095b066d824ec19760dbb04bd87fec3ef60907042385a9c1476167b057d8f9954c02810106c8827442ea20b510fcc87a243c4a3eb5046c85b64169a2e010fa18a3b4162581018fff85e643e5e5fef065c829bcfbf2175106f48a3642fd2173904b18288c4d7da60185b19298c99fe1e79185a8226418d25feef500ec80412ca0d650bb29eb3cfd19b201b9e796b3ce59e08610bb08f3e4156a69592d549c3642f36085b052d8796cea2e1f9b062d8596c12b60cdb0efd87fec2bf609070423828ec15f63e650fc282005200216f3057987c2c79f9900186f882fc43ffe1e8b0425878ac3ed61eeb0f4d9f7fc3e5e0d9104e885e442ea20b51053787a2413120d090552983bafbff0a65042e8317419261fff31bf82164fefe0b0b0fb9831ac1bd64c7906c682b942e4a1e15267f859e485fe0aef17a4878f4127a0963056e82c4c3eaa08e305f189e047c8142ff86f88224c194a08a53260533fe17e20a65064982d8c2c4a0a2505898274c3d1216b3245387acc16a2080cbfbfc27c4da261ef0b7bfdfe24e59e70d8bbbfc7b841b5a7f370fd982ab4e79d5b7faf939a33cf9ee50b70bef9cd32c6ff1f8d04568300414ca0c5d0fff994fc3f6608730639829cc12ca0d650bb28239419ca66773a7b9f5bcd9ee5bbf0b5487aa419ae16d706fb85fdc1a1e0b0f04478323c2d1e0d8f05c787e3c49922f31054d85a6c3ee60cf30585859ac15d61f8b15589bc5c8f7e0d450b8185a641b7617bb0fcd8596c2f4e0b27334b51efe4c764cbf269b56efe3ffe6b3f29df952dc3efd53bfbc5f966fcd19e5cf72f93932dcd79e74b7267b85f7cc6de630d1d2c566fe3ffe09ff0aff87edc10ee089f066f82b7c18fe0a7f0eff9cacc5e6279bd3f9b82a6c2d361f730679859ac15d61f8b3f6587ffc135a0dbf265fdfa34ec8e169d30a39451cb0e178bf8fff9bcfc13fe15ff0fdb821dc113e0cdf056f829fce67d6f3fb46797c9ce16e6bcf3a5b933dcf9ee17df2e9f5acfe3ffe6037047f5ccfe3ffe5d3f063f89324bd963a58ae9fd7c9c996e263b285b90cdc179d653f8fff958fc168a0a17061b827dc13de1e1f058f87c7c153e763f0532831e4dc05763f86949b3daac7f0df1044987ffcabbe17ad0fd6821b43d2e0d97065b85adc3c1e0d0f048f8597c12be17bf0fdf831fc2cfe1e7f2fef9ff7c14ca0c7926ef92f3c187d7fdf8694932dabfbf08610694932dc173a0aeb0fb985dcc97be5b4b068c97c3a97bf0a0d0532831e4bbbe0d190f7098132bbbf08cf2d179377e121a39c504ce5577e3f0a0d29040087ffc89be17010f8085f4416ce0cd7041b878dc156e09b706db87edc14ee5cf7366f8283495be5b4f059b52b7e14ca0ab5216f9d83c3dad42df8532831e4cdee416ab66fd163c2bfa0a650f6b821e4f91d44df85328217411261fff30979257c11ba0cdd0fc98795c1aae167706c785a7c13be097f057f8597412ba09ff3a5b899542e361f730bb99557c591a0c7931079f594139d555f85069657c139e388916465657e14ca08793c6c5257e10021fff352f822042ece08e7056b87bdc121e170f0f8782a3ce9ee0a65063c9433ad4bf1fff33d7999dcfade5f6f043b85a3c113e0cdf056f829fc3efe08ff0eff9017c141a72b32f6587ffc40b271d33e595017e81de0ab53eb393e7adf3f0b6139e953e7e106a0a65062e8324c3ffe0c9d3ce79533c3d9e0d452d549a564e1b275173fc49673ce6ce08611e7c85d84f9662f991b8685e6c10b60a5b0fcd8316c2cb60cdb06dd825ec3ff60a070f4385d1c114e1f7b0413828ec2cf60bad1f3285b34983e5c1f22099b47c11326f1f0b6e837542fc63ac105898308c10461f9904e9830cc3cc61633135a99962de3f0c5d04498324c3ffe1e3d1700826f43e5e0b1315a28371410260de339fc82bbcb32609d2b68fc31743ffe1699370f878f4cdde1f2f25f7837c41516178b054d8f6641a121f0b28209f0aadc3f1fff0bf48206414de0aef0f929cfbc3ee60a8b0635837ac7b3225b10b8588684f5dd5c1f8f329d07cf7dd4c1fa5f785dcae83f) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x94eef60c7ffd25820b45040b8285c3fae0c3704fb8787c1a3e0b1f0f8f8327c153e0835456083464daea0d293e59b2904cb258ac185328593d6583087979209303325831fff7e60827fc18fe1f7f7f207f30610ba8f817920b8105a1820b5d064185e5c10ae09b705db8223c2e3e0cff3d7bba9042c7e0a657920834a48fee0a0d0f069962c18f2) (ReplayFast.packedGroup 1 0x47c085ab43ffee9c10f948239c15ae1ef7048787c3c151e098f47c09f0bd65820a64f4e0c29943ffef2416f608345c126e17f706f78797c2ebe0cdf0f6fac104d176))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 12 ||| neg 26 ||| neg 32 ||| neg 36 ||| neg 48 ||| neg 52 ||| neg 72 ||| pos 76 ||| neg 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 12 ||| neg 26 ||| neg 32 ||| neg 36 ||| neg 48 ||| neg 52 ||| neg 72 ||| pos 76 ||| neg 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 12 ||| neg 26 ||| neg 32 ||| neg 36 ||| neg 48 ||| neg 52 ||| neg 72 ||| pos 76 ||| neg 103)) (b8 : f 8 = false) (b12 : f 12 = true) (b26 : f 26 = true) (b32 : f 32 = true) (b36 : f 36 = true) (b48 : f 48 = true) (b52 : f 52 = true) (b72 : f 72 = true) (b76 : f 76 = false) (b103 : f 103 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 25, 53, 65, 73, 97, 105, 145, 152, 207] := by
    by_contra hno
    have : (pos 8 ||| neg 12 ||| neg 26 ||| neg 32 ||| neg 36 ||| neg 48 ||| neg 52 ||| neg 72 ||| pos 76 ||| neg 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 25 ||| 2 ^ 53 ||| 2 ^ 65 ||| 2 ^ 73 ||| 2 ^ 97 ||| 2 ^ 105 ||| 2 ^ 145 ||| 2 ^ 152 ||| 2 ^ 207).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h53 : (2 ^ 53 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h73 : (2 ^ 73 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h105 : (2 ^ 105 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h25, h53, h65, h73, h97, h105, h145, h152, h207]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 53/2=26 by decide, show 53%2=1 by decide] at ek; simp [b26] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 105/2=52 by decide, show 105%2=1 by decide] at ek; simp [b52] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek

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
theorem Packed32Bank.L0Proof : Packed32Bank.R2.H1 := by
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
  have b26 : CertH5.Sinz.extAssign p w 26 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (26 : Nat) = CertH5.slot 25 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b52 : CertH5.Sinz.extAssign p w 52 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (52 : Nat) = CertH5.slot 51 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (51, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 51 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed32Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b12 b26 b32 b36 b48 b52 b72 b76 b103


namespace Packed32Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x19b069b414da026c1c6d0636c08d830da086d00360fd683eb703d60dd682eb407583b5a0dad816b066b40ffa09ac01ade1eac1bfd075681ab02ff4355b0556015680ff43bf8395a0cadc1bf8095a18ad0456005687cb60f2c072d0d9682cb00cb7c3a581a5a052d0c960496804b61e2c0e2d0316868b028b4045b870b030b4085a082c002d0fe6c1f980f9a1bcd05e601e6f0ee606e6817343398139a01cd87b303b340d9a1acc0acd0166e1ccc0ccd0266863302334019b0fa607a681d343698169bf01a602fe867f43a981a9a09fd815306534129a01fc1efd00a6e0e4c064d077e869302934049b0e2606268113410980dfbc00983f1a078d0dc60d7e82e36038c1d8d06c6816306634131b806307a3415fa0e8c068d0d46c1518051a02fd0e460646f812306234111a008c1f0d0786c0e18361a0b0d01860e868343702860c868243402183c1a0e0d818306834141a020c1c0de0c0c040d0406800307fd41feb03fa0dfa82fd407e83beb837d017d433ea09f401f50f7ac1de80dea1af5057a0e7efe02f41cf5067a813d063d411eb007a0fba83dd40ee836ea0b75c06e83aea0d7502ba0cba825d601741e75073a819d069d7829d033f404ea1c740c75023ac30e810ea00750fda07da81ed70dda027e82ed431f8076a08fd876d036d40b6a19b409b5f00da0f5a83ad40d68356a0ab580ad072d4196a04b418b5045ae00b41f35079a81cd06cd4166b019a0e9a834d40a68326bc1268026a1e35071a031a868d60a3402350e1a830d010d4106b800d07f541faa07d41bd505eac07a83baa0dd502ea0ceafc13a801fa01d50fbe0f6a83b5606d41ad5056a80b50735419ab81350635411aa00d41f5507aac0ea836aa0b5501aa0eaaf06aa02aa8655412a802aa1e5583950195434aa0a54025507bee1c54077d062a81150215400ab0fca07ca81e54372836fbe0b9403950eca836501654332b04ca00ca87a541d280d2a1a95c1528052a1c95064a024a86256089400950f8a83c501c5786c502df4162a0314037d0e8ac1a283afa0d7d028a0c8ae091401150f0a815f065f41c2b030a04be868541428042bfc3828182a0415040a000a87f960fe407e50df282f900f943bcb83790179433ca09e401e500bec3dc81dca06e50d720572f01720e728339409c831ca08e5803907d941eca07641b6505b2e03641d6506b28159065943cfb04b200b2879941cc80ccbe1a640a65013287190319408cb0432073e801943f481f4a07a5c37480cfa0ba501d20ed2869f60da405a5053e826900697809f071f418fa047c06a50552c0548394a0ca502520c52822970c3e005287c941e480e4a1b2582c900c943a4a0d240525f864902494024a1e240e250312c144810fa02250e1206128109704120012801f43f881f8a07c586f102f14078a1fbc0dc5e05c419c504e2807107b141d8b0d62056280b143988198a04c5c31881f7a07bd0dde0462803160bbc1f4501de81d106d17c1688068a1dbd0ea206a2815161944094500a28791039140c8b869102914048a1c440dbd0622c0888108a1f8507c203c2f0dc205c280e143b081b0a0585866102614030a1e840e85c0d08350a0a8501420e4283216048418850442802107c17f0782038286c140b78337a0b0580c1074141a0a050419050482e01041e050702818106814137b05020102870140378180bc0808100a00050ffc07fc81fe61bf81ebd05fc80fe03af40d7b877e037e4357a0abc05f90cfcc057813f201f90f7c077cf81be06be415f202f81cf9067cc09f031f208f9007c0fbc83de703bc0dbc872f4197816f204bd862f00de4117a1d780d79e00bc1f3d0cbc825e005e43cf3073c033c869e414f01e7a0279c38f00e7a1b3d059e019e874f60d3c0c79023c814f061e7e087800790fdc83ee01ee4377305dc0c9e824f402783c7a0e3dc0c78347a03b9051e011e876e60db805b90cdc826e006e787ae03ae40d721ab80ab9015cc197009721c3d0c5c045c830f7021e005c87ce41e700e721b3982ce00ce43a720d38083df029c0c9c824e402703c720e39818e068e4147202381c39061ce04380839001c87f6000f41fb303ec0dec82f6407b03bb3c1bb00bb21fdd0cec07ee8276601d81ed9076c81b606b67056c016c8736419b009b218d9835601f740ab219580959ff0dee00ac879641cb017ba065980f7077741bba05dc19dd04eee01dc1c59062c81160216400b30f6e0fcc83e640f301dbbc37300dba1add056e016e873760cdc04dd06cc81660666413338066063743d3208dc0e99034cc3530153202990e4c006ef8326012643132089800990f8cc1e300e321b19058c0fae80c670e8c07ae834640a30323209198046078641c3206181a19e0a1802190e0c830601d740833040c000c87fa41fd00fd21be9c17d007d21de906f402f4867a61b5c09e900f487ba03ba7e06e81ae9057480ba073a419d302740c74823a401d03ed20f69c0ed036d20b5d01ae0eae82da603681d6906b48357015a7865a025a402d2055c1e690734c0cd034d20a690cae0134871a706340234861a410d000d21fa98257005741f521e5c07a9f0dd405d480ea43b501b5205a9866a03974135201a81ea90754e06a81aa905548197069740553052e0e54832a409503153c115001521f290794039486ca60b2803290e94834a014a70c940494804a43c501c520629868a028a404521c28025dfc185008521c5d0414001483f261bc80bc901e48772037240b938672027243d920ec806c90d64c159039920cc9062e0264f0c6404648032408b83e920f498217001743f3a0f9c074903cee1b9c034905ce8752035240a930ca404a48052407383c93e1d9c0e490324869203674149301240e2481674089010920049c33383f120f8903c40dc482676019c1e9d05c483a700e278762036240d3a0588198904c4c03103d120e890344054480a270e44064481224353831120889802207c241e1207081b09f82c200c243a120d0805090c84c121002121e090704054e818270d04014e82824041038120c0981020202400121ff00ff1e1c9c07f10df882fc00fc43be306f802f8867c413e003e21ef1c1de00de21af105780178873c60c9c0cf10278863c023c7c01e03ee20f710db805b880dc6049c1d7106b88627015c4113b865c025c402e21e70009d0738c0ce03e3a1a71078e0538f01380e38831c408e030e2071d821c001c43f620fb007b1c376017621b1d058e018e80ec61db00db102d8866c026c7f806c07ac41d6206b01ab10558c056039620cb102580c5887477068e028e8647401603e620f3181cc06cc4166203301d31e0d3005310c98804c078c41c6303180d18828c4046038620c31c0860106200310fe8048e83f4607d01bd105e880f407747c1ba00ba219d104e800e887b460ed006d1008e878706b4405a387340334409a218d008d10068c1c383ea20f5103a80da8f05a8030e80d443438143a1d51835400874383a0c1c041d040ee055001510f288007039440ca30ff60d288294404a038a3f062802288214400a01fda1f9183e401fb40f221b900b9101c8e1d900d910df682fb00fb43bdb02c80cc88264403203d23c1d201bda06910d4802f682a4602901c9106488124062441123802407c441e2207101b110588c06203a220d1102880c88f8244004443c220e1006110d08c142004221c11060802088204700080ff0867b41fc013da07e186f802f8407c21de00de1e05e019e104f0807807b841dc303700d70807b43dd81ddb82b800b840dda1ce00ce10270c31c011c200e10fb00d76fe0f600aed017681d806d8416c30e760676813b406c03ac20d61c0ac032c2096100b00f308398606601a610530863b00987823b0718418c2046008610030c3f401f4207a10dd005d0803b701d00ed0836840b40334209a1806807a841d4206a01aa1f0550015087284194009421f6d83db06284114200a01f210790e07201b21059080c8074841a4302900c908248402400edbc3c401c4206210d100510808861c200c2102108208000843f8383f001f0407821dc00dc10db6c0b80338209c100e00f60fc1d800d821ac105600160873060cc004c10c608230003043e8383d001d0436820b4003410ea0c1a800a82194104a000a0f0f2005b6839040c8006da1a4182900090438820c4004410420e00401f8107c081e006e04170301c00eb6876041ad81b03e0580198104c0806007a041d0302b6034086a0432d815020281c3900190204810c40044080206096c1f01078081c006c0782c000c043a020d0005010c80c120002021e0107000300e1a000a010100805b070043cdb073606008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1de49ae4c7a2c3c5525c98fff878dc13061f7698e4c2064183234709f64c20ec2d4d2ec9840782e4c111d26c98fb08750275931e8b0fa54ab26393a15c89964c2cac155634489e64c20042cc215610b40493263aca16c30a5285f6261931d650bc982994170a17150592825e27693095d0e4e8b92266930ad30e5385a9c49421ddb041d87d9c3dce08d30a6987a4c60412e498aae8ae4412b9264985ae8234c789214d29924c8e84174522498f4682e8a78930be31624c764c397934498b2c820e248931d490a584e1262d260a0a9424c319c2cce1ddb041d82b9c29ce206093c4c56ec3f761ddb0f1d87d9c2bce256096c4c2d743f6a17b50aaa8c7c2531317a318c4c2e8c29863cc09f44c53c415a60aed0b76852b275130a3b0e734aa2611e21cd304928549455212c898409823ca691309250ef2492263d1614aa9c44c23c439a615c50ee2877927e1315a90bee4bc263d1a25f09b84c72743c1127098f0e823ca7613158b04654ac263aba1cd306218290c3be92d09948482d726a131cd30b39829cc29b129098fda85ed42aaa17d50e5e4b826128e0b470eed828ec15ce1ce71030488263d260a0a9e04c300415c208e10ea0490263cd61de49c04c2e8c2a1a35f106334802611e21cd3056482a742ee2093315f8cfd842e9533f18ebe872f247e308f11d788734a5be317db0ffd4d7c63bb615c692f8c2f542f6939f195088a7c640e20a5898f8c20d4397921f19c788599a7de31d250f394bbc610021d5d0e4a8313275e31ded05f68aa4265e31fb511888f3c63aaa1d409678c2a2c2e9534f18ed885a0249e316790eb24e3c610760afa9478c5e8c69820ba29078c31ec3e913f7185ae8a84414b2317119388200c176a0b7d0e5e4f5c63f822a7096b8c75943a521c910e684e5c618da16550fda4c5c618022a11052c8c9c4176a150d05108a9c63b421d409938c300416ba17d50fea8d1c6397a1e690ea04e1c639a61e0b0485824ca40e30c0105ae831a410d227b18e5e828643a812bb186008a84414b208190534875026b630c010b70853843a8129b18f368ce4263631d5d0e698737415ba09329b58c20043aba1fff0f8a822543b2e17970b5b826dc2a1e0c1f0aaf85d7c3ebe1cdf0b6f87b7c12522e511de88c8c42aba095d1718852d44a6308eb057582a2c17160acb0a658ad425c631d450ba28233c13061dde9518cb0c4180132318e4d8562c39d614b49618cae04134e1e3b0570823842c761d409018c576c3bb61d3a97e8c75c43ee20a450bd84ef4618021d650b3c852d411d61ceb057582a2c2b160b8b05658726c2996155d04ae8ad443a8a174504678777c39c21f610445875042bb61fdb0b1d8776c10761e3b063387b9c134e3e5095a8c23c43ee217710bc48b54615921e089aa8c23c439a61c9d0a4e8c5463c12081d04994f9462b1a27409728c734c3c16090b04998236c151608eb0a5a4f1462bb61fdb0b1d8776c10761e3b063387b9c134e274097c8c7c0c12061cbc93c8c269c39793b919000875025723149d17484ce462c762d010aed87f6c3bb6083b0fb387b9c40c131918eed856ea4323089d0f8e8ba4611e21cd30ff685fb455231e0904998572c3f160ada9648c5c44131134918eb282d7414f22a11052c82e8c3cd23a109788c734c168a2f610f298ac4610e633118e79824ca46230b5d0bda87ed4146a30609288c2a2c2c35391185ae853ec18ce17a305d18a84414b2097d1d08c200c39792a118eb2829e418b122118eed8319a78230c670b338776c10761ca705738539c5d4120118aed87f6c2c761ddb041d878ec3ece1ee704d38ba827bc308f10e69823ac39d60a8b0ac582b2c11b61c9b1e708557412ba3ae185f6877b465c31e09054e824ca79c308f10b14878a43c1124e18a4e824ca71c315ed0aae825d44582149a9fb0c2a2c11b52f6185a2822d412a63b6185758ad861716175a99b0c286c3d16149a9eb0c53ac5ac31e8b050d4d58610760bba92b0c2d7478c20ad294b0c776c15cd31618eaa87ed242c31d6504b2856741851366184ce830a24cc315e304794e98616ba14d3046982f8c5c413c618a698234c3d2615931c30c5ecc13c61cbc9830c55543979206185ae82b4c29a608d30af182f8c574327c10bd94ce866d420ad291d0c2d7429a608d305f1890824b431de50ed287822534309890ea082eec10761fda9750ce88415a536a186338599c3bb6083b05738539c794314d304698578c424124a185698729c2d4e1ddb041d8319c3ece1ee704d18534c11a615e3191048c8615a60c670b338776c10761ca705738539c704121218f4985eca7c4315930f014b8862b261cbc9b10c530c3979262184ac872e2744308d311108c88617e617b29110c2d7429a608d304f1890862ffa1cbc9c10c534c404230218ab985eca40430b5d0a698234c2cfa27c18b49872f277831fed0f044af062b760bbb0eed820ec18ce16a715a085e8a73831cd30b0d8236c125a3ec18f8e824ca5d8317151b60c7c942f6526c18f458286c2e992ac184ac8730c397922c18f45857aa79830a230e5e4b306151609ea9a60c2d7415a614c305618c60261831cbb0a68483063f6617b29fa0c5e8c42820ba29ba0c7e44131127418bd182e8c56830a2305ae82b4c397a08c30f1185eca4a831e23056185eca52831ea50e74878e242830b5d05698588c12461cbd046185eca54830a250f548536244831f110ea04f10616ba17a305d18730c708316230e5e4a10629e208bb05dd8534439a20a510a4882622770315b914404ae0616ba08830a81872f27b030b5d056985e8c17461cc30b618c606397a0c230bd94fa0629e21d65045d82eec3f0e16670a68873442f46149104ec82624105217149440c7a9439d208389040c200411e21fff054f8737c2cfe35009580c300416ba086906348e0025a031e3b04d34d4062d021e091c80c262c5203158b0f654c4063aca0ad3058587c2c2f6536018a788759415a608a50a5282f94131217b305288248c2d7138018e5e8a0063a8209a71000c78ec2c75) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fe7188085ecc3c461e9d05328282a652b0ad318808e262792b08db0e6d82b6c1516158b0fc585d2c13163f158ae58bc563ee223d90bb849c563ee214f90e4c4ac5656a2095c998ac794c12a63d158f0987d8c1265351586008729c134e1ddb0f1d85cec29f6163b0e688534418b23d71052c4c85662022740910ac2d7415a61e4304a18568a482b15451bc24e056100208f10eae85d146f0a0ab50b5a873f42f2a1e5313c287d6c2da21f8b0e6587dc24bcb08010478875943aba1fff0b8087c042bc21de105f085f843fc21e170f4b82e5c3aae08d7056b8275c2a0215f11da2859e42f9a2e6504ae8226c39360a8b0ac585a6c39d60b5b174285f74156a1cfd0ba28794a5ccb0b1d15d24d99618021ce113644e9962bb61fdb0b1d8776c10761e3b063387b9c134e3d809432c53ec15f61ddb041d8729c15ce166718808f942574b1d5d0e6988494794a2e85055a85f742d361e9b04cd82a2c3d16158b044d87dac39b6155d0eea85fb449c13ca58eae8734c11d614eb0e7582bac15161e8b0ac582e2c2d3608db0af58726c2eb617dd0aae82e542fda1d75049985af439e60a529092c5df46c4a17451bc24d8963aba0b5d0e6982b4c156a1cd50b7e873f411fa0ad50ac685d143ca6155b054582aac1636169d0a7987bcc127208970a91879442a1a36990ae38771c397a1ddb0bed8319c2dce31010bd98230c3b4532c58ff685fb47e893cc584008757411361c9b05458562c19161ceb12c24fd1611e21cd305658236c65c13b45840082c042e021f010f2b8c914428a2e851b42876542d6931458f6a82ad2428b1cd30b4d8266c1516158b044d8736c508932458e69823ac39d60a8b0ac58236c393628458aae825742fda3ec09fc2c55744322095c9bc2cf3e439a527858400875742baa1cfd0b408f6163ca60c8b1ac2c2a2c2ab52585974285f74530b0ab50b5a857542f2a16809742c2e542d6936858eae85f743daa1d13055a823ac39d60a8b0ac58b8a4393617ed0aae4c216172a2af89042c7b543a260ab51db08794a4e0b0aa70b5385f6c10760a070efd8f4e25a0b0b5d0b7387b9c13ce17db041d828ec140e16a705fd8ab0439713a058ac5873aa540b08f10e6985a6c13360a8b0ac58226c3d961cdb1802c557412ba1fed0bf68cb826ff30b5d0474872f43fd21f9899fcc28ec160d23f9840085d2c11d6089b0bb8852d47692155d04ae8228456a21dd50b6587a2c3ed52af98e698542c2d6a3cf98475873ac15d60a8b0ac582e2c11b61c9b0bad8557412ba1e530bf68cc4256f33e990e5e4cde67ab20c0091bcc30043b8217c105e64d5e63c1208c904c44e5e617521c9894bcc757411b62e790e6d4f9e63d3a0a0a973cc2a2c2b16162b04cd8a9e667b217dc993cc282c130a1d189e3cc53c43aca0ad30b6185ecc3cca1715045285b6413121551055c49ee654b20c669ddcc2d7415ce1ee70eed820ec18ce16a71c2082e8a73733c1918804a6e611ca1ce504f28e1c47f5208db056d82a2c3f16174b0ae58bce2797315ed0aae8d2e611361c9b05458562c19160acb04658bce6100208f10fb885dc42c62093112ec48ce62cfa1cbc9e9cc30043aca0ad30f5082a8453321cb90f328b96412b12e398a5082a626c7315910b588d9a274731f21054c4a8e62b3a09231104488e62c4a0a310ef2855c439f209050f3c4a0e63e9630398f4585eaa40730a250bac4ff662f4a1de497ecc89642c5537d98614826224fb31d650b628a6c46b6133d985d485a6247b308010478878c4146225d98b4085ac43c1129d98edd85eec2fb60a3b050382fec4c4126d998ac85eca75b30a0714cc4ab663d421e02996cc20043aba1f29166cc20043aba17290f8c827da51b3152305468568a41b30a070bed85b9a5eb317b31bacc72f47d921ee69daccb26439e92b598a918a66266b30a3b042348d66151a16f49eacc7a84154208b89aacc2b0c44312559851d87b1a72b3161d0fa44a5662cca098898acc262442b315e70f1d87eea5cb316c30bd94d966120e088704bc8561254b31ddb06034c9663c122259854582b2a78b30ad30a698234c3bc621209c2cc7aa43e5d2859918c85aba60b31ea90497481663aba1cd304218290c12ea0a3e9dccc2b4c17e6080b0a5648e6639b638709eccc75942d8a0a5917508ea242df52999860082a843d4216b89f4cc776c394d2e9994b08c4026d330aa70b5385f6c10761dc70a63829d43c192c998bd18d266158e17db05334e2662f661e230ed14c26652c21f66904cc2a2c11b63870978cc548c44913719854585d2c2ee13b198ae485e94126533198f548573a46331ea90be74f46629e21d650ee485f242e2939198a78875943c9217490b8a4f86615a614d3046988e842bc60bf30b53888662f663c19841d87b9a58330b5d11748c7a43ece14e70e738776c10760a3b0e538599c2df60a5915088200c397a097d0ac685e8a4bd314f10ae6891243d9931e98a6988e843fc60be30e538776c3af614fb04748296245d30c0115b488e84394e1ddb0b9d853ec18ce0a591508876842b1a1f510f6c85e8a56d31f670e738776c147615db0e538b9a24ad30a8b05d54e5a615961e0894b4c53c415a61ced0b7687b325cd316fb1cf84d9a611e20acb0be58ab243c1132698ee1825f414b13c6985ae853ec3ece25a9052c8a84411a60a0315804fea61916098b05458562c14d61cdb16e44cea618321d930ec24f6a612fa08e896d4c7b0c3bb135a98fb4877624b531fa7063387d9c134614d305f18770a5d530c01055c8768429713aa98b15878ac65530a8b0f45826ac2f5634a98f3c82be249531de51c54c2a2c14d528a98b4082a2c191520a98f12877927e5309930bd94bca615ce1ee70eed820ec3ece16a7132448ca616ba14d304698818417c60ae70e5e8776c140614fb15084b8a63aba1feb0b4d821342fba1ed51ce0488a612460c23058c4b0a6149a15cc9a14c73a43d4a3fc89c14c2d742bb217d904be87da27f930a250f5487c644f93162b049582a2c2b1608db0f358b72670e2) (ReplayFast.packedGroup 6 0x17bb0eed828ec2ff60bfb15e1c55642fb133c3979c8c60a47870acb0f6582a2c2b16174b0ab5823ac131621c38fb8854c43c6231829b61c30043a82203104f04ab0e18621e089961c5944131122c384008223453092cc38eb285cec29761ddb051d82b9c108e358c9fa1c53242ee12f438adc876e4185d2743847882a641256152b0ac582e2c3cd614cb0ef282e243ee129438478876e415321e2b0495854ac3d16158b05c58546c3cd61c9b0a65877942ee22f390a9282b2412ba1e5d0446830726f070bc10aec49e0e18020b5d0ae38729c397a16950f4a856342c1925838600874ec675a258c98c1c20042d0215d5055a872d4111a0a549d41cd55418012a8385ae85e0c397a3e9905d34b20e29e21d65056987ffc6d7a0aaf0a52822942f66098916268232414a21c990ed48aff42baa24030558856c43b6215ef0edf885842cf61e7b04bd8776c2fb6083b05c38541c150e30c89a01c56c42d0124038bb885d2c29960a8b05c58312c3c960aeb0e508fd542f212bfd840085a0441020c8b051882a2c4bfb174b0fb84e7f62b1a1e510a918768c4f7216b8977ec757429d216e9057e857a42dfa09e90eb282b4c3ffe09291e6e857fc15ae1777054f859fc3bfe08bf0af7825bc10ca267d0e8585c2c3aa617b3057385b9c3bb617db0e9d8321c7a7a1784933ec759416ba31bd057385b9c3dce1ddb0bed820ec3a760b87061382e9c190e1d0704138f4f42e2a0b830ac285e1418fa087d04bc857e416a60b9316144c6f63ffe393d135e82abc6d7b2c4d1e9649af629e21d65056982c94114a14a504c485ecc14a209931a9e8776c3a763d3d0bc282a1c1076097b0b03830a4101616b89e9ec2004405a0c009a9ec241c110e22dc9c9ec300429e21d6505ae82b4c3ffe171505c385e1c3f0e1ddb0bed820ec13f60c0704438729c3ff60b3b0e5e829f43f7a32dd04ac87f642b82149105488278413121e3f0b5082324111a1785055a8264c11d62f950bd982a2c3f662e28996ec7944117122dd84bc8761279bb1d6505ae8d574579a335d0f81872f476ba3d5d043285cdc392e389c9daec74dc112e389c99aec5bdc17ae389c9eaec5a9c783234cc9aaec300429e21d6505ae82b4c3cc609630ab18758c397e17ff05f7875bc111608650ec28221c190e0a870eed85f6c10761d3b0b9d85fec170e0c270afd8581c2e2a369d04ac8cde4117209e10528877042f8209891c8c877326d3b14f10eb28229413120a51045c85ae439b20ad905518de32713b14f10eb282d7415a62bcd0ebc8d4b443da0be5110e8599410ca1e6504c485fbc39de176f057785ecc3e062c4d0af187874397a3d2d0e538e7b4145d221d8a788759416ba0ad305b7876bc10de0c6f0ad787c0c589a0c650532872f47a5a09890bd98729c185e15e30f0e8e7b62d861ddb0ef3823ca43db1d6505ae82b4c5ada0b6f0ed7831bc2b5e1f031626872f47a5a1ca7055387a9c185e1ddb0bed828ec170e0c87058385c5412f214a51f94876125adb0c010eb282d74699a1cbd053e821f43f7a1f030bbf82e7c157e17ef16268f4b4135e23ad0b8a82e1c2f0e1f870eed85f6c107636590ffd82cec2d421fd919d6c570413c123ad8600853c43aca0ad30bce8d804114a14a506038281c2c0e09890bd98776c2fb6083b0491874ec184e09270b938319c2a0e0a870ed1825e42b0a178d0b50831c43a3a09e10eb688de27a5b1db91696c7aa42d31352d8400830043aca0b5d057385b9c3dce1ddb0bed820ec3a760c870e8385a9c12f21cbd0f8182dbc2fde08650ac2880b6156216a10bb8827842e960b4114544af363aca088b040a8585462021ca30b5182dbc15ce16e704f38776c2fb60a3b050382fec2d7229990a5c875444b1a09589a66c53c43aca0ad30e5382a9c2d4e1ddb0bed820ec170e0a070efd85c546c020959045c852e414a2092304c4872942f65214d8600853c43aca15c10a488278413121ea10b328d8042e292c4d8b15854ac15160b8b064582b2c409b14cb178a4fe366f1a2f8d8aac82f626f1b14f10eb28234414a20989045285c543a7215d89ac6cc4042e29258d8600874ec2ff609e105e087f627d1b1ddb0b9d4ba363fb208d11346c7fec751b17db0f9d4aa362cea088d1042823c43aba1cd31f06858243be217d315868794c12a60afd0e7e8dcd415692b0d8aad82d6c2eb60a8b0ac582e2c16361c9b0575825747eaa169c9f06c23c439a6240d146a87db411da0c770b2e8f03611363cc51a06c2a2c2d35240d8478828244bc9280d8400823c43aba27750580830242a0215f112aa824a42ab61d5b0bad87d6c15161e8b05c587e2c3a9609ab043585eac3ad6152b05758732c586a1f710bb8872d43daa16fd0e7e85ec415321c990fb282de42e09277584788757439a630750fb6823b43c660c7704948f4d43cba1e5304a98226c29361c9b057e873f46e6a0a8b0f458562c396a09ab0bd5875ac12562c34983ac24a440eb08f10eae8734c546a08b70f78877c42ba617d31e9a8794c12a60afd0e7e8744c6e6a3f550e5a8c2d43ee2174b0fa58232c15161e8b0ac582c6c2a361c9b0b4e830743cb930b5986a853e43ad635c90e4c4dcd615d616eb05c587e2c29961d2b138a4f4d63ab6175b0fad87a2c17161f8b0eb582bac39961f71186a878c44f0a1cb4951acaf543eb61f8b0e658bf52586b0a55186a876a43932169904f4853947fab1e790e7c4bf56100208f10fb885b4465a92bd58eae8734c3ca60953057e873f43c2608e304998236c1516162b0ab5823ac39321cb50ed48295265ab155b0fad82a2c3f160c8b05658732c5e2928d584468e05261ab08010b60829527eab1f0d056a82ad26eab0a550e5a49d5610020ac10b6087264396a3d558e9587e2c2dd535558f50854624aab0801047887574160216010a80857c4125217450f29873f43a260b1317ca872d414aa156b0eb582a2c3d161d4b0fa588e525f2b08eb057582a2c17161d4b0a6588e562f6217709ecac794c12a61e131e4a8238c126529958eb282b4c15ce))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x305b8b1c877a240b7266b13cd87b5c11ee226a93cdc200411e21d5d0e698d46c190216d104e8857447e56155b0ead85d6c15161e8b05c585a6c11b609db0bd58286c2a560aeb0b4c82a6415c608cd0fa682ef43bda17dd049985bf415fa14fd0b7c82ad416ca1f9d04f94d46e100208f10eae8734c44d61f010af88fcac2ab61d5b05ad85d6c3eb60a8b0f458562c17161f8b04d5831ac3fd6169b046d8276c2f560a1b0f358726c2a560aeb0e6585a6415320ae31475877b4126624eb0b7e82bf413d214fd0f3c88bac3f3a0ab49175c27cc16ca16f904a6872d249d71d5d05d485f7251d71d5d0f2e8adac2fba0bbd05a683134105a177095b5c734c13d216e918b587bcc3e3a1de5177887de43e99316b8e69824cc3f4a20a89735c2a2c2ab63f2a9335ccb642a560b8b0bad8fcaa44d7206b10554f1ae11e20bed0ef68ea4c3c1231b10bd288fca40d7080104788757439a608950e4a85b7c7e56155b0ead82d6c2eb60a8b0f458562c17160acb046d8286c3cd6152b0b4c82b8c119a0b4d0bc487de43bda2f2a9255c72d4715714a10b404a2ae3c1209c90ef2482ae48963f2b85718254a5e571e091fec824ca4e571cd30b15854ac15160b8b046d85d6c12661e130f294e4ae2daa0ab49495c27243c11312b844887e443a813e2b8eca8e3825c57166f0ed2858e24c5709a904888c8aa54571e2305054c8ae2d321f591e15c92243c552c2b8add8884417761fbb041d878ec2d4e15e71ee54bf2e2bce28f09be5c776c15ce3e509de5c57b4111a155c99e5c5c543bb60b869ee5cae0451e12dcb9ab085a9a6b9715db0b1d8776c3c760c6704d38ae042f452ecb844885f6c17b61d409d65c75742c56152b054582e2c2d36175b1f4985f72719714e30ad48c32e12a63cb30b4c4fd2e2a4a093297a5cad2c1001374b8acd85a043f16178a95a5c5a64153209a90af485a025a971cfd0e5a4d52e10ca39fc92a5c7574113e1e9f1c44829ac3cd62e4b85458562c2d36092b05ad8c92e2fba2f8b054c4f12e11421dd49625c538c12a6244b8aad87d6c15161f8b064582b2c67e52f8b857e8794a6f171d5d10c582a2c2e96155b1f4985f741336159b0ac587e2c3d96178b179c4862e3aba0c8b056585a6c5e7217dd0e658fa4c3f161f5a9e45c2c6c2e360a8b0f4585d2c2d1616cb179c4822e45260b5c9f85cfd143cb92f0b8600853c411a214d10e4885a846fb1230b840085a0413520ac10a5785abc75a609ae9885c200411e21d5d0440832042da217f10ff88202412ee08f7049b858dc2dee1f710ba58732c4ce60a8b0fc5856a42d361f5b1e7185f7267e71ccb179c48fce39a608db04ed827cc126525f38a7885e7411ea1cf505a4854727de7158b04c54bbce174a09329b79c5f8c180926f38a91872e275e70a230ec98780a65e71d450ba2820ba79e708f1056485dc439961f8b0fad8254a61e724230a68483ce2a460ab89fb9c2a442de92f7385ae82b4c3cc61d6306024adce15a6179d0eb9854727ae717d90aac8d5ce3ca208d092b9c300416ba1e950aef882cc76b22e990e634d9ce10621f709339c532c1716152b0b4c4c9ce2ad21fd89139c5dc478e72cf104354b1ce16ba0ad30f118288c5eb128738bec8814c2f4520738b4d8f58c13352fb38ffd8af0a6f6739d30bd949ece18020b5d054a87a5410be1ec31ae94b6ce29e20ad3054885e342f460c6705338776c2fb615bb05638908c39da1eed057a48ace16c216809e59cad842a552cb384688d2ce12ce1e3b0e5d4e2ce161a0a2305d14c2ce3ca215589059c300416ba0a950f4a873d24e670c011b6185f043fea1cf49199c30742ab93d33946c855625a6714f10b44888ca4a671f3b0e684e4ce2f1a0a9104688568c2fb20b390aac4d8ce2d2239589319c5e3415220af49519c2a442fb132339b328e7c244670c010a788204414221e890eeb8a0ce2fb2310114b085fea7fa73d5304024bf4e15ce1ee70eed820ec29f61fdb18a948f4e2ab21fdb041d877ea6ba7178d05488ed6273a70a1d16444a74e29f61cfb0eed85f6c13f61ffb0aac8776275a71d5d0fb885d2c29961ccb054582e2c3f16169b057587d6c2fba0ab50e7e8794a6ea71ca704d38776c3c7614fb0b1d8c54a7aa717070f838776c2fb615db0e7d8c54e6cca0a5890a9c7b0c3b1a17a29729c757439a608430521875d254a708f10b8e8727455862fd09629c29b466913453847887dc42ee20c310a648782240a72df105334fe4e10023363117185dc24f27155d04ae8fe14658a0a8b11fc4f64e2aba3a9304ae4d64e2e96156b044d87dc414aa219384a6855727d271d5d0e698218c18c616529d49c2fb43bda3f449949c224c3a5922939789872f2792724931649c2ad44dc616b49249c23ac39d60a8b0ac582b2c39363d229789c729c2d4e1ddb041d8319c3dce31010ed14f44e3aca0907044385e143f0a1f4504bc4c44e100208f10eae85f742d361e9b04cd8566c15161e8b0ac587e2c2e96156b047587dac3d96178b0fb885dc45e723323044687c3461aa1cb5045085a043baa0c311cf1c26c43c1129e38eae8237c13be17dc9f71c75743f461cff0bee49b8e10021f710bb885b0445c708a10b404f38e12a60ae3151a4d38e111a336311618a38e11d61ceb057582a2c2b160b8b05658726c29963d2299b1c322c13163d6385458562c3d96332292b1c2d743b4615a318808320c6eb13e638eb282c54484615bb05dd8776c10760c670b538a18c2f1a1ec30a918768a50c70b5d0b1f8217c2a7e1cbd0ac68548c39861da295d1c2a443d861fd891d1c2a443d862e8c96d1c988c6b471d650e488224465461ddb0b9d8d28c29a2081518808db0c41b229989951c53c43aca15bb14ac8b48a69470c0105ae85cec18ce14d105d18768c6d861fbd0f50872f45a0a27049991c5d2c11363d23958a855725a470c010aed827ec180e1d4104ac8baa2424708f10edc89d0c52861e089311c548c3ca208d10b9d8776c784709fb060382564157124238a78875942a521d2904c44808e2b76) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29fa91c7c74d4431d3d8f8a85877943cd6158b049582d6c78ae169890c7c7594173e088b13038a3dc67ee348e9547c2004156a16b50a50821542d01348f968782a64738e308e9447c54c43ee1308f8400875741916169b0bee857a42dfa16810498821547a1f245b0fb84b43e10021d5d0fff858ac2a560a8b05c58322c1556169b05cd8316c3cb614cb17938c35c2fba17710fb887c34126216810af487484114215b1041c8524c10461efc99fbc20043aba175d0fca8cf642c56152b0e9582a2c17161f8b064585dac299616eb0e5a85ad43e1a177117938f12a69ef08010a5087c8468b528f78eb2875747fae0b0d0f86859e478a23ab70bae82af467b21fff0b15878ac2a560a8b0f4582e2c3c960aab062d852ac299617c30bb88b1dc3b5e0ba9143b4b1de10020c390b1c87c843b2128779ddc8548c3ca20ba306338599c3cce09670eed820ec14761e3b0add8301c167608470e5d8c89c484608d10f088853416b2162e9d5bc7574766e162b0f15854ac3a560a8b0f4582e2c3f160c8b0b4d875ac299616eb10e185f72766f1d5d0b4c82a6429d22a37064585e2c15161f8b0ba5855ac11d6159b0fb885f7461aa16fd0e5a4a8de100230370b4d82a2c2e9634378bb887dc43e420ac10b404c0de3aca36d70eae4ff5e49e234d71eeb82a2c191630d7054c853a453ad3dd78ba5855ac11d61f71186a85ad253af1d650eae8d45c1516169b1b6bc5f744ab609e90b74858bc2ede1daf0f618d52a69af3b5705458322c67b230d78a95874ac17161f8b0a6585bac59253b578eae858ac11d623578b4c82ef42d692d578eb28587c2cf224570b058222c173e0b450ef2879ac2b16092b05ad85a6410da3c578eae8952c3b7a0952922bc22343f5a1d451dcb8542c3bca254b0f358e8145d093b9785cf8981c722e091f1f4b8747c6b2f0a6d19d08cd2474c237cb0fb34865e7eaa17dc9f4bc75745f4e3517054585a6c712e17dd05ca85ad42dd61f8b0e958cf62712f0801116187b5415d616eb1ad382e2c3f1615e90a65874ac2d021f71056085a626a2f174b04758b24a722f08010af6876546ece2fa71c0b82a2c11d60c1b044d852d42cba09d50fe685a041662174c9c0bc75743dd6169b10f385f742d6a14eb0e7585bac3d16158b0fc5857ac39361d2b1f9385a6410ea09bd04ba4879e100222c30f6a853ac39d616eb1ad387a2c2b161f8b0af4857ac39361d2b0b408fc9c2d3214c1043a855d26ecf1d5d103382a2c19161feb0b4d8bbc454ce17dd1161853ac2dd61e8b0fc58286c3a56174d05a6853e42d312a678eae85ad429d616eb0f4587e2c14361d2b05a6876f42d312067847585ad27f4f15ed05a64be9e3aba0c8b0bc582a2c3f1608eb0acd8f69e628a2da7974285f726b4f0a991eaa82ad2734f37471c5d82e8c7b023ea7984c8f8625d4f2c2b1b53cc89c2e761cbb0eed878ec394e0ae704b38a3c2694f0c6704b38776c3c7615bb0e5d8cc9a7e4f15ed1ae34bc9e10021f710bb8824c469e12b2785d887c12664f0c011a93853c27a4f1db104d88a6ea6a4f24230e688534418a216511648875027c4f16490e584b89e15a61de30aa985ecc18461e029913c300429e2242316b88734429a2312b04c44a09e2bb61fdb0eed820ec18ce1ee7147849f1e54222abb052c4af1e394e1ddb11e3c319c438d3dc786008c72416b935c78b8685c742cb939c78545854c44bf931c78ba58901a438f0ba3135d85e8a5d8f0c0105ae8319c2cce1ddb041d8576c394e1d470fda85ed43caa09550e5e828d43a813f4785d1895042f45374798c382b4a4e8f29470bd18319c2cce3c110eed820ec5e260ae70a738d21a528f23210a6182b0c58e60ba29723c263c109e27c9196c4e91e3aba1cd30f188901c2e961f4b054587a2c11b617ab0b7c827e42cc61da90ae78e1c24f0f28390b7c4ee1e1516086a95c3c2d74174617a30bfe88ce25b0f0c0115088296414d208610ea04c61e394e16a70eed820ec18ce1f670f738aa1e174617a30a698234c2ae632209a43c2d7415a614d311838234a610f0b5d04a387d9c3f6a17b50a698234c2afa0c030e5e48c1e2fc61de315d04b41e2d2617b29a83c2d7415a609930ec98e182620f27d9147d8776c394e2e0910dd4981e3aca14c50bb78801c480e14cb05c5854ac5bf52407840087dc42ee21e311a014801e3aba0c8b0bc582a2c3f16162b0acd8cf642fba09e9054c4b7ee10020a990b4c87ba453f71da90b404c7ee115614ab054587a2c19160acb0fa58bc5255f70ba3175d85e8a45f70a8b05554f3ee2d4e35151a7dc20ec177624229c7dc26c42b9128fb8600853ec128e0c590fda85ed410c23cf09dbdc576c2c761ddb0f1d8269c72212d7b860085cec128e14d10fda85ed43aaa0ba10ea04b9ee70e23fa9046d82b6c15161f8b0ba58fc5278f71d650a62877bc3e0a23d90b7c4a1ee11e21d650a62877bc2ee20a310f5887822777738bb05d18f8643ece1ddb0e5382b9c4e8125bb8e538751c437529bb956185a02637709b10bb8486ee65e20c009f5dc22743a592ebb8b618730c58e526bb85618530c58e52abb860082d7414d2166913d84b2ee3bb615bb1211492ee39d20c389c5dc8c8450923c111789482ee16ba0ae70f738776c10760c670b538d8842f45233b8400823c43bc217e1046c494ee39a6166b0ead8896c3bc9213b9c1d85d3a7c771d5d046d8736c1516158b0b158266c56b60a990b4c8225c2dd23f089c1dc5a5c71122b5b0ac5879aa7fb715a90b4c4bf6e100208f10aad87d6c15161f8b064582b2c39961e090fb885dc453b70c311a784c76e3aba1cd30b15854ac15160b8b0b4d8236c2eb6093304a98794c2ec624db8e8985f7271b716990ad4820043aba1699054c826a42dd20ae91aad4ad6e1316092b04cd85a642b52255a9aadcdd2c2fb9255b8eae8bd2c2fb9295b8ebd85c1c2ed216049f2dc5f741266099b0ac58736a74b71d5d044d8b92c3935225b85798794a78b724a9046d4b16e69121e089a2dc5dc448b714cb05c582bac3969) (ReplayFast.packedGroup 6 0x1e090a88830c47e9e1f713cd0ceb242bd559a1b0d082002d34308010ea29ba84151661a18ba5827ac3ee25ea18460875d2dd4317cb055598d04c18208e504ae51a861002149b0e4d87a2c2b1615eb04658d37c3ae942a18400823c4fe42089b0a4d8726c15161e8b0ac582b2c2bd608cb0eba823042a221e090a64875c2fe4308f11c6f9f88492421ec90a64825742cba16e50af685dc42e9614cb054582e2c3c960aab0bb587fac2c361e5b057582e44109a14b51e7f8ca4c3ba949218478876443c12094b0f4585b2afc4308f10e78854443b223f4f16608792acc4308010600823c4147e1ef53c2082804168224f11dc78750418a2794105458322c3c960acb0be582aac1356176b2de0852bcbf826ac13be0873c43b215fc18e4d8562c119631febbe0dab042b1253c10b7f82d144c555bc18f6182a445b662cb30bd154f0618020c530ea2830c43ee21f4b0a6587a2c171617ab050d8596c15d646c10b9f87b8c9d82166f0a9192504174609a11a5353b0679fe16390f3c82d942df146c1842a852d4e8821dd4b560c23c43c12634104ae859742a1608e50b7285bfcc1820b911a29830e43e9614cb0f4582e2c2a360aeb154783072c1831d650b1c857242cde0ab10f58826c42a461eef04df82e8c172608650b0c8319c3bb63d12b1a0c23c4163a1ec904e4822742c7209bf0b37878d42a463808bca0c5d2c63fd594185ae82df411a949418a788759415a6152304a882e8c18ce0a670eed85f6c2b7615c705738ca8c17ce09890a8687b0c163a1d9d0b2e85ecc13da14a5133053106180e16b8ba20c2fb43a62165d0fe685d32f0831d650b3c82004771e49810b7f8542c168a52013bc08562c39365b80bbc0c200412561ceb054c9ee0629420ab4adc0c200412ba155d34c08528415321e2b0a95874ac3d160b8b0fc5875ac2eb616eb04a9910042d696981929882ad293030801324082b2c2d961ecb054587a2c2b16174b0ab5823ac1136171b04c585a043a8a1f710bb885ac43b6208a10b4e852d42cba4c8184a682952e9030ac3048e85bd2c90308012e8085a041916168b054587a2c2e9608eb048d8226c3ed65700b780c27ec3ff62f8cbb80c27ec5f6557018478875143ee2177105188782413620ac90eea85974296a094d060e5740610020c010f108750411221d4513ff85d2c29960a8b05c582aac15d60ab50a5085c841472166f0a918794417460c6704b38776c3c7615bb0e5d8908c11a152018b408322c1516156b04758226c2ab616b50aae8254c88031e4d052a5e00610020acb0f6582a2c2b16162b04758262c153238ab055a4dffe3a8a177093ffc23c43ee217710b58856c43b621e090f77826fc2c6232ff0b9f4c7fe3a8a1e310fb84fbfe10020b450b5a87b042d313aff8bed82b1c15e932ff8eb2829b459fd3cff8f52892ea59ff14c514274d3fe68fe3b7f107f82b2c6efe26be907fc89fc72fe08db1bbfc5e54151620669dbfc757411361c9b05458562c19161ceb12bfc8b0c5b4d397f8400889fc11b61cdb05458562c2c56156b04758262c40fe1680913fc23c439a6387118024d1fe13362a051c3fc562c4731287f84788eb8439a5207f8400823c43aba1cd30b5a82ad42baa14a1054c852642dca0bbd04ae855742fba099b15028562c14aa1cdb1d7049afe10021d5d056587b2c1516158b0b15823ac1316099b0b4085ad4156a15d50a508bd3a6e7f080112ef8eb3c6c7e353f1a1f82b2c527e1eca9a9fc200411b61cdb149fc2a2c2b1608eb04c58e4ac2d01363f97ef8d0fc11b61cdb05458562c11d6099b1c1f4d0fe70e2303f0aae4e0fe7fbe0c550b5a4c0fe70e2355104ae4ff7e432e1d5c97efc757415961ecb05458562c11d6099b0b5a8fd5418aa17dc92efc20043aba089b0e4d82a2c2b160c8b0b4d873ac2d6a0ab51faa85b5479bf17dd062a85a0269bf08c1126fc75143ee138df8400823c444be14c10460854446cbe15ed0ea287dc42e961f4b054587a2c159617ab0b2d878243dc61c9d04ae8739413f1365f84788597440b21c9d192c827aa44bf3f4f04f5857ac15161e8b0ea582b2c3bd61f4b1bcf8a94c2cb9379f847887fb43c121c9d04ae8ac242dca345296cfc2d14499e16b519978fd3a533f0801158f85bfc2a160b45124f85a042daa0ab51ad3823ac16420a8b0ef5857d2493f08f106458262c1516158b044d87b2c2aba095d0ff68dc22563f080104788314c72de281f0b408322c2d16098b054587a2c2b16174b04f58226c17d61ecb05ba87fb43c121c9d04ae8ac242dca3f42940fc20042daa2f6f16f78abbc159616cb054587a2c2e960beb0ea289bba5bdf080105ba8557413d615eb0b7282a2c3d161deb0fa589bbe2bea1d210bb84abbe11e21fed0f04872742b22095d04fa823942fd616b10ae482e2c18552f6f84788226c29360a8b0f4582b2c3bd615eb0afa82dd42b223bc09cb7c200411e2342f0b6a8a1bc11361c9b05458562c15961deb0465857d42b221d210f04876243ae1286f84788a6bc7b5e1e750424852d43c1208eb0e4e82a2c3bd609f49ed7c23c42cba35c70e4e892bc3c1129af840082b2c2d960a8b0f4585d2c11d60beb0a5a857d43cea1d210aae85b942ee124af8478821243f121d890aae823942dca232f0eca852d440b2332f9160853aa465f08010fb885d2c3e960a8b0f45826ac10d61deb0f2d85eac2cb615f50f8987b8c16421d210642879e42df1342f8400823c42d020c8b0b458262c15161e8b0ac585d2c11360b4b05f587b2c539e1c9d0b8e878243b122fd094e7c23c42cba095d1584821242dca3f430f044eb3e11e21cd30fb6823b42cb93ccf8f608562c39d616b49267c200429821cc10b4c8f5542d693f4f8bca8b94a5e9f17dd05de852624e9f08f10e6985824138a15c50ee282f14132e08b70e5b8303c3fde171f044f8527c3d3e099f0ef885f4c5aae16750ea28de3a589f17710fb8876c43c6216809427ce2ec6e8e0ba31f538a3c25f1f38a90b4d4de3e3f5a3d8f11c74ee3e2c762d0114134ce3e2bd2)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x158b0eb5873aca1114e498eae875143ee2174b0a6582a2c1716169b0a9582bac2d320a990b5a82ad4177a7f90b624c20043aca1d5d2cc482254292a0c1f04af8557c2ebe1f5f0b6f87b7c296a08eb0e7582bac1516158b05c582b2c11b61c9b0bad889fc70e2155d04ae8bc443f3e3de124a88777c2b1a0c5f0b2f859e4fde20845129856626c1120c8f04c78213c3a8a6189996c858ac1256152b05458562c17160acb046d8726c299638711e915aa263c9e150b05a28816c65b2162b0f15824ac3a560a8b0f458562c3f160acb046d875ac393616eb113f9422614aa16b4b044dbc243f46157f0e7f9dd42de131d650eae8734ca9a2086306318298c2cc61fd304198575c39ee159f0ebf82bfc11ba0add0f698774ceee21d4519b1859e4e2120bff2484dc3c485e17109bd78820043aca57f10b409ff44297e4a090a62877bc480e1da90f1887d2c60721ef8a504dd024127e178d3f7882efc98120a8b04759e8c2981349b104785d02611e268f10bca852fcc0120a8b05658586c3c12603130d8580262e9608eb044d85dc4296a095d0516986c2afe3080105009fac4bde20bbf0eb2859e487e268f11acb852fa87e308f1049f85e34771e7ef10a5f8d2e42aba095d1298947c415160acb149599f42a3e3174b1ac9907c67f2614b4bf78c29b4509d5ef18eb2853143bde15b10f748901c78e60884bd78c589483615af1844d8726c95e30a8b0ac582b2c11962f14a178c200412a63acb0aad85d6c15160b8b064582bac7dfe1680ac78c5a7412b968f19de58cd84a1c170f184008254c75960a990bad85284dee30b8b27b8c2bac156977718eb28542c11ca1ce50b7282ffc2cf20801047887594856241b12b3882804fd620bbf2738877bc298a35970a5f857b4a1c23c8b1a5c85974143656b1056487a2c3e961770a738c56c444e66eb0ab38c2004f8e246310f1885a041916098b05458562c2e961ecb143d5f1c6100208f10a7887594d3621681064585a2c13160a8b0f458562c2e960bab060d8226c3c361ecb0fb885dc4a1c21e090418852fc11926031056482be4177e165d142c829b466923a6104f689e2411ce242304c485f6c114a149110785a6c63c624630a4d8c2b2c2c3660310f04586c66b2e0bbea0d8c28c48c617eb1b298876c46e316eb18ad887c129d63165106145dac6107614e6ab58c7654169a0a1b0f45853ac293614b50b2e827542daa169ca158c24fc151a3b8f3f68900c4297e71313d9882efc65fe0a6d0ef78a13c8c620a31279882a2c2e9624071c808a1ea9e6308f10565821ac2c3658310f045ecc611e26531054585d2c2ad6091b044d87dc42ee20a550a5a828b42cba55318bc483072ca63080106458586c2d021db104ea82cb2e26308f1261882efcf4620a8b0565821ac2c3658310f04830c48c6327870fb85e8c62e96156b048d8226c3ee21771186a830c4296a0c1d051685972986332ff0ef7876a4748e0af912b48322ab063603105df8cbfc3bde1eb10f82580c613623ebaa018d5f44ffa308552fe8c24c43ee208cd3be8cb5843e9557d19ce399f4610020c01047887ffc19160acb05558316c2d022f390f1087d2c3a821e8b050d967443c1236390be192742b3a30bed0b1887d3293a308c938b0855bc15d209910f1c5fb4611d614eb057582a2c3d160b8b064582b2c10d617ab0a658f1ec100208f1179c85dc43ee214bf1427829b47a4e0bbeaa68c5634e12252913ba85e34629a62b8704695a34611ca1ce51c3889f2411b61cdb05458562c11d6099b38285dd463a8a6d50aba8c21542d69675186458262c1516158b044d92d4639b673518aae8a1fc12b96351846d8726cfaa3155d24a882572daa35e9136289f944cf220a8b0b15823acbf227050b4a8d09441839495184788734c3e3a089d18a8505463f660932bf28c2004cca21680b728c5f6c144d4e518f6185e8c69322632b328dde042b161cdb1c388557412ba25312c2882002c4a30b111a845094611e20849062485362d8a30c8b0bc582a2c3f16162b04758566ce0a15851855a8528461ae0a98b828c757476ae0a99055a9fe462dfa17dcafc8c266c2b161ecb0e6d8e1c4664567918400823c439a60acb046d8e1c42aba095d3ac887824103a0c49049987bcc932175918400823c439a61cf104e48fd142ce649918ef289f243cd63ccf0b4c5064611e21ec90ec857a461002089b0e4d82a2c2b160c8b0495873ac2d6a77810b4c9ca463d821680a948ceb3c11361c9b05458562c191608cb0e7582ad42d6a1d4513715e24669fe3acf044d92246681a3b7eb848c75943aba1cd30fc18210c18860a430b21828cc29ae1d770e4f831fc3eba1cdd04e982f4ccc4216750b3c82004bf426611044d8526c39360a8b0f458562c191615eb046585a0478a208f13b089f5843fda0b750ec48937aec2308010e908dffacc2373e104008300411e2299f0ea28f144b02208c90a6485dc42e960a8b064585a043c4209910ea09c5842cdd5811840099f843fda70610aae82a2c11ca0c8b0f2582aac2d0217910590830e2cfc3080104788782492420acb0e908dc62e7c308f13f7085bfc2a160b4504ae85574f0021fed0f048272478a27d610545858ac14d6155b0b4c8779411f20952bf70c200411e21d651e2896984fac20a8b052585d2c115609eb0ea2983843c121ecb0ac58262c2d027f610a57874445ca61d950b9f85dc43b62240704df98d843ddd50e18eca8fe9ac1c36f610e889fd863d522038afb0c2b242ee16f618eb28b94c3b2a173f0ea285dc43d6209b1152087bbc137e14af31b0c531414da39a6beb0c2004180208f1064582b2c155616810f048788411921d4117159c58629e215230f2882e8c18ce09670eed878ec2b761cbb04c48908c2e2208d0ad30c7fb42cba155d058e823942dca7061054582aac2c72166f0a918794417460c670eed87d1c2b8e0a7504865c18611e2174b04f582dd43b121f70afd0c2004180208f1050082d042f2a2d9f0b7f90a848d423c510ea0831443a8a69a12cd082a2c1596) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x242319938234413523d3d04d087a84392226f304c4855bcb3f21def0e7487a943e3217051dc3858aab3f31d6505ae8531465fe3af3063285614149a1cbd1b2c85c542bf21df9337cc2d543b9946f984008757462265e390b7e9f3e42d321ec105608f43af9f308010a95874ac17161f8b0a6585bac3ee216c10e5a563e616ba21c70f81872f2e1f361d9207c824fc9ef140f9a7bc8567c3afe0aff39bc53de63aba17dd21ec963642bd20a8b054c88f0c19165e78b9bcc75943aba0add323c87884d8f20a8b064582b2cbcf20a990a7482ba49cf2156f0ff28908c2a461e511cfe87b0c53b15e798a9582e2c40994e7986008759429d20ae90f74855bc3bde15230f288219473fa16b90f618281c5d9657b8b63cc20042e96162b1d1c85dc2c8f308010b408322c2d16098b054587a2c2b16174b0ab5823ac3ed61ecb0fb89f2e42ee157b98eb2821944c4547b98400823c43aba1cd30fff87ca41152084f0b6e8b3642c56092b0a9582a2c2b160b8b056582aac18b61e5b0e4d8532c3ee21771395c87e742f121e0904d88732429921eb10e498b91c107216730fe188fcae57308f10f2e82b2414621e08be5cc23c42f121e0904d88775493b154b984008757439a649390f948213c12021d010a6e85b7459b21e4f0b15878ac1256152b0e958816c15161e8b0ac582e2c3f16176b046d875ac3936175b0b758295412a61e530e5a8775412260c2d0499821cc3cb94939a4349ee6497b26e391889857a4bc732c4d054c5b8e6100208f10eae8c44c9072168106458262c1516158b0ba5858ac2ad608eb044d87b2c3ee21771054c87974159216fd0f04872d42c620a54a41cd40e43b521698a81cc23c42c56092b0a9582a2c2b160b8b05658726c29961e5d0fb885dc418622d50a5ecd2d64e3b231130ed490f6610021d5d0b408322c1516174b0b15855ac11d61f71054c85bf493b34c810e5a5c76610020a01236c587662d36099b0acd82a2c2b161f8b0ba587b2c2f162f14a36cc7574b1b20a8b064582b2c2d3617dd0af482a643c56152b0e9587a2c17161f8b0eb58532c2dd633c2ac6cc20043aba162b0ab5823ac153215e90f9082c84b75217dd0f4d8266c3d16158b0fe587b2c39b67918a5acc20043aba4159050085a642c561e2b0a95874ac15161e8b05c587e2c19160acb0b4d875ac299616eb19e185f7282b3080104788757439a616990b15878ac1256152b0e9582a2c3d16158b05c587e2c19160acb0b4d8236c1096151b0f358532c2dd616810bee901642ce6081d0ef28782439921770a02cc2004df3216c10fb85be663aba1cb5374c873f411fa3c6b060e5ee6610021d5d0bae82ea42d32162b0f15854ac3a560a8b0f4582e2c3f160c8b05658212c2a3614cb0b759dc64f93216812b4c83154dd322f39060e5ba6611e21789042482702ad330ba9040085a642c561e2b054587a2c19161d9b0b40831549c317c99840093c6415160c8b0bb585a042f520c550b4c872d41256152b0eea8562c17161c9b0a6587974145a1770a78cc58ac67b17719bdf482a642c561e2b0495854ac15161e8b0ac582e2c19160c4b05658236c2a3616db0f358726c29962f39208c5e46611e21cd30fce82fb43bda3b190f045846613aa1cb4a08cc2004cc321cb5045085dc29c331cd30439829cc2f79661984788757439a60b350ade87af4883274190b39820743bca1e090b6487324394174198478830742f121f70a20cc23c439a61e5d200c878247de209330f7989d0a803308f10f6482b2439416fe984788734c12660c1d0579831243bc97be984008757429421f210e5a82ef42d32152b05c5977a629961770b6f4c20043aba205b3074923a49dd21699054c876f42f5209530aad85d6c15160b8b064582bac49554ee984788734c2c561e2b0495854ac15161e8b0ac582e2c11b6151b0f358726c2eb609530f2985d8c12661cf30579879743bca0c49060e523a63aba0bbd0ade8c32ac1d31d5d1d2d985a4153265693db4857a4b75217dd1a06855aaf6d308010eae931a42d020c8b0bc582a2c3f16156b0aad8566c14aa1e5316a585f72cad31d5d047582bac15160b8b0b4d85d6c5f1617dcb0b4c23c439a6162b0495854ac75960a8b0ac582e2c4e560b1b0f3585d6c2da6095318ed831cc10e61de50f2e827242d394c698eae876a42d32152b1d6582e2c15fa175b0f29521a63aba08dd056e82ffc75963e930b4c82a642ab61f5b054587e2c19161ccb39d456ea610020a010a508dd52e7533437040054ea63aca1d5d0e69987242c16088b0b0a8745483521ddd05ee8218c3fa608f7046e82b7417fe0b452484506a611e21d5d0e69924a413ba15dd0fc1828cc12ee1c9f063f873fc3eba16ff188082d1415ce1ddb0bfd90ca4147e7b290475873ac15d616eb05458562c17161f8b0565879ac3936175b0e958557412ba09530b4c87fb411f228aabd94c5ad4156a17952594c200466c630d7171c85a028653080119b18c35c79261699054c8532c2d520b8b15d182bacf702230aa494c20043aba6fc91979958a4112a14950b5b8257cec5328e30a5a558a6b4520c77064797a44759d5a2984008757484521fd7048085374d51142298400823c43aba77510f0082bc42dee205b2ba49632411d60aeb0b7582a2c17161f8b0b4d85d6c3a56324ab7e4def24168a177f0eef85bdc3c9e34febde4c20043aba7dc9044a8525412be1ddf1bc2852d2fb934dc9063b8323cf1214dc984009a724f3921fd704809aa22f39334ff356485bdad3931d5d0a6e8c2142dee34feb0e4c200411e26c490440832042da20977047b93922cd933bcb0af6876544d82149ab564c757439a63a5b0aae825742fda38150bee85a6c13360a8b0ac58556c39b633110f29563263aba16b5055a829542ad61d6b054587a2c2d361e2b0bee85bf4153157498eae9b5242b161c9b0aae9552412a6175b05c5854ac15d62356bea4c58ac11d67050b6a4c757412561ceb11ab555263aba1cd30ade821cc2d6a0c1d0a7587a2c2a3551498a4d8726c3d16) (ReplayFast.packedGroup 6 0x16670f338776c2fb6083b051d856ec3ef609070ad382b9c3fce0c7b0f8382b1c3ace14e704238908c664e4f250ea0824d475e63e210e4b82ec43cad4735860082d741556169b261a87f741446090305d18f14418ce0a670b338799c3bb617db041d828ec2b761f7b04838569c15ce1fe7063d87c1c158e1d670a738211c48463327279287504126a1ea105508ebcc11a25bc10e4b8724465463b81044b530d629e21d650eae82d74d44a582512118cc9cfbaa53d5054c9cf542e2e0a9104688794418a21651044b826242dd208a50bee89634157a2b78b9eac7564b3a953d58a9582e2c2996288ebeeac295cadaa17172cea878ac3d1614ab0f548289416b159d58eae82a642d3215a90bee85ba413d208970e4b8548c3ca235a32bdc55b56180214f10eb282a4411a20c510b2887504131217550ee085874114a36330b7a8956414f554d58eb28757417ae205b2aaa858541616310105738776c2ff66d5539aa82a2c2d366755140685f72ceab4ee928aa85a642e2e16a9054887f62e6ab174b0b158556c3ee216990a7c8254adaab1ec334ca9a5542e2d5555af2a87b0c2986171730aa9a5562efa51551d658b4b2a2ab4ee91fed5855616ba1cbd15418af1abcab5c55044b8548c3ca21da306338259c3bb61e3b0add872ec484608d1044882a44392232a2ae2ad31549dd233d8a62ac757439a63a5b30b482a642d3216e90bee8a5e42d361e9b054587a2c2ab60953047c8238c4a760932abcac23c439a655950fb6823b4191e1e5d044d8726c1516158b06458232c12560a9939d485a62ab2b1d652a5c8314c111624f13d0a5a65616ba0ad30a6182b0c5eb161958ec48ff52832b0ad30bd98284c2d261f52a74ac767470917695856985e743e0614c310e3882ec18ce0a670b338776c2fb6083b048382f9c3a4e14e70abc825e42fc627470fa98264c172617b31ce9825b2a12b14f13f0a85f8c2e621f3104a487524a4ca0804ab8ac2b0c3bc6091d04795ec5658e6208aad8ac5fcc2a196b15842987d4a962b0c010a788759415a617250f9285f8c131217b30fa982f243f921e230f49854343f421534a48ac2b4c2cf60ae70614904563b3a17b2bf0ac2d7418ce0a670eed85f6c394e1f071b79872f2f42b0c010a7887594fb4a72a505e885f4419120a89061b82ddc39ee0af70ac087e04176e46a530b29c994d6ca5fe50a62989943e6e09e92f1c57f96b7ca1cd10a6882a443ca21537059b8b13471b55be58eb282d74e1ca16a505f29479411a21e51059b9c794b1f21cbd06338299c29866ee50eed85f6cee021536b8f2d5d94394d51e58548875442a6e5ae5295282cdaddcb1d5d055e8ff24144a16e90ef28be3c2fb95ae58eb28548c3cca0865227287c0c438e0c670eed87dec13f60c070e8c825644de544e585ae82b4c397a208b1aac85a9ae1cb1d650b8a830948eca15230f288234415223c232bb2c776c3a7609e0a3b2c2cdcfaca49650f9b5ad96170e08470eed828ec394e1e672c7c5f596f2ca17db0553963e418ce1ddb0fbd8221cd2c97965847d8321cd2cb3a830ac2525963d4a1ce913e482a62c2cb1d650ff282454b8ca21c706338599c3bb6083b0fbd8221c167609e128329c9962efa6264a932d65042de962658eae8b134c3b22a78ae32c2d7412061f030e5e8729c154e1ddb0bed874ec11f60c8704f094196df4a1f510548854dc589a2d2cb7d2c7a443ca20b370a8c856143e6e1ea50e7482a642c560a8b064582b2c424632c8bed2c300429e20811060885a243d121cd70eeb826042f020c57235287d4413c21d3b059d8776c10761ca705738599c7ca266a58481963e28d4b1cbb3b12878ec1206096710e35ca968f727bc4a952ce36c144a27c8a152c249417da0a48ae52c300429e22d710a689529618a2165114d05129618a21d40bc52c534439a20c512452c22443a8170a593a082e8c394e2bc10eed85cec664d6f2584818e2ca9e4b0c010a788759415a61e81044882f042f821dc10468879442ca209893a4085ecc2d2649250505830342fea1e030a7a82464298a3918a492c759417ca17e5053287d243ea615790b0e87fe4142576258b9d872ec3bb61e3b0e538259cb1f16a258add82eec3bb6083b063385a9cb1f17c2584788734c56b63e3b0ac5824cc3d961e6b05d28b16ab04b0b5d0b1d8f1443c761f0313c85809616ba15db0b1d8776c3c760c6704d3872f43e0614c30bd15ef1610021d5d0e6987ffcb08a48c50500940e415321699056085ea43d8209a90a6087dc42e961f4b04658532c15161e8b0ac582e2c3c960a2b059582aac10d6176b062d8772c39360aeb0b2c87974396a41910b7e8c44c3baa0c6305318598c3ba64c090be18292416ca16391593877a2918b080104788757439a651450b408322c2d16098b054587a2c2b16174b0b15829ac2ad608eb044d85c6c3d961f710bb885a643cba0ac90f04858c417121de50f7985a74145a1cb505de82952a28b1d650eae87884d8f20a8b0b4d8b134153278450a74857a415d21ee90bee855bc2b3e1d7f057f824fc3bde15230f288219473fa4e790f618a76448457845bbc287572b08b1d5d04f69b2142eba618523c29b1e415160c8b0565979e4ef0b0a990b4c82ef469ed47858400823c43aba1681064585a2c13160a8b0f458562c2e96162b047587dac3d961f710bb885a642f120bbd0f04872d413621dd4b0c2c200411e20a010bd4831542d32162b0f15854acf9f20a8b0f4582e2c1596176b04258532c3baa6e992e42ce78c2ee16c8584008300411e214f10eae82d7439a670f9050082d048df21fa304318318c14c616630acf875fc15fe093f3fe8852fcb40a09030f81872f4394e16a704d38776c10761e3b0b9d82eec2c7624230ea08314411a20a910e4885abc131209a9046485a642c561e2b3e7c82a2c3d160b3505658212cdd321e08ad02c300429e23b8f10e38750418ce0a670b338799c12ce0c510eed85f6c10760a3b0f1d96f042b7609fb06038221c3f8e1ca70ad38289c167608470e5d85abc12b2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17d30b0f8de3c2cf23d8f05cf8222c8d4a09032c1287c0cd44a1cbd12118cc9c394e1ddb0e63923742c5e1ec305488bc4c11a20c511399523763ffe2b5b0ac58592c3956085b2c0e82d6411b215a90ba155d76100208f10eb287ffcd53a0881056885b4410120a17041b852dc3d6e0a770abb85ddc11ee14f70edb859e4b8ba0b15050a8908c2b760bbb0eed820ec3ee217fb063385a9c2e9614cb10e382a2c171608db0a958e1c42d3216a915d199a9462155c5d8eb299e742c1608150b0a8545411163101166185bdc3dce15e7041d878ec6216205b0fed87eec3d8617b72b6a8cc9acf3b799d0b7b8542c40b65c550e9b879442a46759d049b87aa4a2aa169926cece96cc2d1759d8f6182a4459661da2a2cec7c9473a5799da35287dc42e9614cb054582e2c2d36152b0b4c82a643aba33d90f5485f74126e16e905488d5cc3a6d6a9d8600823c429e21d650e6987ffcd85a160b0f058242c2a1608e50e7283174c9da176d0a768555c16ae1677064785a3c3e3e1d5f043f859fc12fe157f04f882fc4107e177f0b3c91a94c03a582535128908c664e711d0f6182a44a15a08d10628859446d86098905e0822943fb1711d8400875743ffe1f2f1c2c8ad6c2b16164b0aa585cac39561eab042d8296cb03a2a4105ac85d0c3cb2175d19ec85af42f86152b1d548a50417161d910e90977a2b03b0c010f0882c4411a2501d85a091292c03b0c0105ae87f741446090310e38f14418ce0a670b338799c3bb617db041d828ec2b761f7b04838569c15ce1fe7063d87c1c158e1d670a738211c4846332727928750418a209350f5082344b7823af31f108780c39223859195182bbc2d7e16130637873a417621f190e96894442c555ced85ae8871ca6da0c670a618ade2c9db1d650eae8734c3ffe2e472b9687e8c10c616630f6b8575c39ee0a4f0acf8277c3afe0aff04ff82ffc127e1679235292ab4b559536d86008759416ba0ad310e3882ec18ce0a670b338776c2fb6083b0b3d8241c2c8e15c70e5385aec3e0e0a47056382f9c29ce1cbd0bf187d4cf8da17153b4a90fd43fe60805284a820846f661cb0be36c53c43aca0ad305f287c942e4a4b150bd9826242fe64eb0b436c30043aca0b5d056987f741446090305d18f1444e8e0c6705338599c3cce1ddb0bed820ec147615bb0fbd8241c2b8e15a7057387f9c18f60b7b0f8382b1c3ace14e704238908c664e4f250ea085da418a209350f508543475e62e270f01855e42fe636c1040256ab650b22c4d0b4c52ab63d860a912318854c4297e58ad05118240c3b462db31d328319c39a231912b6a562b6b04a6a2519138908cada950ad8bfd87fec3bb617db0e538299cb1f20a230ed155cb6100208f10eb287ffc70e227c91fd48236c39b60a8b0ac585d2c13361699054c853a4f85a15e10ef085f84182e1e170f4b82e5c3aae08d7056b8275c10ae0bd70b3c91a942ee24eb53512930d448461ec339ea85c5ae45b0c01052085904fb4a17d6be16c2004671e2978b616c300429e21d6505ae87ffccd9a0b290a5482aa43c2e1517051b8783c2d1e1e8f05c787e3c149e164f0587859e4ad9a088b1b5e82fdc3d860a9105ec85fec3ff608070eed85f6c3c7615bb057387cec14ce09c712118ca5411a21da30b2887fd41312091d057a57b3612661e090fd985624154956cdb6f48253acd9b0c010eb282d743ffe480d054a85a543d2a0b970fcb856dc121e0a1f0eaf82d7c29be0adf04ef8577c17020a3d0a9e8217c2cf2720d0445995349e9a36bd0a9753d363aca1ec30548873d4398e0ac70b638271c3bb617db041d878ec15ce0a670bbd8201c652a1f690a5287f62ca9b1d65056982b14a41a152f15ad8562c3d960bcb041585cac39561e6b0f8d8726c39b61edb22fa859348f1a0a151211874a42b761dbb0fdd8776c2fb61e3b055d8731c2e4e1dc70af3872c452b61de315b985ecc29ea1e2305a887832ff1b16e70af385f6c3c761dc70fdd8cb0c2c19478d856997c34d51a1ddb0add8571c15ce798d0f2e82c744f060a0d0f288788c2f5e17b30fd997fd2f31b08f10a788734c15a609ed05f6877b43c1209330464853cc131217b30e4882b0cae2a16f512ac85f9ad51b08f10a788759439a60ad305c38731c2e2a16a50ef285494124a09330f04853cc11920a9d0f2e827b429ea08f50e4882b0c4db15f0d8400823c43aca1cd30bce830942e4a1f250ef29a3d43c120bed0f2e82c743de609330b4e95fd4b41a1ddb0e6385c9c4be6151d05a1853d47de21e11046c829243cb21d4d1c6d858ac3a560a8b0fc58322c2dd661190b405683629e215bb196189e0ae41b6de905ef548363d860a910e7a8731c158e09c70eed85f6c3c7615bb04fd87cec100e24233a7a520363ffe40f504ff82b5c2f1e167f32fa57fd639a60933054e9f092efeb0a250ef255fd611e21e5d044e87c743c122a890e9882444149153f58b858742c2f6543f58eb285c54180a0a850abc537d63aca0a910592913d2cbeb4af522fac20043aba6265162685d74153216990af485bf43b52168106458762c15160b8b05d5855ac11d61dab161a872d295eb1d5d0a9898994589a1f710bae82a642e960a8b18475d3d63aca0a9105928f5ca89eb09690fec5e3d639a208912e525a3d611e21cc90b6482724f2321e5ca07ac200411e21d652bca85c042bc21de105f085f8414120c170f4b8755c11ae1ed704eb8215c2cf254d50445935d68d4a7575860082b4cbb6a0b430f618530c1586171716399c1d4120621c71e288319c14ce16670f338776c2fb6083b051d856ec3ef609070ad382b9c3fce0c7b0f8382b1c3ace14e704238908c664e17b3279285a4c3a820935156c5c1d639a669953512853cc48465bb539ea858ac3c560a8b0f458236c29567db4addac734c2d36099b05458562c11561cdb3edacfd2c11b15db5a39a82a2c2e96162b0fb885dc4153216990a7493ad4d44a582512118cc9cbd6a1ea90b8b57ad6adaa1531052b53ad618020b5d0fee8288c12060ba31e288319c14ce) (ReplayFast.packedGroup 6 0xc150e5e82af459063112a289c2d7482264a1304e1872f4589a177d1cbc8c44a82270c010a788759415a608a50a52826242f6649150ece93a542f423278a509c7f642d522c4d0e4c5884e3aca0b5d056987ffc102a16152971877fcdbc616b90a7499b8c2bde57e30e4c85aa43fb215c304e185ecc397a1df30b0185432afc71cd30b15854ac15160b8b046d85d6c12a61e530a8982c4c126617631d655b78e16ba0ad30af982c8c2f661cbd0ae1825cc3fb20b7d0b7a5c78e29e21fff27219cd0c2ee21589055882ec4131236610edf59b8e18020b5d0b0c878643a821cbd04e18c9caa5c71d6529fa82b4a85c71d6505ae95d8c187a093d0a9f87abc3ade0a910f61879442a4608d13ace822ec3976088b041d878ec2f4e09670bc18568aaec71d6538b185624cac608150b0a8545459865d630e97830bc39222622aeb1c52448d8608d10f61879443f5d6563b4b19aa8c3b6e083f33915a58e3e5e093733915c58e180214f10eb29ca8cd8c6152f0e97830bc3ca215233e2185994131215bb14ec8776c3a76173b04688534411221ea104f05b18ed546085f0fd7879442a46686323d15e18e50c60bfd0b5c5a18e29e21d650569859943cca09890add87eec3bb61e3b06338579c5cb21da2a3d1c2d74eb46173b0e5d8776c3c760c070e5382b9c12ce16b9143182ff44e8175a386008234429a215c11b6187a8456b239fd050385b0c2fb662bd0463829d2bd470c010eb298f0c11a214d10ae08db0c3d424bc315ac5aa8e18024ec305ae5ca8e180214f10eb2820542c2a151518808b30c15ce16e70af38776c2fb61e3b0e9d8281c3f7609890b288234429a215c104f08ad643f5e0a91061759c8e3aca51c3049f87e7c3a1e085f0b0f874bc3f5e1e510a919388c102a16150a8a8222c62022cc30e9f85b9c11a214d139a185f6c3e2214ef05038db0c2c3216b8a711c53c43aca77c30e9f9f08c11a21f110a489bf0c88461ddb0b329088e2b760988be11c5cec39761ddb0f1d8729c12ce6f2514315108e18026fc30eed8576c180e1f470ae3875042d720a75043087832df870c6737928d28aef871d5d30ec8cb5412a61ce30571881d42fb94bc39cfe8301c13b233cab1e1c75942e7614bb0e5d8b30c3bb60a3b0f1d852942b760c0705738211c12ce3c79194a5470e18020b5d256182a443d8646c32761d1e0cf67a0a950f4a948328d871d65040a858542a2a6402a561c75942a5e0c2f0b57858bc125e1df70f288548cfe8608150b0a8545462022623166185b9c112214d10bed8eb646d857f438a7887594f88608650b32828bce68609af228191a94d68709890e4882342e687080104789390c2ee21f7105d8856c43d621e09056585b2c3d960a8b0f458562c2ab61f6b04c58794c2d020b130e82877544ea94e438e6985d2c39960a8b0fc58236c3eb609530f298544c162609330bb18c44af887262316d18f08c3bb6173b06338768c15867ebcbc21c757439a609530f298738c11c6151305898f96aff071d5d056587b2c1516158b0aad8266ca5054783860082d74f67a0a950f4a82e04147a4f4cb1c1c75943ffe1f830a6b875dc3b1e1c9f046f831fc11fe1cff051f852bc2cde7183854887b0ca0061e513f41c20542c2a1515058a8b30c11a1568384949420acd0708010eae87ca4181e0c8f166c8bf6479c1528384a98794c39c60b130bee5720e3aba3ce1056587b2c1516158b0b158266c56b60a990bee85ba4185d50838ea29c40ac10715350a865020e29e20ad30add82b9cae06411504c455c0e15a60ae70ff385ecc13262a2ab581c23c4aa061cd2b981db40c11e153038ffa85fd4141543038f2582aac3b221e38b681c2b2c2f9615c90f045540e3e3a089d15485140e2b766a250eed8240c478d490385489400ae20708010eb2875743ffe53fd0f8a82254292a179704db8543c183e155f0faf8737c3dbe1f9f0b3c99ff48ffa7c0385489700ea00608150b0a85454162a640398808b30c15ce1cd104688776c18a22582a801c7594f67a0a151211856ec40461ddb0a918319c3b4567fd8f6191ff6396a16eb0fc5874ac60b21698b9fede6f411a153fd8eb28757439a61fff2dee857743f06084306218590c146616330fab8535c12ee1d770ec78727c11be0c7f047f873fc147e16792b3e82c543fca0a15048a8908c2b761dbb05dd8776c2fb6083b049d85cec2ff60c67064387f6c2d4e21c72dbe9c3f415227b7cb87ec30043ea2577d1b6187a84eefa39fd10119edf2eefb1ec332de55df618020bc115d19edf6ae7a14aeadbec300416ba1e910f28831442ea20b510b378750416827f3d054585d2c2c561f710bb885a6415320831055885aa429d21ce90b1087bbc18fa17850afe872f2acfb0c010eb2956f42c1608150b0a8545411163101166185bfc15ce16e70f738579c3bb617db041d878ec2ff61e7b064387f6c3f76332727de831446d860bc115d1996f29f7b0c010a788234411221c911b61826243d4216a1178582324133a09bf17ed8794c2c2617130bc287bbaab7b7b3d32dec52bc8b7b31fb3fb05e6f611221c910bba972943aa262bd1b61586f6163a1e5ca0dec767413117ebd860082d7411221c910bba972943aa262bd0ea082f6c78a217db0efe8771c3c1962bd8600853c43aca0ad304d085a843c1a1dc705e385f6c14761dbb0b73855ec131217b30ece8259418517f3d84008322c155616810574828e2ae7b33193fb091cf678561698bd9ec2d743d860a91321e9e4f4eb3a08d12de08288c2a46173b0f9d985543bb617db053e9bc02f27b0b5d0f2885944d47a21c70ed18288c3fea6155063e829f439ea1cc704e38776c3c7609fb04038be32d47b14f10eb28319c14ce1ddb0bed856ec13f61ffb04c485564114a17d8b21ec300429e21d652352942b411a21cd10f28831442ca236c305e08ae8c17b208a50aac8262417f60a3b0bdd56f7611e21d6505ae8734c3ffe575d04e2857143b8a0bc50b4b8265c116e1cb706078583c103e171f0a4f82a7c3d3e099f0f78877c42ba6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5ca50fe08734288d714f10e488b5c42e923aff0f9d5c1ae18021d653b558285417ca14d10b9d87cec29761ddb0bed828ec2bb6153b0add859ec110e0b7b04c382b1c108e1d8505f785914d3561c911c8c85c9446b259ab8510823a2d3570c010a7882a9413120a690ea0824a49c86177105589b5caed570c012395982acd1560a291211856ec3b761ddb0bed85d142e761d7b0b838321c3ea21d850fe082fbc11d24e431b398bdcad1571d650a6885c54a15733590a5d582ae29e21d650ff2853442e761ddb0add8262418ca5372a395c300429e21d650484872443a522d710b9d87cec29761ddb0bed828ec2b0e0c7b05bd87c1c148e0ac7042385c542aca1e052d15820843e92161d051285514397e0ae304a98556c65521d5aad15c53c411d22f730ea487cc4b2822358a115c731ceb960ac6ae15cbc4cff96602b0b338e3c418b1642b996a8254a88571de51fd4879ac76122406a415ccb54f085702b8fe08288439e9602b85ae8740cfce57fcb8ad18740c4ac56fcb8600853c43aca45cb0b208204418220a110eeb8315c162e1ec3396582344142a17d90bfd87feceb971ddb0bed8299ca11545cb8600853c48f160941056882f442fa20c17061b872dc136e16770ebb873dc15ee158105db878dc3d860a912e659cb2e2e761cbb0eed878ec12ce508aae65c759494961ddb04fd8221c394e0ae70ff39422c62020a670b3385f6c10761ffb05638759c29ce734b0aac8794411a21f510ff28285473fa1e9915d15cd2e3aca0ad3126485f6417b217b3060a8285417ca0b2506348234439a27b1505cc87a642b0a092904a287cdc65aa764b0f7b8542cf085764ba0ca85a4cf49653030e7a5e92e40c216930e6687d4a94971d650bfd8311c398e0c67322597ecc11a21f510bd182854f215644b85ae87944df161da30bd1827f43fea0c830e7a898ccf62a0a1d046a5be2e6202407304f38556414760bfaa3c5c759416ba5e8b0f618730c399e153f042f9d5ccd3161cbd0e818e2cc102a16150a8a82c5462022cc322455a62e394e16a704d38776c10761e3b0b9d9522abd171d65334587f3c299e7c030e6759a2efe160a910a9f8217cd517757328458776c2e76448b18809c5cc2d4e09a7041d878eca9170bbb0b1d925ca89171ee70af3820ec3c761fdb0fdd925caa1171ca705738c404e2e57f0b86008759416ba590b054a8577c10be257310598731c158e09c70eed85f6c3c7615bb057387cec14ce080712118ca5439a214a53c85c2e645745590bbab99d82c2a7e4a730ed185e8ce2e615230e53963cc3bb65cf2bb05c7594bce663f3040a858542a2a0b153a05879442a4628d9046888e8c2e7609990eed93102e817202324058776c2e765cf3046883144bfe5480b8aed827ec6cca1559191389a342fb15ff3adf98576c3fb61ddb041d85cec2ff61dfb1c9956fce180236650ea0821a453a60a58b1f9c300416ba0ad30ed185e8ce2e6152304c187e8c12c61d6304eb853dc189e099f0f6f855fc39fe17ff0a85963cc89e60c512e798776c2bb615bb04fd8d9943a8215591913821a43e762df105ec573ce2e7617fb0e6882e646cca23d305ec513cee1e63e8d0468563ce3aca0a1510118908ae1e71d650aed856ec13f608871b3285564644e1f3b0bed87fec2fb20bd9060a82f94133273738ec294dce2a8a637385f790dcef0867f831e708cb52dae70c610406830a2eae70c6704b38776c3c7615db0add872ec92e7366519935c5ce16ba1da30bd1827f4fce70c830e5e579ce394e16a704d38776c10761e3b0b9d82eec2c766a739b328c89a94e71d65040a858542a2a0b1518808b30c3dce1cd1041d87f6c6cc964738b8c95a0c3d721ee504f282b943b7215b931c19beca80e71d650b0a8a0cabf677e830eb25bece8d664bb33dd998ecc3c5e08af3c595eece3ffe169f0f3f9e2ca97671e6f05d7829bca66563b38a7882b4c2a4671b33c59873b415da1eed061f87b0c3ca2263304868d7c4398d71b38a7882b4c2f8a1fc504128787c15221e510f6182ae4896617d8a359c300416ba1fff0a54872a415521f8f058782fdc3fee0a910f2887b0c2a460bd90e5c912ce54b217fabc59c759416ba0ad30fff94ccc12861d430e6b82ddc29fe1e3d0b1f879bc395e0a910f288f98ceb3a08d1040a910cc2e7553338600875943ffe6633241987ddc15ee15810fc082edc2a6e0b37054887b0c3ca215233f41984ce3b46166704b3820ec3c760b3b0e5d827843ea166338600853c43aca1fff0608828442dae0c570a4b87c5c2a461ec32c198768ceb3a0c670ff2910ce3bb60c07055c560ce3aca16151699520ce3aca1fff3be982e5c15ae09d7042b85c5ce3060896bbe9c75943ffe5a53058a87f94142a09151211856ec3b760bbb0bdd87eec3bb617db041d828ec3c76173b0bfd8731c18ce08fb05038321c3fb61d070b5382fec2bce46d30557830bcada709593369c794441e546d385ae87ffca5a6093d0aff8f98c3add52d385ae9e34ca9a6085f0fd78f9443ca215233c315534e15221ec310599240af1a71d5d0fff827fc2eee178f054f8737c15be167f0f1f825bc15221e510fa89f54c2d7229990a7499b8c3a32177d16269876472f217dcbea9c30043aba0b5d056987ffc2e460b230bd9872f42b860abd26fa85f643fb2258304bc854e42d5216a11626987642b0a17dd0af7827a439315a538600853c43aca0ad30fff90b8c13fe15ff0bbb85e3c153e1cdf056f859fc3c7e0aaf04b782a443ca208d10b9d87cec117614bb0eed85f6c10760a3b0aed856ec2cf61f7b06038571c394e0b67057387f9c18f61ffb052382b1c17ce16870e938539c108e6213234982f942cca1e6504c485ecc123a15c3047985bd43e921fd90b6699a4e14425940a349c300429e21d6505ae82b4c2f3a7b130b9182c8c2f661cbd0a528570c9bea17150fec855a43afa0b7d053e8750411e61cf5048e8287417ea0989061487ec410e208530f62825b42ea57b138eb282d743ffe16b90a749144c3bfe71e30af799b8c3c32) (ReplayFast.packedGroup 6 0x1f710f9b85d2c11960a8b0ac58236c3cd609330ad28779413720b370a91879442a1971c7850e99be2a38f1ea522155871e3aca0ad30a998788c154a62c70ff987a4c2fe609930b8a9636c2a6a0b190a8685d44b85562c78eb282d742f3a7f870469875f417c61f9904b68a6543d3a0b190f328282a918f0b5d056989d1cee8e17b323a3872f42cd217e305025dd1e3aca1f250ef1830128e8f179d0b499fe1c3fc6096d0b1a87a742d59634784728739413ca15e5173d5b51e8176564720a35d51e3aba61d9196a85f7439c60952aca3c7d6cc28e1f8b0e655c51e17624e430bb85851e63762fdaa0a3da62ceae6602b190a9391e15ce3e8d22455591e16ba0ad30fd18798c12c615630eb18275c29ee0c4f04cf87b7c2afe1cff061e824f43a6608b30a9f87abceae67d872fc399e1c108a7f870ba285ffaff0f63870eb257e1e3aca160b0a8585ffc2d8a4386b3c3c7594970e16c5046298dcc2ffd4b878eb29161c2ffe6387844590e1e13061f52bec3c7d9c29ce1ddb041d8576c2b7608bb35395161e18a67c870b52824a4c3b21d650eae8734c144a32d50f298254cf08608e30e7182fbc2fba08650f09875bc126609b91e2d54a1e39c6628784998784c2fb97c87a8bd91feca00e7deb265d9a21c145224230edd85f6c8cf568878600853c43aca78f50b9d87cec117614bb0eed85f6c10760a3b0add859ec3ef608870b238571c2c4e08a72c6d831ec16f61f070e938211c3ade171504dc85a8c11462a112d03823a4144a1e810448820849c0e09890b289b56a9c0f15890fa49566c2c3a09530571872fab40f0c010a7885e7414d22f7315d88b61c3a820bef062885e843d4a150d240382624173a1f3105b682ab2900f08f104649b76aa00f1ce11b328576c17b61ddb0bed824a43af617070643930ea8ff714f10eb283094142a161537bd85c9414d252fb1b3282e643d320bdb0fed82e8c2fb6083b049482f0c2a460c8705dd875bc3b0a098904dc82fbc11921ea527219276c3bca17710f29829ac2b621d05054590c0aa5f70c010a78932ecf1ea1d410b9d831443bb615bb0b3d8221c131269db046485efc12522fdb0f2985c4c17de08190ec25bdeef2f64cbb3c7a85cec3e7614bb0eed85f6c147608872c6d8261c144e08470eb782a941372158922dd9566c3b0a784305f75e5ee39c2366504748576c3bb61d7aa8bdc7594cd760c25050a85854b8f6366505ed85f6c1252467b86438cb543ca6784304a982fbc11c61ce305c2908ec62255c7b8a7887594fbd60a590bcc932ecf1ea1f230b9d87cec29761ddb0bed828ec2b76167b0fbd8221c2c8e15c72c6d8261c144e08470eb7826e48b76172504c485944dab6081934ed82fbc2f7e1ea50b899276c3ca545bb8600853c4154a15891c8c85524ab36784304a982fbc15c608190e5f875042eaa1dccb35dc7594d1767deb052c85a8cc576171528559e3d2c5771d5d05148908c3b7617db3b1d532ee2bb61fdb0eed820ec2e760bbb12119e3d2d1771d5d1b3282f6c2fb609293b1d502ee3aca1d5d05ae82b4cd5161fa30f318258c2ac61d6304eb853dc189e099f0f6f855fc39fe0c3d049e874cc1166153f0f579d5ccccb6160b040a85454162a088b0bff9a0ec6cca0bdb0bed824a42e8a763b86439876465aa1e533c218254c17de08e30e7182e142fba423b85588784c63622bf10bb8530ee3d3208e90ec28bdcc17de0831272187dc2d0777deb3c7a85cec3e7608bb0eed85f6c107615db0add859ec3ef608870b238571c158e0a270f938749cd1b658db0eb7826e483b67372b6edda76c2f7e17130f298556c93b60a8b04928e5a2d3b708711b305276e16b6559b0ac5878a4481141db8a74826642b460bc32b6d85514f5b556db8a78826242ca25adabd6dc28948ab55adb8600853c42f3a098904649926c16321d4105c28224410420a210638875b42dea15cd0a8e5636e2a466f5ab46dc5e6414b21ca30512855149eb609b90eb79bd6e3ca23c22a7adc53c48ab609890b288f08c3ade6d5b040c92d6e17de735b8f529e10cff060b5b1e708562c48116d5b8a7882c64170a0c710fe49820a8ab70c010ac4872444c461d6f2acd8254cf0860ae305f7872fc1032161d0ea085d542de9665b8eb28768c2f460bc30a918260c3ade17ff04dc8542cf2d6745b042282314c6e5745b8600853c43aca7d1b06128285417ca771b3ef585e6429d278f50b9d87cec3bb617db0aed856ec158e519b0ac4872442e9216f50aa29566c12a67843057182fbc397e08190baa87502ab3708f10aad82d6c1516158b0565879ac79c225a0a8cdc53c413120c010bce823242ca214d10b9d87cec3bb617db0aed859ec3e0e0987056387c9c154a0a05324d87504112208b10610854742de9649b860087884103217a105f7830a43d4a164504ce90c0c2f7e0a8b0b898556c3ca5771b9b328566417b617db049485d14190e1d8505f787a949c863fa912035f46e3aca4a1b1b328576c3fb61ddb041d824a42e8a0b8705dd8908c2e2a0a2530ec8cb542d4a09530f298779411c61ce305358fb8c15161e13046d8c6c294370c010a7887594fbd6179939f58242439221d2916b885cec3e7614bb0eed85f6c147615db0ac3831ec158e08470b8a855942a8a08190ea09efac2dea0c210fa45efae2c3a1cbf0571824a4c85573eb8600853c4b1d654a522f55f7ae29f60afb0eed820ec2bb615bb045d8cc9a8bd70c010a78853a4f5d609890add82eec3bb6083b0b9d87f6c29a21d410514820642a8a482b05f75ebae18021d650464854a4d1565ca50b52831942e760bef0eed859142bb61d410f1090c0c6b0a7842ac75c300429e21d650f4082244e6d61f510b9d822ec3bb6083b0add87dec15f6242304c485e64d1560c65058c5cdae29e2179d0ffa85944131215bb0eed8731c2e4e1cf5057a85d542a39796b8600853c42d521d9904cc82e64e0d61ff5062885944e4d6472b04c4856ec17761ddb041d8731c3fb6702b0ea05c9ae180214f10eb28285488d609890add8776c2e76))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xad30b9e87e0c3c8609430ea187d7c15fe083d0f1e87bfceae615a30ac19ec3c8e1f0a612b1b5ec3e29e278f50b9d87cec3bb617db0add8301c2c8e15c705b387fec148e0ac73369879bc2e8a510f04c487244841e1cf4a887c2004180214f10b2882434133a1fc90a9a87e4c2b7e1e2104309a75c7a261d6104f785a042e263d84a107c3004392217d9057a872bc2c3a09b9046a87cfc3d0215350be68289415c6663704a95803e180214f10eb282d74df966cd70f8a82a542d2a1e9505cb87e5c3d6e15b704878207c3abe08df04ef8577c147a153d042f8533c2a5e44f7387b8582c1116310105ef82b9c2dce15e70eed85f6c3c761cc70ee387eec1252174534eb8797cc5ee09890b28826742c1962f78e48853d439ea09ed0b0e8228c14be0a0d1a5c986f289ef1d65042285b1417be09292ceb5c3de3aca59370b5287f94f6ee17af04dc99ddc8eed77778a688b5c4658567778af2975da8eef092926bb5edde2a461e510f068571c3b8e1ddb0bed85cec3b765816aebbc73942dca2e7aa6bbc2514144a6a76aabbc53c4f16e457785699735c2f660a67056185f6c158e08f4b0bbc2b9ce26e1ddb0b9d8b5c2dcef14f106338259c3bb61e3b0add872ec5ae20988b53bc23c439a63fa90ef29276c14d6166b0f35825ac15161e8b0ac587e2c15960aab058d85a6c11b614ab0a8d8232c153640b705ef8260ccb6e5db7049987eccd76e1e5d040e97212d76f08f10a7882c74113a1e090ac49fe34fdad5db78e6985b4c3e3a49b6badbc7344751a0ac6b2dbc734c3cbe46b70b69906dc936f1e5d38dbc23c43ee22f392a98506de29e20b1d1fa285624b41a1ddb06339fe34b9ad46b784788734c126652b70f2e97d842d3952b78478853c413da1ded040e8297c3c120a6d04648ce84b9ae78b785738579c3bb61e3b0e6387eeca02e14f4a05bc23c43aba1cd304a98794c866e0933043985d8c3cba17dd0e8982bf43efa169d0f64878e2866f1d5d0e6985b4c3c261cf314f1879742d7a1dbd0a719a542b26f403704c19d8dc17bd71378a7882b9c2bce1ddb0f1d85cec3f7632c30a685d8de125256378ba29675acc6f1cd30aad82d6c93b6559b05458562c174a1da5058d8236c3936169d2953824cae86f1ddb13c1550de3c463e78b21bc548c3ca21e0d0ee385f1c2fb61e3b0afd8781cada54037bd6b9df5c15ce1ddb0ebc9f75aefaf0ad32e6b8299c3cce17db051d82b1c108e45d73f6b82b0c3ee608f4beebc7a1c170e1cc7063385e8c15860aa522ebc7244723214f4acebc542cc4cd69d7aca39c51c12a61e5304898744cc2cd7ed78a7882b4cb9ae17b306338776c2b7641bd2d065eb5e3aca4d672e6b8319c3cce1ddb051d856ec108e6966ae6bcfd1c15a56cd78600853c43aca789706208578410220c11050885844142e091704cb85e5c16ae14d70aeb8775c130217810e8485c2418ae0b170f8b97ecced2e08d1051487f94142a091504a29385ceaaf455704c19899c2fad455785ae82b4c2f3a21c706338299c2cce1ddb0bed820ec3d760c0704838221c2c8e15c70fe38589c394e0ae70b5d87c1c148e0ac70f9382f9c3a4e14e733698525c137262670beb9ee5c12f20a2528e382a5c932e33a90bd9872f4d32a09e30e7a9fe1c29a60b5505c9825b2f72f0ad33acb89d1c2f661e2324cb824343c1a0a710f4e829348e8e1534bacbc2b0c944e1cf5057a8adcc396259410b025265e15a61e230486878343d3a17f30a9a859c418321784bb4bc5cec39761ddb0f1d8729c15ce096730158a3c2e52f28271b329d25c3bb6173b06338c89c42b228f0ba4bc56ec15ce32271a598a3c2f12f1d6536338573c2e9e1fcf0b1b878dc2f9e1d170f678233c2a9e1ccf04fb82514bc2e09150a8a85f94144a79170a858239413ca15e51c38820bc7f5208db0a6282a2c638e0b4ebc8bc7594cdce09290ea79899c137251c7041785314169d5e1784949985c9c2f08e50e72827945cf566178eb29899c105e088b23529140c484678f531b39805c2d4a0a252c0b8753c137254178ef28fea414d64af10f355605e29e21d650f2885994d68550178e4882622c02f14f10eb285c54184a66e70ea7826e487ce686d2e7687c942e4a1f0304c48b1ccf62a165139fe50f9e180214f10eb29471c169e5ae70e52826242ca208d104488db0c3d4216a11b2c8776c18ce21c70481963e4faca1ea719fc825e2cdcf15230f289f10af5cf09b928e356b9e180214f105699c39c18ce1ddb0f5d8241c110e0ae7204195c0c12f217b3048487a742fe60b850b50859c2e1cf21c7048187c0cb1f22c733d8a82a9c3d4e44e53cde85f6c147609931311823ec190e0b071d4188b72c6cf084735b2828ec12061e6710e35359e3aca0ae70af38776c3c760b870fdd9a59e48461714a4b3c5494124a0c1d1f855859e3aba1cd31889856f42ec60933046d8536c15161e8b0ba5823ac12b617710e5a878b4152562678e699d51c65aa3d94ae33c238ca50d6c678600853c4da8e0ad10ee882f442fa21fd1060b830dc396e09b70b3b875dc39ee0af70ac087e042a120bb70a9b825143aca634721d385b14118a1ef721b987cda874f1d6504949869c102a088b188087bdc2dce17db06438cb543ca678430b0982e143e6d61a7b0538260c3a06602b0f7b8729c154e16a70eed85f6c10761de7064387b9c9c4e62a6a953c20743cb962a78eb282b4c2f666995196a9e10c12a61e530f9b82d8c15c616130fdb82e14143a0be504795829e16ba0ad310e38a19418ce0a670b338799c3bb617db041d828ec3ef608870b238571c2c4e1ca7057387f9c16f61f0704c38289c3a4e14e704239889c3dee5a270e5e9389c2f66642b05b182b8ce38e1fb6a713c759465aa78430f2987cdc2c266a26ad13c5df4ea8d6a27853282e12944f1d65056191672a44f2c4b1bc55889e16ba48c705129a09c3fba08e91bfc87e64166e0c1904dc9471c3e6d682785ae8734c15a6179d0e5e8530cc38e17b30fd98278cff0e14d338e387edc12da153105c985cb43e5a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f4f0f17875e4144a7c5f0e5382a9c8f3e37530eed85f6c175e16a90b9d853ec398e1fa7063387d9c11f609b904a2831642f460ba30a698c7a429d2080305a1825f417860b630f4087f0414421dc3058c87d443c0a1e910ffa853d413da473f0ac587aac39b61edb0f1c8e1c43ce62ef2a39fc56ac3f5634a8ad9fcd9943e9e3bbaa59fc5c64efbe0a611e049e0fcf7be453f17a1876e43c5e38bb0a9182e8a8a7f1d5d3b1f998fc13ba15dd0fab825dc393e284f0fd6824a4147e088d2a685d8fe2d2e092913a7598fe847e16170feb8283c191e284f0494875143f5a591ea11fdd37cd87e1e97206f5b0fe12523bbb060f875143f5a651f2a685e0fe3aae0a77054785c7c2abe0c7f0ebf822bc3b7209290ea287eb4aa3d77df856991f7ccfbf0bb3206f51f7ee7be7bdf8acf85abc509e1db9278f5cf7ec7be1e972a0f58f7ebbbe1db90f179507abbbf08f10e699077c2c1209c50ae287714116e0c0f0ff78227c509e09290bb08b55a83bf5edf0e4f9507abdbf72df0feb8283c191e284f0e87824a43a8a1fad0bb082234c31172dfba6f9347c3c8a0c1f0f8f878bc125217612c4f5d37e100208f1064085b44296e284f0edb824a43f5a176104469392281bf0c010a788759415a61d79268f85db439da16ed0f768755c2eae0a770f3b82a3c2e3e155f063f875fc396616793e4f9967c139e36653b2f9657e56d214d304699d67c394e37530eed821a418ce1d41117482e8aecbf0c013e2f8729c6ea61ddb06138319c3ece0ba318f482884104209ccbe2fce4443bb60b67202f820ec2cce17a305d188e8411ce1ce70bed828ec16f616fb218f5017e16ba0afb0a738316411a63a6113248280c10a5479f86008729c6ea61ddb0b9d853ec18ce1f67062c82e8c63d21f390fe087d42eb3f2b8710f88e7c2cb3f1e45314f87b9413ca1db9045793944187e088d0bb099a7afd3f173b0e5d8776c3c761ca704b38f102cd3f1fad30ec9ea7e66c65a9f9dbf8d45c2aba095d294fc2a2c6589629f849485d84893d7c9f8aed858ec3bb61e3b063387d9c134e3248a24fda27c115e589f8fd68daf2d13f4e51061f87eb4dddd509f8b9d822ec3bb6083b0e538539c74c14f1f8e69830cc3dae093f0446824a42ec21fad29d452c7e180214f10408830443ea1431f85ae8d99414b234911ed45347e3aca16791ddd5547ec392651fb7779f87a8a3f08e50e728b9eab23f618904468743a923f1d65043c8e69aa23f0ba319d08797c71757e1f8f8694ff2bc3f6eef3ba887c34161a53fcab0fc551c29aa17db05235e87e7812541ead0fc557412ba17ed10045c87e16b60952a90fc56ec664d621f8aed858ec3bb61e3b04a38269c5a11741fa1f787342a83f5fef3c0f9d7bc664d781f8add82eec3f761ddb041d878ec18ce16a70af38c852bfdf1fdb1cdc8f1429fdf14f121f78b5ec39a214d10eed852443f224222a5f7c30042f6a2d8905d08a00287df173b045d8776c107615db12dd5d7be2e761cbb0eed878ec2bb60ae704b38c404e14971ef86008a68429e161ef860082d74152a169505da5bbbe111a7890a777c548ccade68ef0f2889bcc180e0a070f038776c2fb61e3b06338231c2f8e2f19053a826d43c1974ef840082584456564ef8f5c876e42b7246b2ac77c7b0c9add68ef8f2889bcc180e0a070eed85f6c2e761dbb18795bdbe39a60c8b04c582a2c2b160a6b048d8226c2ab61cdb04a98794c2ec614e304999bfa439e61e5ca6b7c2a4417b2268d0e68595be3aca08151880883642971696f95ad8562c3d963ce12ed79f6ba82df0967373b878ec2ca230c0a737da8bcee5e0a6122d79c2bc3aba0ad30bd982b9c2dce1ee704f38776c2fb6083b051d8cbcc2ff60a070fed82fec57463c0904ac952bccda657af0aee87d74295e15cf3239876e412524328abd7df2bc3aba2f4325d782f7412524868a5d7c20043aba6daf048085374995d7dafa6ce8e36abb5f38cb28aa5b6bec8e641a92e418f38444b23b56a2d7c300415a60bc1385785ecc59860ae70f738776c10761d7b0fed8750418a208d10548875e43ad17aaf85ff8793c2dfe09af0417876e4125264733ba85f2be2f9e154f04fb9785a995f66832a5c9aa22a95f08010eae85254119e64731b585a2be3b7215b938b15c2be3f06158f0faf82bfc3b9e1eff05a2824a4c4cd772f860082d7415a661773c7a932ec6202173b0f9d822ec39761e4304a18550c3a86083d0f1e87bfc3bb617db041d878ec2b760c070ae387fec158e17a704b399b4c442a1e6f0bc198e3c3c1a1eb50fea9229439e96a2f85ae82b4c3f4609630eb185acc189e1edf0e7f830f4127a1fcf0bff82d14c79e5bcf0f61940bc3a6a6ccea817c30042bb61fdb265d8776c10760bc10b9d875ec2ff61dfb3a7a87da2b79f1eaf3167876e42fb61f3b36e758f3e839e1eaf0edc9373cdb9f7ccf3c7a5373e2e761ddb0fbd8221cb1b61d6f051292d6c18021d8505c285e842a3141cf8a7882a4447462ba30f61859443ca21ffb0eb78808c2fb615b904c487cecf99e2d70b167c2dec3e0e474ebe67c298412526de8b667c3004152258cf3c7a82344154278cf85e087502b19f173b0f9d822ec39761ddb0bed820ec3c7609fb0ffd85e9c12ce2a330bc18f4ca8e9f0c0105b485da410422f72a5a7de93c3f460c4f0f6f873fc2ffe092936a7c5d1410021cd32ceb875843cc2168106458262c2f160a8b0ac587e2c2ab61cdb0acd8254c3ca61ce304718fb8c3c260932bd27c2b4ce51e744f063a9051c2f66150f0ec78293c129e617705309d8dae89f0b5d05699fa3cc2ee31010b9e8790c12861d430f7f9e3d49976173b0f9d8776c2fb615bb06038571c3ff60ac73369879bcc71e1e0d049498a3ac71f0c010a788594418a209890ea085624392217d90e7a872bc2eaa09b90f9f828942a8a0ae32acd8254afd1f0a61049491a3c3f061f5f057f958dc3dfd468fa0a38543c3b1e0a4f2b1b8253ae51f0b290ac79051ac51f0ad322479051c2f66150f0ec78293c129e470f30bb5123e16ba) (ReplayFast.packedGroup 6 0x1db9272463c8611e21cd3559087db411da155706478257c3f7e083f0f2e822341136934124486ac863aba1cd35c90827742bba16330fab8535c3aee1d8f0e4f8237c295e0a3f0446b34842ec2c740e690ccd8d230215cf0edcb548661ae3c930b4c8532c13520b8b259493dc372430801047887595ec4215e10ef085f8418120c170f0b87a5c172e08570b8b822355e82d5810b628745c3b720a250f5491cf416b1f621d1108217c176e161f0fcf8743c3a5e0b0f0f0f8315d7b828a210586aa8863e1a647370a062887d2821fdf71108733c3b727750f110f2f043ac9a221ea1082714132e1cb706078583c3fde081f0b17bbd053e8217190edc884eba84380210400be084141e0c1f0446a7503f043a8210f8a85e5c136e150f6ba06a0861002088d0bb0875843cc2cd410b4082ca4122e0c3773a06008610021d5d7de082ca42e521f29048b830dc141e090f0efb822358f82a7410edc87c638f83162b5f60824abf78308010eaebcf04112a149504469d8a3978309830b62ae103e783088d1a3f9ea7ba78316c5502064f062d8a3596f1e0c7595230216cf05a7853146b2dbdc1c8c085d84399d9dc18400823c5f3820881064085b4410120977047b85bdc2a16174542e0cc21475a5f9c18e69b3b0410661ed705ff8542c2e8a3e930aad82d6c3eb60a8b0ac587e2c15961c9b0e658f48b7d830a8b0ac582b2c11b61c9b113f73b0611e2e6c1050487d5c17ae150b12f279b061002a541516082a0416520917061b8283c121e098f0f27877dc2a16174548c0827dc3b724dc8d160c20043abaccc1044a852543bbe14b50a8585d1451c5ccc18eae8734d918208430b218535c3aee1d8f0e4f8237c2dfe14af0ba2a46042b9e1db922de7230701821ef70bcf82f7c2fae094f47a0951fd818391810417603062a16174518428d38c62259f41c8c085d3bde8391813cff6bd062ec2cf41c8c08745b1e83918119797dd062ec2b741c8c0858dbae8317614ba0e4604119de7418487a9d07230209f6e3a0c535c3aee1d8f0e4f8237d230215cef5a0c89fc10be0bb705878787c18aed341c8c08733b26830801063b8323c12be3acf044d875843cc228a8cea0c75843cc2168166a0c322c13160a8b0ac58226c3d961cdb113f6950612be0c77064787efc12fe3acf1e06820fbd283f0417f206a5063c76163b1b326250610021d5d0a4a8257c6d6191418b338c853c2830b0d044687c34df967896ff20c200466c624930bb887dc584821db1056585a04151616c1044d852d4145a095ce320c2d743fc61669162487d4bb48308e50e7285b9413ca38711fd48236c15b60a8b0fc585d2d448315cb6120c5dc5d0821f70fe20c5d042d01bc418f52a11042e961f4b046582a2c3d16158b0a8d879ac393649670ef269106144a7ae6e220c7a947f518441852282ec42ee1b84185369cdfc6722cd80f420c200411e231bb14ed87823e083174b0465b41061516158b056598d4340830a6d39bf7010611921564c020c5e34d545ff8185868cc9b7f033cc905d68262c7f52158b047287b2ccea1f7819dc78da9b6f030a6d27ff75e063d265436cbc0cbe4416b9e7819211a9e0629e21d650569bce0417ca1e650b3285ecc131215e30b6189c23e70314f10eb282b4c2e2a08a50a5282624547217b2fec0c300416ba0c59052c87fa42fd23470e6c0f8604f7fd8d818a698234c140633f0eac0c200411e217010f80857843bc20be10bf087f8414120b970fab858042a0216f10af8b06052303158d20a3786062f1a5e73394b706063a2eba810ad6a3a0410aea6810edcb32042e2dce818f619240b1d0315ed0eca855d5ad0315eb0f45853ac2d69a681842b85e348d4a1d453aba6ea0614aee4810f56829b43cae1d455e409a345690208570546935d3c50308db0e6d82a2c2b16099b3ea46f20613ca1db90b8bad20410aecc818f6182a442f1a5002da40c7574648a21451ed37920618020b5d27ff87c0c12061cbd0e5382a9c2d4e09a70eed85f6c10761e3b0e9d85cec2ff60b8706238731c184e0c6705038771c177614c70f73858ed1c021675053aa2c042b721db9044b85c5c4846158d14208853411a2378d04289e33b1603c301046d8736c1516158b04cd87eb53001c3019c3887eb42b1a33271211875149c920831628085575e20209ed16398578c46f21f5505e6714063aba089b0e4d82a2c2b16169b04959b52415322efd0bee7c40639a6155d04ae85fb4163a09330506824343e3a1cd50f2882ad46b4e08970e748be531c0308570546ba0043f5a1cd362008e1c578021da3227282d0c3d8614f30b8b824cc2a4a233b0a55872ac3d16158b0a7582dac2d6a0a550ea29b52378031cd305e18b1cc2a46c8010fd98225c2aba0933060e82e94123622fb0b1c7100611b61cdb05458562c133698018ea29f523d0031db92a6985c5b90031d5d044d8726ca2920a8b0ac585d7414560aab0495873acda9277ff0b5a53ffe2b1a737ebbffc2ef42eca0c45182d85262f7ff366525ff8528cb3fd4bff8600892845092232904d187d9caafe1ddb05738f6643cd22c190ea0517fe2ec217cebcffc5d842e9d59ff860082d7415a66cff2dbf8776c394e232904738739c2fb60a3b05bd8289c10ce16fb052c89f1c12fa1dc304748578c2ee60821051082f32d9ff0c0105698ada42d8608d311948729c154e16a70eed85f6c107614fb1e348771c298e1ee7062c821843b420a750bd985fcc3a195b7f8fb39b5fc2bc614d2b9bfdf27ce2fd537f8600857046f05437f85ae859f43cfa2968b6bfc2d7429f61fa71934555fe16ba23a10e5e8739c10060a3b0b7d83162e2ff0c010a7882b4cdf7e5fbf248f827142f8a08250f4b852dc141e0c1f0f8f8727c2b3e647f0f0f971fc3e9e36652caf571fe3a8a0929263fc7eb42ec2787eaa3fc7eb4f0fd647f8f6182a4450e5787f8eae82234ddde347f04f28d38c76fe17dd05ca89e4abf7f67df05695befe15a64b3f33ef8300416ba1cd3056996cfc81be09c50a5b8283c3e3e1c9f0acf87ccc1566))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xded184788757439a6c0d10a6b8237c3eba1cdd04e982f4c2dfe150b0ba28cd8c79263517186b87d2c119614cb0e6582a2c3d16158b05c587e2c1596086b0f2d85eac3ad6151b0e4d82bac3eb6155d04ae82ad42d6a1e5304a9830b43c9a0a937468828fc183ae1810624afe442b9de8d18400823c43fda179548c0878242d0215cf0f588272580a1c0d1fca8a7d442e8a32f30beba46033ea3bb9119b18f24c6a2e08cb05458562c1596169b046d8726cb53e155d1a1f8563413dacb516d289675c2fadcb518600853c43aca171975a0b8604ed2e08110608828442c2209810bc0874242e1208d1272887f94142a09153aab87c5b2aa3f95174a88245c29ae56370beb7e546121e08df2b1b82f7b32a3174531337a54610021d5d04a2af9442e521f2904c78240429bab7910e87a05478f821c9953a06f94794a2bb9119b18f24c6a2e08cb05458562c1596169b046d8726cb53e343f6d2885c65ef22eb40ed28ea944b3ae158d47c86a946c4ce1d3ee528c20043aba1cd30fae8737417a616ff0a858cb54589a8f1119b18794c12a63c931a8b96bc415c61f4b0545825743d16086b0f2d894c42f561d6b055a85ad4185a0a9348c08573d99c21f650a72afe442f2a16810ad8b014629420b050bbc872637f230801052a8c3543d821c990a82873e31f23ce813d577de462f1afb90dbc8c59d42f1afb9173c8c27dcd512aaa10edc877dbf7235e7330156ee4611cab390edc8c20043aba09010a6e827dc2fee15b935446ce463c16090b0e728279571c1a3918629a1445fb218391ec48a3643fb23971162c88243c11be0a5f56c8f6244128a8d919a5c8a6e43ee23de10aae824c4129a41f0e2c8e5a441306819174c8825142a629f10f4c8e86442e7e15cf051f875143b2a15ed0fb89e68440b1a191f348b1a43832314911264606463aba09456548857742e7e15cf0a9887dc42e960a8b0645baa4599c19691c8c0bea43cd231d454a4882b3b8d23f2916c4887dc3f52382916548adb842b9eea918edcbdd84295dca9184a2ae245e5230acf0b879dd443b7209e505978cd8d2f418291ee4882b3c3a8a9f10ee48fb2452922b890f648c757439a608430521adb84147e09e51f15652462dca1d4504fb8733c68fe3b7f1de56e246511ed8918ba58232c1516158b046d8726c70e23d92d848c23c42e961f4b054587a2c15961feb050d87824189a59d0cf88c5f7c2e7e0acf0b879e1fb1e23155d19b196bc36e2309a754a08f3eb2e230c010a78875942c8208110608828442c2209170a6b826042f021d090b848595d922209830b62825143aca34b914dc8ef2daa220c570f8b85e34ed2e08d10ff2828548aadd5119de58557418ae09ed0bc6939430a230c010b26a78442c8209170a6bb444592230b170ea29e1fc2b1a722ce888c7594130616c540888d65dfc2181118b729385bfc23095704a2ba503bc23da4174a06784618020b5d60f082a542d2a1e9504ca8243c11be0b81051e854f5c42209830a6787514eea2787f0edc856e410be158d0a9785ebc7cc66aa2f108e7044299e1d453ba89e1fc3b7227b30a97670463aca16c54df0854bc128ab810fa08c2b4c2f660a1d22bb650463ece14e75208c776c10760ae70b339735b70230ad3270bba50589421e5f0bc6829b46742511f0bd182b0d0fc21ddb0ebd853ec3ece14d3046987f8c17e60b93047485ecc11de0a250fcc9eb9c2f5e17393eeb9359b0fc30ad30b1382b9c773217b2cdf0c75644f66cd411a3f825149c2e080104788734d43c21e5f053696bc42aba095d2d0f8ed243fda32c533f08ba443c120a8b0f7985bcc2b1a16cb04e585d2ca23e1e8b05c58901c2ee2152305a585aac3e5617b10bd7859643e420938d0f0cedfc7f09c1e1e4d08251591c21e0b04858239439ca09e56b709147d2302b6e1b6248573badc308f10eae8260d71c21cdd0ae7b33841916168b04c582a2c3d16158b0ba5823acd8f21f6b05f587b2c3ee21771055a828c43c120ac904d88532456121dd4e670c200461ae1699054c9cea429960b8b057582ad42d6a14a139486e38639a609331fd48236c15163516e470ccd8d2ac2d7617bb0b4d0501c209830ae78d1fcb53d80e1c8c08573dd282e3c12d788901c2aba095d294f85d2beec3178d6ab0b3a03aec31d656250859d42f1ad5610ae78553dd28216cf56b0a5e046a2e3c930b5382a2c3e9608cb041d87a2c2b160bbb0a8d8726c48464967330b85f94f22dad618eb29fbc4122a17e505129e45baac3098370c0655863aba1cd30b8cab185894216750bc6ac9852f023c930e5382a9c2d4e1f4b04658532c3bb617db041d87a2c2b160b8b0b9d8281c17761dfb0eb58546c39360aeb1211825642aba16b565308210c2c861f5d04e9852bc14aa0c1d0edc898ab94c3775117a19605ccda5b2618eb2987243b722f430a57ba5042e5e7ef10a9187944122a17e53e216b1872f42cc81051f85635b0c261c93c0f856e44846166f3f4f8548c3ca29ea0ec30e5e0479260aa70b538232c299617db041d8562c17161dc70a638726c15d60a7504ae82ad42d6a0b1d0e6a85e54141a4b290a91856e42cdd97a1bc3f9dd442b1a15b962d0a5e0479261ca7055385a9c119614cb0eed85f6c1076158b05c58731c3b8e14c70e4d82bac2aba095d055a85ad413da0b1d0e6a856554b421faf053a879442c19a5a18f618fdcb8b43ce810fd787944f03e7e9f121182344292268aee4d0c20043aba17290f948263d4e8217190ea2986243b721df75550b1f0439319ea1846885244d0c675a2e750c29b458a627891d308908c3ece08e70a738776c2fb6083b057387f9c17ce1f8753c06aa8799021d0ee550c757439a6c4a10eee82f7410660c330f6b8575c11ee1cf705278567c13be16af049f822354942e4a10ea2876e466c6d520f250e46042f9da4a1c8c0917fb894309457450612863ac21e610b406e2876f020b1eec50c23c41812d580f450c200411e28f2104408320415a216d1050b820dc296e1eb704bb876dc126e088d7ba0a46042c6e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8fb05038321c3fb61d070b5391b4bc493173b0f9d822ec3bb617db041d8571c158e17a70a8685bd4164609c305c16d1263aca0b5d0b62b7e242d0617030e5e8729c2d4e09a70eed820ec3c76173b05dd858ec6cca81f10fff82514c3b233632d4f878fc2d1a3226efc4c7ffd1712160b297182b9c3dce2fd30eed820ec29f61fdb0b538d99418b2fd811ee3881c412de15ef04a2a9104155d8b8984a2b7623e7131d65056987f8d8c821f530fcc8264c3d0a2ec0fec4c296455760c58eec4c7ffd0722de11045f876fc14da3391284f8d9949c2e3363056987ffd1e225af104f6825744a62c6890b46878fcb43e2e911962853cc1516174b0fb88901c10621e310af78fe4c17262f290a5a8234c2f66159504738578cdca20bccf344c2b2c11b6343ee344edc444f123326fd44c93c50212a2896944bca25f9121f5f0f6fa7823e5131f830e7fa7823a51309c50a4f8267d8811a2898f0782e3c2c9ec408fe44fb224141e158f0627b2fc3d9131d6505ae82b4cac6efb095f84a78243e7a1e6304b187acc13661dd7057b85ffc111609830b6287d4c3ece14e70eed820ec2bb615bb045d8d9950113158d19937fc262f1a3226df84c759416ba0ad3059e8790c128615b30ed98735c16ee1eff04458260c1346158d3ab97ec263aca0b5d0569bd4253c1209430ad9876cc39ae0b770f1e8773c3dfe1d453c3f9dd441116163f0ac6856e43b721e6f0e57879458211f5098eb282d7415a61eb304d98775c15ee093d0fe785ffc3a8a787f3ba88222c2a7e158d0adc876e43ade1eaf0f288548d82133e633ace604262d1e1f1f043f855fd97e19e098a7882b4d881209c50be287f14104a1597055b8283c3c1e0c1f050f87c7c393e56370bcfb0824130697810fa782a9ceea217db0adc8281ccda60baee104c75941116d409042285b143e9e787f3ba88787c2b1a1db9323f878bba813ad910a8f82515bc22b8a0e204f2fc41652160f0a8785a3c3d1e1d8f56c887c3d0222d008f804c2b4c14da3ca0e804c7595c5e2995104478253c14da088b04a28cd8c40e65a9f058782a35cfe215f704c185b152822a7f0f3f8d93bceea1a7f199d08234c174617a317648548c3d861ff7522082fdb97e31d6542f885db416ae167706478257c3abe1fbf1d678226c39360a8b0ac58322c2d3608cb0e758edfc5926083f0ea285d143d9ef5b10bbf617c629e20ad37078873b415da1eed0bab879dc151e171f0aaf82d7c18fe8cf1059fbfbc503e316e55dc87fbc63aca158d717887afd32a21f7f79788222c139e1d453c3f9dd443b7215b9061f822bc14de4e510f61898cc3ca21f0304819d0dc398df2f18eb287dfc1116098369e078bc610021d5d6878a23c42d6a0ab50ac587b5413aa098b04cd8f37b19e3080141c8b62442dca3de149b885ad4156ab5b1042a85a6c2d020a8b04508226c43261d70c478c7b2c39361cdb3ea8743c611d6d0410e75783c610021d5d6db887c54112a14950bcb826dc3fde175f1b58852d411d60aeb054582e2c11b614cb1c388924c2b1a2e312a0f76dc61802e67104a0830dc396e1d770ac087e04128aa370c9b8c262c52026750d1b8e0e443f6ebb9119b1881ccb53e0bb70bc6ae5c42e32cce10edc856e42a6e0b370f6182a442a461e512fd9984cb72e31e370eae8734d7722e94119b1821dc6a2e3c9305458232c29961ccb0f2d8562c17161f8b0e4d82bac3eb6095d055aad9c5c7a21ef6db38c7594111625c949e0799c611e21cd34a988265c181e081f044f87bc43be215d30be9af1c42dca09e548c0a09c324e317710e5085d2c15160c4ac138c5d3cd8a2cce0de38e71c43a8a9f40ce38ee6c42c3ef871064582a2c2e9608eb048d8226c3ee2155d060e825342d69f871e9d887dc53f62174f0bc6875946a2e2c93667082a2d2f621db90b4daeec42c5e0b9f0f6182a4411165002cfd8c75946a2e0a8b0b4d8b24d2f62bbb17ad882e7b2f6314eb0e7587a2c2b16151b0e4d88ccb7763b5b10e7582bac2b160b8b0e4d85d6c2aba154d04a974ec62e961f4b04658532c15161e8b0ac582e2c2d36151b0e4d82bac2abab5b1060e7d6c61116d560dad8c20043aba16b5055a821543f2a16810aea85f7373631d657f9882e7c11169f410eaea7cc46a2ecce10545876e42b720a2b0f7587fac2d36162f0ed78edfc12ba3bcb048f821356562175d05ca85ad415d60b8b0a6585dc43ee2a0b15a58a11042c5a65310516876c43bd22754d958c75743ffe17dd1161853ac15d61e8b05c5857ac3f3614cb0fa185dc43ee2a0b14458ad2c63a3ecea14bc08729c154e16a70eed85f6c10760b870ef38205c17761ee773c0622c61002162d0b8e994c410ea17952f50682c63aca14c5120385dbbfe6391810ba7a5cc53e630c8b0b45a74c45f4e0a8b0f458226c2e3658f0cb98c75746a2e30d7054585a6c3cb63b7f04aeaf4c42eba2e85057582e2c2996175b0bb88794c12a6162d0ede82a4c3a0a1c98de98c7574551a17dcce98c75741916178b054587e2c11d6159b17428865b2a631d650eae8734d73a2160b040a858542a2a0b15044582c2c3e163101166182b9c3dce15e70eed820ec3c7614fb0fed85a9c3f76094519b1b10c42bba14d7046f8737417a616ff5618828fc11e23c931a8b8c35c29960a8b196aa3c44b5e20b8b0565821ac3cb61e5304a987fb412ba0aeb0f0482ad42d6a089d746882a4b5863178d19138d9942b9e41a90edc856e4295effd10b37710c610021d5d19b1bb745dfa2091704878240429ba1d0f0bc68c89c6cca09f76dc89aa243b721df77fe8c7b0c15222583042897ecbdfa31d5d0e69ba505f2a23c931a8b8232c29961ccb05458562c17161f8b05658796c11b61c9b057587d6c12ba343f0ac682ad5fba2e3d18f299390c39fa1cf305497f7462fae1d3f25a7939bb3ba3178d35397b7462ceac7c16460820043aba17290f948245c121e1c9904fba7704c0563232dce8c20043abaa3914aa8b7b442e521f29048b8243c131e09010a6e8793c2e8a81510e87b8605cf21) (ReplayFast.packedGroup 6 0xa418e50cc2004180214f10620857842d120a17048b8265c2f2e14d777f4adaa3b83308010478a906415a216d10ae887fc4296e09774af4b86043b6da4198400b2064182e0c370e5b826dc3aee8ee94250a5ba39033afe90530a7825603308f1060487a5dab01e01984008755c14ee0a8f0b8f8557c18fefc8977f4e3ba50941afe9840087575bbd2f3e904ee857743eae1c9f7944875843cc2168170c08322c147e0a8b0af68765413d62058f9f4f4fa43d2e9180e9f4f8fa4138a9180f1f4c20051dd2918105078307d0942fc88eef4c200411e216d10ae887fc4296e09774af4b47a43b6d95e98af687654cd92174d1c388fd841835b9e98a7d82bec2df61ddb041d828ec394e16670e739e343a3d30a8d656482964151acac91ba3a50459dd22a10ef74c2bec29ce2a11052cb3ba71b020b5cc774c262c70fe9370db74c2ebc180e66d2cb74c7eb5c991e6e98eb287ffc2cf20c7905e77eba63ffe0a59062cbf6047b8e15ef04a2a910412ddf2e98600853ec128e3087052c831643f6a17b504d38288410c23b90ce74c2b4c2b6a09470ea382d1de9d31ddb041d828ec15ce16670e738aa1b89d361ef04a38551c3a8e0b470ba38776c2fb6083b051d878ec3d761f7b044382d9c15ce16bb05bd87c1c3f0e16670e7387bec17462a11052c823a415a6cb690bd982fcc18162229046987d4c2cda0bf90bfc82e147a321670e5b4c53c43aca0ad30a9987c943bc67f870a69859b43cda08530b4287a14ee8e3e270b8a6b5a649e2cd69e814b5aa31ad31d454cd47d5a63a8ab9a8dab4c5a343c7dd5698eb287ffc3f1e088b04a7715a62b5aa26939a87e5a63e1a5bdcdcb4c75943ffe16790a7f7a5a63aca1fff0b3c857fb12d31f750fda7c5a616ba0b030541872f322d30c8d0f1f785a63aca1d5d0e6987ffd73521fa306318575c39ee0a4f0acf8277c3afe0aff04ffaa9a534d20bff0445b69a43f5aa2693784769a63d1ae428cd34c21b465aa3e92d534f49a43d060bff04368cb543ca5d2698fd6a89a466c6cce0d134c2c343e1a088d207a7f1a6180289a966348f0249fde22413a0f731a616ba15db05ed8776c2fb6173b055d8251c184e09bb0f13abb2411c20ae14834872f417c615550ba9856d4115a25e8c834c53c4106a15930ada85d4c299a0aad0a5687f2414e1efa98eb287ee4781296a8c7d4dd07c78120ae10aed87f6c3bb6083b0b9d875ec2ff61dfb04688c2cc7051eba98be6a11042e9608cb05458562c15961c9b51d478ea6c43ef4a8d1d4c23c478120ae104708576c17b61ddb0bed85cec13761e7b0468879c4292271ef0464830a43c120b1d0ff68797373531d350fd69787b33531d350fd6951fdfd527750c4d4c729c134e1ddb0f1d858ec78122d7ad0d4ca8c4644dc1a98548bcb2303530b0d32397faa6161a87c8df54fdaa42b1a6472cf54c569482a1eea98eb28531411a635070a697daa63e1ab6a98fd6b99c3ad531f8d52e465aa648461cd10a688300429e21f110a488dd043a819aa98eae8734c12261d13049985d8c2fb9b2a9e69485a6c1336159b05458562c3f16174b0f6585e2d26519ca98eae9719c39a5aca98e69855745622095cfa54c2c345af643ef0eed9487bc95308830f518728c2d46150310456e2a6c8e61dcf3007662a63bb61ca74bc06a2a62b760bbb0fdd8776c10761e3b063385a9c5f95a0a984728739470e227c91fd485a64f85a0a98f794c2d742b7617bb3c0f8776c147617fb063382fec3b46152304fe8556455060a7d16d466ca63b5a205af594c2b9c3dce1ddb041d8319c2d4e9781157d64ca6135ac240f194c548c3ca275a30a4882343fa5341b10f046f4a611e20a252a0b828c439921e08e694c757439a6594704a98794c3a2609130bee85d8c126608db0e6d82b6c1516158b0fc585d2c1316a240f894c7b0c4c65b129bc0f8548c3ca22423046897a8c29226862ff14c5e343a1dbe298475873ac1516158b0e4dbb0a39c530a8b0ac58226c3d961cdb1a1f658a63aba347f66a08edfc2aba095d196282a2c11d6257ef514c28645421aa298400875743e2a08950a4a85e5c136e150f060f8257c2abe175f0faf85b7c3dbeac28f614c7c35cd11ac29fc148777d6f92c4290f41b90a3a8531d650b3cb9f23c8531d650b3ca972388531d650b3ca9f23f0531d650a85859e5ef92b029058685e343f3e2415045a6c0a74f92d02995c08729c2d4e09a70eed820ec3c76173b05dd858ec78128088d7e4c7974125a081d37f47df272f92b7c9858687e35f51197c9d2e4a9f23cf93a3c90eb269f27c992088d551061f263e1a6472fde4c23c439a61cf10b1882fb43ee21e5d046585a743de6158b0f35858943bc9a3c9cae4820542c2a1515058a8c40459861ee70af3820ec3c761fdb0fdd8f025fe1195c99dc7a9b245d4da5c9aff79e87b8b931d5d0e698322c1316178b05458562c3f16155b0e6d8566c12a61e530a7187d8cc50da1c98a7185f73839316312152607262c620bed0fb89df442e999ec9843685e7bdd93086d0fbf6bb2662c22d8925f785a9c69f614d0eb64c759414f216c53f7869b263aca16791dc78f023f59309471f4c8b823b5931ddb041d8729c2cce2988e564c53ed48220afaf964c7b0c17b2205310a964b262bb660250eed8288c18ce0ba2fe64c548c157227b905d1673276b6257510b4d85a044d7e0a8b0b15855ac1136207ef264c75943ffefa890aff85b5c3eee178f0fc782a7c2d3e1cdf056f859fc3cfe08ff0a7f958dc3bfedf490f5c831e4eea20bceefa4c75943ffeb44905e787514f0fe373f3ba8856e43b7283916f08aee443c7e096f0557822fc3b7e33630b468794415223c9304658532c2b160b8b0e4d82bac2aba095d0b5a82ad413da0b1d0aca873555c92173b0f9d822ec2976e2490eed85f6c10760a3b0aed856ec2cf61f7b06038729c16ce0ae70ff387fec158e0be70b438749c29ce0847121194b8de01217e523496b9263aca08d1058a87f94142a091512119359c2b761dbb05dd8776c2fb6083b0bfd8731c18ce)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb0d0446b55e63e1ab8a8cabcfd9654d0208570edca69e42e2df9798eb28757439a68e7904ee828cc29ae1d770e4f8573c2b5a167940dcb79e4147e178d7944bdaa54731de798b3a857b4111a1d956b40881631cf3d7b90f5c8279415caea790f67856b522b20b0d0446ae9e63e1a1761554c669e62f1a54d2f53cc20043aba15ad4e3c82254292a179704db8307c119e80890530872d51282be2969dc671e79f721db90bb0820043aba88790b9487ca4122e0c370507877dc3932242304958562c3936158d1de59ecf43a1d8879e0dcbbee42b1a64734774aa9656b62169b04cd82a2c2b16089b0f6592d43df73088d0ecab65639f731f4f058b878dc13ee9bb8ebdcf2ee4119e1f4f058b878dc3d9e09f70ad6893c5377381b970a0a33c35773ff090e6772ee6175ae3b948acacee63e1ad3b98586a4ee6111aa398f1dcc93c410021d5d5cdcb26e42e521f29048b830dc141e81b90a4c858ac12560a8b0ac582b2c11b61c9b1c38875158ad1b9b98bcb826dc183e80890530aa8a39373176104009bbbd8372158d554ca3ba554b29cc8e0dcc7c346e7d81b98530a0223fd731d650b3ca7ae3bd731e453bfa67ae629e21d650569b49643d5af5390bb6873b415da1eed0eab85d5c14ee1e77054785c7c2abe0c7f0ebfab2e4108a16c504e785d85c032e2b9bc3fa8ae6161ac2b98f86a8e630573080106008735413aa160d280e85a035973179d700c82c343e1a088d51cc830fc9ca209cf4964822bc6cca923904b6b2ce536722a11052ca42e5e173fd815b9c826e414dd90b986008729c154e1ddb0bed8311c398e1dc7469c853d411220b510ea0878d42c19b739fec08f71c14de09450b77828943d4a3fa963ac9147ca38d9b3985ae853edb5920afae59cc2d746a2acd390f9d822ec397617db041d878ec16f60afb04b382965fb1234911ed485e8b9a7378a50600634e6cd260c00fa9cf4364161a088d0f86a2a653272f1390af08305c3d2ed459042b664e615a20a170a5b9507d2302e458f89cc53c43aca0ad30bcea60e4c8e6aa99300785b14138a17c50fe2820942b2e0ab705078307c3e3e1c9f0f0f991fd25921e2f1b32b60e4175e09b904a28d2e453723c8b5c1ca48e412da17cd461c648e6124e15270e9382c9c3bb617db041d828ec394e0b7b0b3385bed3d318c39fde4b50e4738e0acaea1cc23c45e721e090465876950873158b0f359dfd3707339c70645760e63ca2fcc8cc1cc29843e6a17355fecb00e5c0720c1f0f8f8727ddfb1e039aa0fba764e459c03984db859dc3aeeefd8dfecc2714132e1cb72a0f7bf679fb21719634c73f672fb2a7d9048b830dc141eb258cbecc7d3c162e9a98d3ecc23c43aca179d0b628eded93b2e9d948c082edc438e94110b33820ed8eb21d2706458262c3b16153104a2825b41516158b05c585f342e960c1b0f658206c5de20b710ba68233417da0b630f049fe1c3d620b930f9b7a766963e7697062b7276629e20ad30bce85f143f8a08250acb82adc3c3ec759323f8322c2d161d8b0bc5878bc15161e8b05c587e2c1836179b040d8566d55b21ca70eed8249c12da17cd1778acb6355b339115a6c8776c1372b6e8d96cc7574394e1ddb0a7d8319c3ece2a1105d1853a41786ae9905b19fe1c2c261efd0b7185f7369b30b5d1c888776c180e66d305d7ba36415f6083b0b33a636663127172f46cca84414b23dc704a28289588821f6ee86ce7d64138a1e970a5b8283c183e1f1f0e4f8567dceb19f59c3ac82b44182e0c370e5b826dc2cee1d770e7bb9d671dd2a759cb74b1d6709420800c3acf6d6416ae15d7650c76d663aba918159acb0d643dba097754ac8573b66b30801047882c0414121ed7528c70d6722b2cd590b5b87fbc2dbe08cf552c85d8534b1cd598400823c5f2b208810b68857443fe208f74af4a74643b6df959ccacb2565ca31d959d52c85ad332b3084f04fbaa5662ec296e8e4acc757439a608630531830cd09319159863b8323c12be097f1d6787b3c11361c9b05458562c1916169b0e75ab163ecb315ed0eca855d413d615eb054587a2c11b6149b1c388ef2bb4b3387144786696610028a590eae6a96611d620991ef062966112a14950a5a6c967c3021d0ee92ce91642eda155705ab831dc2cee1f1f04bf856b598b293414f046b166e9deb5b0e62cc2c34111a1f0d041fb5166a83ee181722cc29855531a459fe4c82c34175a0c010a788759416ba0ad3044687c3587321ced057687bb42eae1e770b99830fc9ca292c951cc8273c2d8a36655cf48a84414b2d19967748534c11a61ca70553875f414061ddb0bed8319c2ace08fb0ee382e8c1426152315d88b61c16321da10b0668e662ec26472e1ccc53c43aca0b5d0569b1a642e3216c55cf4b3a642f8a08250acb82adc3e661e1f323fa4b246cca2a11052cb466429a6cee90ebe8729c3bb615670ebc8284ba3331f6704738539c3bb617db041d8729c16f616674f4cc9f1c863e17a2d74cc54c41199ce99b0078dd1c14c239116f748776c10760ae748a071a66e45aaa990530baa642ec29a998f1b9507bd53317610fa76aa66c8e61f4f5c5462a662bae1cf70acf875fc111a1f0d049fb86048bfeb8a8fe4cc757439a6fb190eee82f7410c60a63061987b5c2bae08f70e7b8567c3afe15ad424cf42642f9e45ff0ea294ea4697209e50edc8ef2c2d5ef761049f742661002ef190eb0879842d02e1810645afc66127e0a8b060d94383de33e181049f94384d1e20c1b050d85b9415161e8b064582b2c3e962f38fd8cc200411e21d6505d6b80659432f51904408320415a216d10ae887fc4296e09774af4876dd3a3216c56e0c674662c6e17612724876e599020936fa8cfa8654a320c170ebbb9467cc3296e8d28cc200411e21d654f0c85c043e021de105f085f843fc20c090f4b87d5c3a2e1761580ca3a054d020915042b876e500821716cf0ce5865dc331d5d0e69827742c661c9f0ae785d8547219619cf04b9866f3fe8ee9630cc20043ac21e610bb0827dc119e1680f50cc75942d8a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa775ba07c69629e21d650569aaa95924a176d0e7682bb43dda1d570bab879dc151e171f0aaf831fc3afe0b3f04e78260c2d8ab74563ac8262c2b1a158b79788736db4b21ebed552c53c43aca0ad304e285f143f8a08250f4b8565c156e0a0f060f87c7c393e159f0a8f87d3c130616c5529282c34111a1f0d0b9a8edece6fe1e1f0536991fc128ac7590eb0879853672d839058f878bc1916168b04c58762c54220a5905d7aab6415161e8b0ac582e2c29d216a904dc8729c149608ab05d5829ac1236089b04a585aac3c361ecb0e6d876ac10361ddb1c388213418ce17a305d182d0c1786ed250496879755f92625137f47b49611e241910f8e822743c721e09154487a94c32a14d8d292f1d641316158d0ac59cdfc39b60a6d1c38a23c4163dc925e3128260d2f0225c90be78745c119e174f0ae782c5c3d9e09f70e5385a9c134e1ddb041d878ec2e760bbb0b1dbfe058eb2cd4155dc7189611e21d650e69acf154f8a16c57de28305c186e1cb704db859dc3aee1fb74ae2822343e1a17350586b3a64176e0a6d6564a504410ee0a5963ac85aa41916168b04c58762c128a0a8b0f458562c1716174b05d58786c3d961cdb0ed58206c109aafc50f8e8227412661e090e92828c416e21cf905d8879e35f8b092d0a968584c176209710fa9879e416c61ef8d3e2c7b3d278a0b0d4bec7ef17b78a15e148c076f17230209970bcb82d5dfd8a088d0586ba763678b15d70e7bb9283278bcec541e285784182ecf40c1e2e57142e9e15cf058b878dc13eec7590ac6b3504399ea8a978027571639b6da58cae2f1714132e1cb748c071717fd8a9181061b875dc3f6ec75906458262d9a82158d05458562c176ed6c9044d87b2c39b6aec5043b7fb16122e14d763acb35042b1ae9d8d762ce1c4faa1cec58bcb826dd2e81f6c58eb2bab143b2e17970b5b8307c2abe16df0f6f8233c14f2e1414f047ab163acae2c505688285c296e0a776962c53ddd98a1636f162c7595598a1fa30aeb873dd798b159f0ebf85f3dd98b0a7948c06b3163acae4c5646282714132e171f46fc85d3bc98b1d650af08305c3d2e1d5704eb8745c2d8a0a7970a0ac063918b14f10eb282b4c49e2bd450bb6873b415da1eed0bab879dc151e0c7f05bf82cfc139e09830b62a5ba56e8b0b0d0446830fd25924e514d9c8d994115e2a11052cbc2e418021ca705538776c2fb61cc70ee3a0d143a820c51043085833068b17550448853d37a8b0c010a788759415a6179d4c2285f143f8a08250acb82adc141e1f1f0e4f8767c3e120ab30a8f87d3d2dd209830b6282c34111a737f0f0f829b4c8fe92c94d9cb60e4163e1e2f1b328251454220a5905d7b690429d216a904dcaf1043ede08191ee387504394e0aa705128c7ec168208910eed85f6c2e760c670ee38529c3ea20ba30bd182e743d221ff505a185365088a0c8b0ec582a2c17160a4b0ba582eac14d61dab111c82c43088b08010b40a0ae43b629270cc22e5ba5d08b0b0d044687c34c01d88458eb28757439a617197bc287b7413ba0a330fab825dc3aee1c9f063f873fc2cf2ee190bb0ae613ef0b08f145c285824138a1697045b872dc3fde171f0f4f8267cf3fe1d650b3cae615c1e18b85dec28755c14ee0a8f0aaf875fc2ec2c1b90ac6a4ee52dd1bd858400ba61415021617048b87f5c186e0a0f06478213c189e170f0bb0875942cf29e115cc2fdaa4161a088d5c547a6176772b1850f4b852dc2b3ea958d8c2ea01449e2158d0bb08200411e2fc85064085b44142e08f70a7b875149c921f7104f2876e42b7208cb0a65824dc3a6e158b05c58726c15d6095d055a82c7439aa9d1975948548c3ca2150d1b4c8571d2f0222111fa07f217990a15e10bcb82d5c2bae98053916732163aba1cd35c02b4c143bba08630b31820cc3dae0add0ea2875943deaf70504f2876e42b7233630b57855bdeec215230f28a7c14f03e7e9f1211b8ca42fcab128cf82e5e04792636990a6587354dee1f7058478b3385a4d20c8b0b458262c39ca0a8b0f458562c2e9608eb363c87dac3d960ab50eea8c6edfa51d3058400823c429e21d650569a5ba43e020a09052bb6284108a09150bf283054298a0ac50e4ba50142ceaec053468b2a856902eb290f2bb981455f6781f2a0f8319c14ce09670eed85f6c3c76167b04fd87f9c3ff61cbb6bc0b8ca42f6615591264b0644a6fe1d5104c49a76c6d85e60585698240c3e0697812c128729c154e16a70eed85f6c1076173b0ebd85fec102e0bbb0efd8cc9dc652d7810aac85ecca6fe16c31ad47b01613ca15b965508225dc652173b4c549fa7b280b0857355185c5ccdce1db91a148225b700b1fa304eba5ba3300b6eef04f2a58a3500b0ad1060b873dd52b1f005fbc08240d2f0260250e538fa35fe11c0058446b0ae3000b0b5d0569859356bf21fa30f318258c3d6609b304eb8775c29ee0af706278267c3dbe157f0e7f856b5dbf2c3f9058682235d2d2153f69fc85d843f9dd3f98eb28260c2d8a7d870fa970fe71dd2c758c1fcc776c107615db0add822ed0111edf98eb2ac3e43f9e8df9853cbd7e7c28296e8dafcffae4130697810e5385a9c134e1ddb041d878ec2e761cc705dd858ed5df209c50b4b8265c116e1cb70b8f87a7c2e9e15ad6f7cb0be52dd1def98eb2829842cf28088d77cc75943aba1cd3427c8777417ba0863053187f4c10661ed70aeb823dc39ee159f0ebf85f3c2b5aa2f905309d3bc191616797f84afc6345f3fcf9617cc2c3505f3088d43e47f3e739f21d650b3cb33e339f31d9528708f5842d69ccf9849f85e343a8ae4f90edcbdd842d5de4f9e9348239439ca64ecc27cf83e42eda1d57053b82a3c2abe0c7f04e7856b42ec2b0f9c43c85b9413caa0a8f07cc200411e2eb7904408320415a216d10ae882024142e14b704bb858dc2b5a95e90edb893c50ef20a617f8461de776f20b0d6abc6ede69c921db94d3c824dbd6f30801047887595f2f217010f80857843bc20be10bf087f8414120c170f4b87d5c3a2e15ad0b3ca06e52af2) (ReplayFast.packedGroup 6 0x16c5472a7675610daaed4cceaccc5439a5e9d58e628b61b53ab626747aa8f32313abb6d552e47c757062a2b817214747561252f694c8eac734c3d9615cb0ac587e2daaaa721f4aaa82b6c7a29eed58b8cb63535dab088d736aa3b561252cd4163ac6db57174a2b80eb6ac794d35520952f36ac22350daa3ce14b1461b563aba0acb0f6582a2c2b1608eb04c58266c4afd8ad5cae48b0ac57021ca704d38776c3c76173b0b1da86a3f9abbce50f7f6f35779ca17d6ee6ac5a2c1316178b0f458562c3f16095b0e6d8566d39521492f26aef3942ffda4d58b728279509ab08e50e72afa554151d8d58b3ab3d542c16150b786a822353aa9f0d58400823c43ffef3550446a65942da215d10f5b829dc2aee17770b7ba57a5d309cf558446b6d531eab0c8b04c585e2c1516158b0fc58556c39b6159b04a9a72a43ca5db55e5aaa0d55d6ab9d5579aaa659396ab1fff69aa85ddbe6ab1fff62aa82b5ba6ab9d5541aaaf3958aaa16f74cb260d56168add5556aaa6593baab176112f2675563c2e08374cb26b556100208f10b68822342ec285c0eaaac2d6c3ca595558eae8266d4392721ee2aaef39417ad8555d6548794bf2ab0c530ac6a795552aa1e1742ca6a5570b2a0c0105ae82ca429521ca9041b8583c2a1e168f0ec78293c3f320929474a6795615a614fb057dbd3a42df58e558be6b16558caa1f0eeb2ac2eb4135a1f0f532af1654111dc655849482eb5fb2a1e830b36b1e543f3215f70ea287e3584aa1db90adc82fdc3feec1a92777709574f2a0a611e648322c2d16098b0ec5a3ba415161e8b0ac582e2c14d60c1b044d87f2c3d961cdb040d8e1c45de2b7950587b06a417eed0550fb38b2edff29d05584788534c16c659d10f049a3d5bd71ff958a738739c10760a3b045d8599c168e1cd144b485e8b6f2b167505ea8bc24ac3e9ce8d3caca6e5c2d1c7958569853ec39f60afb0b7d8776c2fb6083b051d82b9c3ace16670e738534c78b20a130ab987e342f45fd95ef4a857dc13061f990a7d82bec3bb6083b05738599dceb29595858682234b9ae0b0ee2cafe6550b2b09295e727e65618020b5d0594852a439521e17041b8583c2a1e168f0ec78293c12529e950f418260dbd2a15f6df4acfea4e9ddde958ea2a1a533d2b1d655b4a859e43f328e958afbbda563c8ac694db4ac53ed81ca16facb4ac21142d8a15f7634ac74d50d2b1fad0bb0b8ae52dd1da958fffaf39415ae17770bc78737c15be1fad7e4a74a563aca17b9614a78a563aca0bb97ec070a5653e20c58c14ae8b9416b9fc958eb2b9455ea2a0b0d7a4ab9ba42e321fb95a8a7d2563ffea0956c4aa9854179eb515418abc5a467223c09430a7625616ba1fff044687c343c7ea39905e7979cd45cabfe519c88d993412b1d650fff82114122a17e5060a85b14298a0ac505e7857bc792a387170b4856e43b72096f0557b6c54f0fec1b951cc76c563ffe831578b4a1854781215db0eed87d9df8d21dbf4a8a878fc3ca2eba8c18ac729c2d4e09a70eed820ec3c76173b05dd858eddf51f5158e9aa5ba36a2b1fff6fd282abb2a2b0a9147d47945614c2a2157f0a8759416ba1fff0bb0b1d64179e098b66a085b142b161e3f6ae2876fc2d1a5e733ec3a8b9474c1fe158eb282d743ffe0b0d0bb082f3c2d8a088d5ff2878fc2e0616832f39872f34c2b1d8314d88c41b0c2b1d6521f7a6854122ae3a8cd0acce45f592ff8116e5886eb142b1fff045f82eb5842a92158f5cbf395442b17617374708563aca1fff760a821142d8ab7e505e77b05616ba1fff6bf2bdf94179e98150b8185a0dcfca1cbd63aca3ba4161a088d2f39878fb302bc8157ff27a0562a6209450fb872056131af2e95b888776c2bb615bb19939f7ac117676b17fd27ff97ceb2bfe58fff82c34111a1e3f5b889f61cfbd6ffa4fbf2c75156fcb1761457275f9614c2cbe573f2c2d743ffe1d35467882c343e1a088d51cc82f3cd316a2e4e5f2c2d7415a61fff657282f3c3a6a96e90586822343c7e1f611b32adc44fb0e15db05ed87f6c402208d30a698776c2fb6083b05b185cec29f60b87047d8761c3c8e1dc70bb382eec3dce153104a28908c4ac2eea90fb8a4b942e961f4b054587a2c159617ab5372827e42d521f99050182c6410a61e512d8a69b9611e21d650569830942c4a17150f0487fccb02ec040e572c751515cb1d3577dcb06e503528390c972c2d7418061534d172c5c0c2d061cbcc172c2634664dfce5c6b4b9ba379cb0c010eb282d741116d2650f8a82a542d2a1e9505cb87e5c3d6e15b704878207c143e1d5f05af8237c29be09df0aef82e0410820a3d0a9ebc5942cf2158d6fb2703963bb60a3b05738739de011df658eb2b6594299e09830b6287595baca9ce94b7487eb414c2c75906458262d1dd2cd4105458562c14be085f044d87b2c39b638713ea885574a23e09ed0f11bd044aaee152930bb775963d5acd655d32b1d65b6e1cd6586458262d1dd20a8b0ac58297c11361ecb0e6d829b470e27d510f2f765963a6aa958ccb2f3504e9de9804d4b2c76e51ad1c9658645b38a41315f1658eb282c343a6a1f0d04468217c2cf21fad51cc9803c299e0a6104c1a5994b9ae15e730bb878ec3f762422cb32c759482de1529373b719963aca64370ff29eddb74cb1ee130f7b13a4128e1d470eed820ec2b7624231f407499616ba0ad340328790c128615b30ed98235c39ae157705bb82bfd08ca1e8304c18773d52b20b0d0f86822343f5aa398c232ee5a413460c6704b38776c3c7615db0add872ed01120a611b328f0243b9e96e90fd6b0be300cb1d3555d27fe9614b2cee9062c77e963b72f568cfd2c58c416e1efa584008548412e2082d0b4087d042e99d7a584008597447e209b10ae482dc41242fc40ddd2c776c2fb60c670b738c853574b80050fd6bf693174b1ca70b538269c3bb6083b0f1d85cec1776163b40447f697108af6c50530893c43aca0b5d0569a66943cc609630f59826cc3bae0af70fe785b14ff0e1f6741fc8539b334bf1a505688285c296e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa398e946c5c643a6a8f5565ba68a37b56a0bb6e146ef3943ded828d858685e352ae9bc8d840087ffd6e1a17010f0b82e5c15ae09d70b00bcd5418a6848d058685e35a2e9848dec46b45d4111a0856ec46c59d5f76a8eb50e8b82d143aca17616f8685c5c15221ec35f8682c54142aef2912116fc368d866aa2ef86c76e5f2d2e2812ed794524b1923b616ada6dc363ffeee0d0aff85e3c3f1e0adf045fa6c359619bb0ddc7aa8e65d8e99b0d8ba2bac371eaac7592ceb72c363aca1fff0effa4434179e16c56486874d5321a5e73414a825153a19dd0d8f86a1ed33a1b1fff3ef5932edc52a0a59062cb4a5412de3dc70557857bdf5d209b9051287a95b21b3fa963ac664363ffe1e3f0446aa4d3921b0b0d0e9a87ffd2dd28ed55ab4644363ffede0d776ab04376ad2810d8bb0b06e4c8e6df48ef06c79b5f7aafc94f706c2d75481ae2b56b06b9834297af134eb06c2d74117ae4d4f306ea83579ca91810417874d5ddaa1d3f0bc6ba83774f2b8b4d506c30043aca0b5d0a54872a4129e1f0f474ab55a42d8a0983532a85e65f2aa14fb057d879b43bb6083b05738599d2b2aa7591f79a23c3481bb00d05948243c189eb80d8f7a85635316a414704fb85d85caea088d554c6c0363deaa00ce806c52c548e9900d8aed856ec644da00dd2fabcfd51d2a158d6bfabdfd5a3aa8675300785d151eaac758fbfac59d56feb088d645a75fd78fea16756dfa87f3d3169c7f5e8ea87f3d1d6a1cceddfadd3bd5531dbf5f5fab7f542a7debf5c74aa62d5ddaaa399433a7cfd618020b5d0b4a87a54297a15df0a9e8533c168a158d6feaab7d33bebc6f51e64acaa35beb085f417a85ebdd9ea15b90a97a3d547992696ed2faea7d42b1ab9f5661a8217b73ebe9f520a3abb542a7de9f5d76a82c3b53eb0c010eb282d742cea178d477a852a439520aa93477ad3d43fee1799042282454b1de0bf704dcac3d31deb0c0105aea9bd42d2a1e950aefbcbd34deb6d4f7dda71bd61916098b0bc582a2c2b161f8b0aad8736c2b36d6d4c57ac26e511e9f2f58a9ea0bd42f5eecf50a97826e42e8af4f4c17ac548c3ca2c6651f31a75d4eb39ecf58f6182a44b1e675b710597d3d711ea152eda7ac53c429f60afb0eed820ec2b7608bb12119dddb71eb1f0d433a763d63aca75730ed1820542c2af374c47ac7bd561e9f0f5cc6c82d7361eb0a252cebb1d6566ea3fa939ad998dc174a1e536e6a8254b3eeb1ca704d38776c3c76173b0b1db34e36eeb0c010a7887ffc148216410408830442d121e890e6b85b5c3baedd75058b72dd70ceac75970a07cdd6162a4b4ed9bac75741916178b054587e2c2ab6159b37b78936c3ca5dd75afd9ba7633aeb617718807b5d6394e16a70eed820ec18ce1ee718808871b2aebc8b505db795d62ec2fa88d2bac59d5a56ac8b4c2baf22d43b6df9758fff82b44296e0a770abb85ddc29eefbb4c4bac53ec5d32cac8d8bac2a34b9add175840085c05916a0856d0bac29e5f769c175c73a8283c183e1c9f0acfaead418a6150b4f64a19d31ceb918105478557c18fe1d7f6bea8542d8f6a86758ba2bb1d3f4eb0c0105ae8576c2c7635cb0eed878ec3d8614c30ebd853ec128e0c6704d3872f4174608030ffe82164b3560bb4f63ac74d50769ac758e6382b1c3bb617db0ae38729c39f615471fb8691d618261dcce23ac2d742f3a15db05ed858ec3bb617db0f1d853ec128e1cc70493826ec3c4e09a7052c83165af6a1cbd75148306414061603053882ed42f6a16ad0b2a855b3af6b0b5d0a6182df411e9a7b58511828338f6b0c53776461ed792caa758fddac7595ef22e181040a858542a2a0b1518808b30c3dce15e7041d878ec3fb61fbb4ee860ed73b6aa758fedaeff556d6a95b5051f676d61916098b05458562c1136155b0e6db56d70aaa0952cadac75943aba1edd5fea85eb5dd6a15cf053c87595ef22e181040a858542a2a0b1518808b30c3dce15e77d44820ec3c760a610fed87eedfe11eeb58eb2859e57169ceb58ec6a3ad7a852e4a9456a6dad61252086d0eb2a1ad42cf2088d5c5a61ad63acaecc50ae76ead779ca179eed5ac2b44182e0c370e5b859dc39eedfd4f95aef3942dedb2b58fffb14d3a56bcd417e5a64ad779ca1ddef15ac7ffc1652178f5e728793bf96b08010fff82a0416521617048b830dc141e090f05478563c2f1e0c4f1278b35a5b6e29181630c6e2d63a6a17614f04662d713aa2a3172146a2d7d98a1d64e45ac23c43aca1fff0e9aadcd42bc20c0905048305c3c2e1e9705cb8755c11ae0ad70f6b8275dddaaf735f6628745b6e6bce350b8cb74d57a6a0b456d9a822dc3d3e79ff4b7476cd639a6c3350419823dc7d26155b0fad82a2c3f160c8b0e659d3bc7925c335edaa831dda06a3acede9af54d55a69dd358b0785a3c149e9d54d69ac7ffc13fe1777054f859fdd6a9d535c01abff5579ca0b9f776a714d62c1e0a9f5e7282e7b726b0c010fff8290579aa16d6d49ac7ffd626a0adf789aef39417bdb1358fffb04d413fe17770b3fa1f53826be4d55e72bf3552faa082f0f7b87dfc2f3e9180e71ac75943ffeba3505688285c106e14b70f5b829dc2aeed2c50bbb6e8d7546a160f0b478293d5da9aa358fffb48d413fe0a9f0b3fabb53a46bf435411a872dc103e149f4a1a608d7986aec35576a873dc15fef034f61ac59dc10fe9834e61ac757c13beaed4fa1ac265c16ae15d7576a650d63acaf0354c1aabb54138a171f04cfbb3142e9d98358eb285db43e3e157f766287b3be06b1d650fd1af313a06b089b05458322c2d3674ef1e62600d779ca177effeaef39417fdbfd5de7285bfbbfab150b6cea67f563f1acfd50530a27539faba96578ea826bbefab1e8f0f3fb5f5779ca1f7ecbeac759579ca0a79041771f57b52a8a14c3eae3b552dd1fbd5a97182b9c3dce15e70eed820ec3c76173b0fed87eed05c9d3d585869051b27ab1fad0446a3b55cce1c3d586008759416ba1fff0aa0852a439520aa90a8b8783c171e1f8f0b27876042c7a088f04a7b55a42bee) (ReplayFast.packedGroup 6 0x9b290edcb08b4126dd3ed8eb2858dc14f2f974d1f6c75943aba1cd30fffbd0b57dda1ddd05ee87f4c3dae15d70e7b8293c2b3e09df0ebf82bfc11ba0add04ffbff547d26155b05458322d23da218b0b3ca39d4e9de17cec8f6c2c3503da17cf1e648862b03db1d65053c9051b7ddb08010eb2875743ffe8ced054082ca42e521f290b0b8245c186e0a0f048782a3c131e158f0bc7b8ad418a6e2ed04fb829e51cea0b0d0446b00b43a1de2ed8eb2af3b54aea1d0f7f14b70b379db1d650586b33b414c216795206733b7925a82f8c676c7ffd3e5ab9355356b06b43eee1f8f0b4f8737c15be1e7f047f853fc3bfee0ed0586a3ba58eb21fff1e5ca45a52dd1e0edf0d6859d5242aff6cc076c5d85ead1ff6d8e9a8759416ba0ad30fff85e75ba1a810d05e785b14bce67d872723a0a54a5c69d0d450a829846cca1f614b748d2e4791615db05ed87f6c3bb617db041d85cec29f617fb05c38311c398e09270ab38281c3b4e0bbb0efd825b4484617cd7c36b11b5f792866d0f4ca05b43fba16350ac98f8843ea60b230e91855642f6615730ef182dcc5466797ac0b6c2d7439a60ad30fff872f456021d7d055787d4c792a0a2505c987a4ca82e15ef4f5485ecb0cdb0b5d0fff87e6504da1cbd4ed682abdef5a08f1056585f2c11b62f390f048232cd1ea8438c136c7ffc3fd20c1904b7857bc3d4ab7ad054582b2c3fd6169b179c8bbc43e962d6156d6711b63ecab86d57d67e1b7ef5a0c8adc36c7a651a72c06d054887ea418d22b010468858d47c4241950ffa8570c39e9c06d8fff82abc12b209b904b787944b02e08b8d7d6c7e65af5a0acb7bd6c2a2d6f5b174b740a75eb611e214f105ae87ffc5e72174b0fa582a2c3d161feb0b4d8772c14362ef156d6872f53b5a0aaf04dc825bc3ca208d10f088724583923578ced6c2a4413863f8cd6d6c20043aba0b5d0fff85df414061fe9060c85f743ea6096f0af787e5416c681c905a697f4561221f9d0b4087ac413227302c8d6c227471f5e1ad8fffadfd43c7dc1adf7568783c2a1e1e8f0ec7b5ab50959eeaddfeaaf395256abab56beaa02b5ad5b0a8d635665ab72faac175041769ab63c2ef354e356fe2b5f95abfd57e6abcd5579ca92b5614682f7d516a082f4056875942ceac2ad0b3ca3ad3855b1d650b3cba833f95b0c010eb282d7429521ca90f0b8543c3b1e0b8f04a7a12b51d2a0a7904c1a25d43f3184addbfa82c3bf15b1d650f0aa22b43c2e150f0ec7a5a54129d88addfeabf355e6aabce5495ab0a3417beff2d4056edfd43a7dff2d8b3abccb5f76a082ecf96c75943ffe0c53499687e0c3eae14d70ebb8763c393e08df063f823fd6d6a0a3f50ba875942b9e1679675aa8ae5fb69f32d8e9aae2d42ec2bea8c996c20043aca1fff789682c35f25a1f010af08305c3c2e1e9705cb8755c11ae0ad7545a8745c2cf298b50f86bdfd54731f92dc2e687ffc2a1e0c1f0fafa08b439bdc92d8eb2859e53169f12d840087575825a08950a4a8765d4799c12deb16a19d43aca1fff0af08305c3c2e1e9705cb8755c11aef735056b758b63aca1fff0b8cb67342bc20c170f0b87a5c172e1d57046b82b5da2ea16790bc6a3ad42ec2205b0edc85c5d845b1ec33e01608b63aca088d0fcfb70b62cf2982cce16c726c2b16721ed616c287c10be0a8d4c167d0b616ba1fff045e87e8c13ae0c4f0f6f873fc2bfe85cd726a760b63a6ab9cccc16c20043aba87cd054085ca43e520917061b8243c151e17456016e3ad5481a0a617dda827dc3932162b0495854ac1516158b05c58236c3936175b7614aaa65ab6987cd840087575fb9a1f15044a852542f2e09b70aafa3ad5879afbb50467a8e657169a3cd9ef0822d3879b1f0d5f14822d3fb9be5cd0fcb82d7c3a6a8dcd0a6782d1576198dcd8b8cb573414c2c5cceae6c5d150b9ac78cf2e6c5d150b9a91cce2e6fa1150ce985cde2e4b1d644155b9cd8f86aefd3b39bc5c948ea8f32448962f390ba582a2c11b699d529136473629e21d650569a913439da0aed0b7687bb42eae1e770584822242e660b3f4aa685955899a15830f70b6b3588ea15150e62be9d3b59beacd0eedbf333d59b1d65055d853ec128e1cc706138559c176a08f541a28530dd3aad00cfe66c759416ba15c70e53a9334397a14c3047a82b1d58ea17db0a8a8299de1e9a4cd8beaa9ed3899b0b5d04e7a1d357e9a3c0915188576c2c761ddb0f1da77d4128e1cc706138269c3d7e15b5047a90dfc63e1bf4d8600aed3457021ca704d38776c3c7609470e63858ec3b6a83450ea0830d5f699874d8636bed373bea1ebedda6c30043aca9df50f5f8e5c418da09470aa38bb1c87de1ddb0bed8576c2c4e1ca705638289d068a1ecd0ea0830d47d121cad15c385684162a14d0caa6e9535761a09ced2a6c75953c9a36650aed82f6c3fb6163b0eed85f6c10761e3b0e638319c140e1dfb04d3bc4a412b2602b787a822bc102aea4ccf26c7595549a602b0e5382a9c2d4e9f750eed85f6c10761fe50e638281c3bf6f12904ac822bdd49b66d356266a9363acacc4d0457ab1342a461e5104868571c3b8e1ddb0bed85cec18ce0aa70a6882c55e1e9ac4dc57a829bb989b1d650548bc4a49ca20ac7058a85f6c4a65a44dd4eaaa135b09a9d8d0530bd7e3b09be84d0f1ba3ad3d09b1ee14ec66a136180214f10408830442c220b170b2ba19d5ff1ab7750530ba113ff1b16550ac1a9e3429860ac305aebb5d458e61cbd0bea878342b8ebba50ee369e3684561cf4e3c6c7ffd3b1a16970e5b8303c2c1e081f0a4f82a7c133efd8d41c6859d5f76a8eb50ba7b0ae57169838ddbfa8587bfb1b0b0d0bc6b22d42c3d9d8d85ae82b4c3ffef68d0e9e82cf42e7a1e4304a18235c16ee158f0a7f82ccc2966fcd50629bc634161a178d645a858fbe31bd18d576a858fba31b1d65433aa7a343b4608150b0a82c54ee5e1f0d6c7a67a3618ce09670eed878ec3976900cfb46c30043ffebc8d0f2082504182e0c370fbba0a35851aa28d0b3aa19d42e8ad28d0f1b87c343a6a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9b70a8787fbc183e095f0aaf85d7c3ebe1cdf0b6f87b7d1afaecc50467635f73c7a0c530a8582d158afa0b0d0494a08b38afb9e3d0a85822d411d61ceb057582a2c2b160b8b05658236c3936175b1e70b56d3c2fb1fff553e827142d2e0997045b872dc2c1e171f044f8527c153e1e9f04cf874d574fa17193cff824a52dd282bd7f546e9f63aca174f4d3ec29e5797a9180d53ec7ffda4fa09ff0b3f823fde379d27d8eaea78f5797ae53d743e87b743f061f570a6b825dc3aee1d8f0e4f873fd6d6ae2bd051f87595797a09297eda82c343e1aa3990b3cbeed42b9de87d8eae8734d3c7a150b79de8218c10661ed7047b87b4c3ba609290ba2a0af47d26155b0ead82d6c3eb60a8b0f458562c3f160c8b056582c6c2a361c9b0e65b1d656a7a594738db87c343cba3cf30b4e7cef611e21cd378de87db411da155705ab831dc2cee168f0f8f821fc2afee2bd0eb2a78f42a16bcbd0494a0af43cba083f044d82a2c1916a75963ac82c343e1a64730b3cbeed43d9df1bdcf1e824a42e8a08010eb287ffd4f3a9e3d0a85af2f5117aa2bd0af08305c3c2e1e970eab8235c15ae09d70b00b8af5057a08570b3cbeed5791a178d0e8b82985be1a17170f6182a443acabcbd2e0178af7797aad68d15ee78f42a16eb0cc15ee78f42a16f7f4de5ec2d743ffe1f150a5e82e5c3d6e090f040f8757c11be14df056f8277c2bbe09290eb2859e53c7a0c530a8585eb5efeaac2cc45ec200411e21d650fff82b442da21ed1050b820dc296e1eb7053b855dc2eee14f7545a858dc2cf29e3d0a85a54f5667aeed5515c82dc42e9608cb0e6582a2c2b161f8b046d8726c3eb6d5b4d99ee78f42a160b710ba58232c39960a8b0ac587e2c11b61c9b0fadb56d4161a088d475a876db6a7b9e3d0a858f48b2a7b086d4f1e794f615a6176d05d98755c14ee0a8f0f4785c7c2abe0c7f053f875fc16fe09294f1e8314c2a16086d1278a19d55daa0b0d7ee6830fb3c7b1fff0494acad5726ae2b55356bdf543ffea79d5bee85c643a8a983d04ff857fc2eee1f770fc785a7c39be0adf0b3f823fc29fe08bf0effb60f5087a1e6d63ea94b8c15ce1ee70eed820ec128e1fdb0b53bc5a43ffe3c0910dd82e34b8fe1e3ec21ec7ffc3f5a4c7f6086760f63d7280eccc1ef5835a07a08370a8785a3c3b1e0a4f7b4a740f7ae3af2b5401ab0a35ffaabab5495aaff5579ca0bdf0eb2859e53faa93d50fd6bccb36fbb1fff53eeb6775851a1f76d3eec30043aca0b5d0fffa9e7429521ca9041b8783c2a1e168f0ec782e3c3f1e0a4f0b278253c3e1ed5690afb8260c14f216c57caa87e65acaa1e6d0a7d82bec3bb6083b05738599d2b2ab17553acb3504161dd9dd8a788759415a61fff53ceb5c75ef3a09ff0aff85ddc2d3e1cdf056f859fc11fe08bf0eff82f3c2d8ae6e94fce87eb57f3ac7d50536876fd36ba09e56586a6435921a1f610e708d994fb0e5e7327238576c17b61fdb061da0a543bb617db041d828ec2e76087b0ebd853ec2ff60b8705038791c3b8e176705dd877ec160e242373aeb0374152208d10f28859442ab2098904528d8cc2bb217d905668ac042b862d070fa9703763ffe09590557b01b41372096f2c0b8794417d237f90ff482ae417c61723358a79d763fc6f3896c2e855e47fa61e990fd4b01b336bbf35d0472873942dcad90d6d207cd77961a990d6486829843ec236650b3a9f61cbce64e470aed82f6c3fb60c3b414a8776c2fb6083b051d85cec3d0e0b8706438791c3b8e0bbb05838908c128a080168ae8562c131608cb16277457611e214f10fff87b2c10561e6b0e8d8726c39b6865d055782a4411a21e910f288594412de09890ac4878243b4a91acc32ec75943aba0b5d056987ffd4f3a1d59402e85d2c15161feb0b4d9259c109a1de50b5285c55b0ba0979622e857bc67521cbd055e82f8c2fba1f530f6a8584c132620c11ce07117611e21cd30ad282694bd99d85d8a788759415a61fe30f9285c943ea617b304c482fcd25ca17f30b288543300bb1f715e9485dc37f3b52e364869391b3f3b1ee10f36b1f542c161fad65867de7779cad60d5d5aa5f5417bec0c0d3cec5934175a0c010eb282d743ffecb1d0b058782c1216150b0472873942dca09e50af2ae4d5c56aa6ad595abda7429521ca9041b828dc3c1e150f0b4787a3c3b1e0b8f0fc78293c2c9e094f1fd48e1c411b614db054587a2c2e960c1b044d87f2c49e28e95674e85b1413061f990a7d82bec3bb6083b05738599d2b29ce9dd26ab627587a9f69d8fffb5c75cd3abfd5047f79a77113af29d6b06bcad579ca80356146bff55256a0bdf4b56afe045371f29d8fff827fc2bfe17770fbb85a7c39be0adf0b3f879fc3bfe8ee91c38b62458faa08db0a6d82a2c3d160c1b044d87f2d4eb21fff0b36876fdb13bda416bd282175df4a9fa53581622763ffebf1d04ff857fc2eee1f770b4f8737c15be1e7f738e6fc77ac1af2b55e72b5f55851affd5495aaead417bebb1ceb8ec7ffdf9aa14fef38ec7ffd763a167f1fd4b1d645371bb1dde72a00d509aa97d569ea820bb963b1fff470e827142d2e0997045b872dc181e160f0ff78207c2e3e089f0a4f82a7c3d3e099f670e875942cf2de1d48c085d3c168af91d0f72ae2d3f23bbe1d3a77a04741516169b5ad882bac2dd60b8b0fc585d6c3a560953054c8538ccad1811d8b15823ad3039be1d97358322bbc3b0b0d48c085d3d925ac004e70ec24a565698e1d84788734c3ffeb81d0bb687db411da155705ab831dc2cee0c8f0b4787c7c12be1d5f0fdf821fc2cfe097f0abfbd074161ad41d0aa282b8c3aca167948c0a907419160a8b0aad8254be83b0a5d4a0eb507612528034ca0ec551415c69c2cd20ec7b3db05a088d681a82973703b09450494ba073303b2a8f054c7a07610021fff51f68220419020ad1050b820dc296e1eb7053b825dc2aee17770a7bbcad50fda0b0d7bf6adfd43b6df7ed8eb2859d5cfdaa1750b1b79fb63aca1679475ab0ae30fdb857569f685c642f1a24f1475a85d843aca) (ReplayFast.packedGroup 2 0x278f410da08010eae87ffd3c7a877d059485ca43e521617048b87f5c186e0c0f05078323c151e158f0bc78213c189e17450eb2b1df413ee977d0b3caf2f57019977d8f728f3845fb20898e3bee69f43ac9877d8400875943aba1fff5e5eb85f4112a14950ecb85e5c2d6e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 12 ||| neg 26 ||| neg 32 ||| neg 36 ||| neg 48 ||| pos 52 ||| neg 72 ||| pos 76 ||| neg 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 12 ||| neg 26 ||| neg 32 ||| neg 36 ||| neg 48 ||| pos 52 ||| neg 72 ||| pos 76 ||| neg 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 12 ||| neg 26 ||| neg 32 ||| neg 36 ||| neg 48 ||| pos 52 ||| neg 72 ||| pos 76 ||| neg 103)) (b8 : f 8 = false) (b12 : f 12 = true) (b26 : f 26 = true) (b32 : f 32 = true) (b36 : f 36 = true) (b48 : f 48 = true) (b52 : f 52 = false) (b72 : f 72 = true) (b76 : f 76 = false) (b103 : f 103 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 25, 53, 65, 73, 97, 104, 145, 152, 207] := by
    by_contra hno
    have : (pos 8 ||| neg 12 ||| neg 26 ||| neg 32 ||| neg 36 ||| neg 48 ||| pos 52 ||| neg 72 ||| pos 76 ||| neg 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 25 ||| 2 ^ 53 ||| 2 ^ 65 ||| 2 ^ 73 ||| 2 ^ 97 ||| 2 ^ 104 ||| 2 ^ 145 ||| 2 ^ 152 ||| 2 ^ 207).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h53 : (2 ^ 53 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h73 : (2 ^ 73 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h104 : (2 ^ 104 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h25, h53, h65, h73, h97, h104, h145, h152, h207]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 53/2=26 by decide, show 53%2=1 by decide] at ek; simp [b26] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 104/2=52 by decide, show 104%2=0 by decide] at ek; simp [b52] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek

end Packed32Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed32Bank.L1Proof : Packed32Bank.R2.H2 := by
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
  have b26 : CertH5.Sinz.extAssign p w 26 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (26 : Nat) = CertH5.slot 25 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b52 : CertH5.Sinz.extAssign p w 52 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (52 : Nat) = CertH5.slot 51 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (51, true, false) (by decide)).mp ⟨i, (coord (q i) 51 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed32Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b12 b26 b32 b36 b48 b52 b72 b76 b103


namespace Packed32Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x7fe).1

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
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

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

end Packed32Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed32Bank.L2Proof : Packed32Bank.R1.H2 := by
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
  have result := Packed32Bank.L2Data.last (CertH5.Sinz.extAssign p w) (Packed32Bank.L2Data.link m sz extraU0 extraU1)
  have b32 : CertH5.Sinz.extAssign p w 32 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (31, true, false) (by decide)).mp ⟨i, (coord (q i) 31 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed32Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b32


namespace Packed32Bank.L3Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xffe).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 48 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 48) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 48)) (b48 : f 48 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [96] := by
    by_contra hno
    have : (pos 48).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 96).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 96/2=48 by decide, show 96%2=0 by decide] at ek; simp [b48] at ek

end Packed32Bank.L3Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed32Bank.L3Proof : Packed32Bank.R0.H2 := by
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
  have result := Packed32Bank.L3Data.last (CertH5.Sinz.extAssign p w) (Packed32Bank.L3Data.link m sz extraU0 extraU1)
  have b48 : CertH5.Sinz.extAssign p w 48 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (47, true, false) (by decide)).mp ⟨i, (coord (q i) 47 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed32Bank.L3Data.block (CertH5.Sinz.extAssign p w) result b48


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 :=
  (Packed32Bank.R0.main (Packed32Bank.R1.main (Packed32Bank.R2.main Packed32Bank.L0Proof Packed32Bank.L1Proof) Packed32Bank.L2Proof) Packed32Bank.L3Proof)

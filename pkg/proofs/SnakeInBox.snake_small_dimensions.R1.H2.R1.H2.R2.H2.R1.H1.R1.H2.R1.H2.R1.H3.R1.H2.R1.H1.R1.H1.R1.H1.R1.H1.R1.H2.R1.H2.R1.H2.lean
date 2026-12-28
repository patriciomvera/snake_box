import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
  (∀ z ∈ ([(11,true,true),(11,false,false),(3,false,false),(35,true,false),(21,true,true),(42,false,true),(7,true,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(11,true,false),(11,false,false),(3,false,false),(35,true,false),(21,true,true),(42,false,true),(7,true,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  (∀ z ∈ ([(31,true,true),(11,true,true),(11,false,false),(3,false,false),(35,true,false),(21,true,true),(42,false,true),(7,true,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(31,true,false),(11,true,true),(11,false,false),(3,false,false),(35,true,false),(21,true,true),(42,false,true),(7,true,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(47,true,true),(31,true,true),(11,true,true),(11,false,false),(3,false,false),(35,true,false),(21,true,true),(42,false,true),(7,true,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(47,true,false),(31,true,true),(11,true,true),(11,false,false),(3,false,false),(35,true,false),(21,true,true),(42,false,true),(7,true,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed32Bank.R1.H1 := by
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

end Packed32Bank.R2


namespace Packed32Bank.R3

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
  (∀ z ∈ ([(19,false,true),(47,true,true),(31,true,true),(11,true,true),(11,false,false),(3,false,false),(35,true,false),(21,true,true),(42,false,true),(7,true,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(19,false,false),(47,true,true),(31,true,true),(11,true,true),(11,false,false),(3,false,false),(35,true,false),(21,true,true),(42,false,true),(7,true,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed32Bank.R2.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed32Bank.R3

namespace Packed32Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 1275158531) (leaf 2348900355)))) (.fork (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539))) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))))) (.fork (.fork (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 9866109059))) (.fork (leaf 13087334531) (.fork (leaf 10939883651) (leaf 13087367299)))) (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 37933755179011))) (.fork (leaf 11545744547843) (.fork (leaf 37934023614467) (leaf 20342374440963)))))) (.fork (.fork (.fork (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 81923079708803))) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923)))) (.fork (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927))) (.fork (leaf 12644987756547) (.fork (leaf 12645390409731) (leaf 21442020302851))))) (.fork (.fork (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791))) (.fork (leaf 91818818592899) (.fork (leaf 91819355463811) (leaf 109411541508227)))) (.fork (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 13745036271623))) (.fork (leaf 22541129293831) (.fork (leaf 22541666164743) (leaf 13745036271621))))))) (.fork (.fork (.fork (.fork (.fork (leaf 22541129293829) (.fork (leaf 22541666164741) (leaf 22541666230281))) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 111610833232003))) (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 24740957921293))))) (.fork (.fork (.fork (leaf 42333143965709) (.fork (leaf 42334217707533) (leaf 42334217805837))) (.fork (leaf 112709673787525) (.fork (leaf 112711552868493) (leaf 112710479093893)))) (.fork (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 119690002524450360552145028))) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311)))))) (.fork (.fork (.fork (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039))) (.fork (leaf 96217938911367) (.fork (leaf 113810124955783) (leaf 113811198697607)))) (.fork (.fork (leaf 113811198828687) (.fork (leaf 120294539230241169366663302) (leaf 1187857))) (.fork (leaf 44531361898505) (.fork (leaf 44531361882121) (leaf 44533509398537))))) (.fork (.fork (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907356971112272592904) (leaf 82209907429036952849072140))) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 120900256599719085723467912)))) (.fork (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771))) (.fork (leaf 14844950634499) (.fork (leaf 85222151577731) (leaf 85222285795459)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 15944596496389))) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701)))) (.fork (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 83418980840616371454885892))) (.fork (leaf 99516339626117) (.fork (leaf 117108525670533) (leaf 117110136348821))))) (.fork (.fork (.fork (leaf 117110136283269) (.fork (leaf 122108149311589196837830788) (leaf 122109329903209914249134212))) (.fork (leaf 122109330011296305306026116) (.fork (leaf 1237015) (leaf 17044108140551)))) (.fork (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 84023517546408279781031942)))))) (.fork (.fork (.fork (.fork (leaf 118208171532423) (.fork (leaf 118209782145159) (leaf 122712686017380005652349062))) (.fork (leaf 13745439023113) (.fork (leaf 48929945346069) (leaf 48932092846101)))) (.fork (.fork (leaf 48932092846089) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))) (.fork (.fork (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))) (.fork (leaf 1946378251) (.fork (leaf 1812094987) (leaf 3959644179)))) (.fork (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979))) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10537361547) (.fork (leaf 12550643867) (leaf 14698127515))) (.fork (leaf 10671579283) (.fork (leaf 12550660251) (leaf 14698143899)))) (.fork (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))) (.fork (leaf 14698111115) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410))))) (.fork (.fork (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429))) (.fork (leaf 51129237069845) (.fork (leaf 51129237069837) (leaf 51131384569883)))) (.fork (.fork (leaf 85837127663781805736230924) (.fork (leaf 88521223397525) (leaf 121506840682651))) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 121506572230797)))))) (.fork (.fork (.fork (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351)))) (.fork (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771))) (.fork (leaf 86441664369572614550765582) (.fork (leaf 88521357615255) (leaf 88521357615247))))) (.fork (.fork (.fork (leaf 122606352326811) (.fork (leaf 87421577519247) (leaf 105014032031895))) (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303)))) (.fork (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 53330676293663))) (.fork (leaf 53330676293661) (.fork (leaf 53330676293657) (leaf 53330676293649))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125736550106432867944038544) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717))))) (.fork (.fork (.fork (leaf 24741763391493) (.fork (leaf 55528894341157) (leaf 88255274414891845003001860))) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437)))) (.fork (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181))) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125905692565637)))))) (.fork (.fork (.fork (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359))) (.fork (leaf 25841275035655) (.fork (leaf 56628003266567) (leaf 88859811120682653817520134)))) (.fork (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343))))) (.fork (.fork (.fork (leaf 127005338427527) (.fork (leaf 127005875298439) (leaf 127550160291368085226799238))) (.fork (leaf 1384489) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 89464347826477860678565896) (.fork (leaf 101716168335525) (leaf 128104447402149))) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)))) (.fork (.fork (leaf 1417261) (.fork (leaf 33538124898317) (leaf 59926672416781))) (.fork (leaf 59927477723149) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651596))))) (.fork (.fork (.fork (leaf 90673421238059478307602444) (.fork (leaf 130303739076749) (leaf 129363770408741611182047396))) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)))) (.fork (.fork (leaf 34637770743847) (.fork (leaf 61027123585067) (leaf 91276186993368266130636814))) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))))) (.fork (.fork (.fork (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646))) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 35737416622125)))) (.fork (.fork (leaf 35737416622097) (.fork (leaf 35737416605713) (leaf 35737416572945))) (.fork (leaf 106114751783081) (.fork (leaf 132504104607919) (leaf 106114751766697))))) (.fork (.fork (.fork (leaf 132504104607917) (.fork (leaf 132504104607913) (leaf 92487031319405306755432466))) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 1482805) (.fork (leaf 64324987297813) (leaf 93091568025198314593337380))) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568025198314593222676) (leaf 134702322458773)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195880447467618452) (leaf 1499191)))) (.fork (.fork (leaf 65424767508519) (.fork (leaf 65424633258007) (leaf 65424633159703))) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407757334))))) (.fork (.fork (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))) (.fork (leaf 132386453901671256282153110) (.fork (leaf 132386453901670706190794902) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (.fork (leaf 35737953558553) (leaf 66524816023607))) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 35737953443865)))))) (.fork (.fork (.fork (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541))) (.fork (leaf 106115288719529) (.fork (leaf 106115288703145) (leaf 136902151184565)))) (.fork (.fork (leaf 136902151184553) (.fork (leaf 1531963) (leaf 67624059232283))) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483))))) (.fork (.fork (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979))) (.fork (leaf 138001260044443) (.fork (leaf 35738221977645) (leaf 35738221977629)))) (.fork (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (leaf 68723839311901) (.fork (leaf 106115557138605) (leaf 106115557138589))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (leaf 69823350956063) (.fork (leaf 106115691372719) (leaf 106115691372703))))) (.fork (.fork (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 192)))) (.fork (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 8657575999))) (.fork (leaf 4362575921) (.fork (leaf 8657575997) (leaf 4362543153)))))) (.fork (.fork (.fork (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 8657575985))) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))) (.fork (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585))) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217))))) (.fork (.fork (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449))) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897)))) (.fork (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430859288579)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54431396159491) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 1613893)))) (.fork (.fork (leaf 46734412128261) (.fork (leaf 97926681079912863791333380) (leaf 97926681115941660810297348))) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))))) (.fork (.fork (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125908377247941))) (.fork (leaf 117111747289221) (.fork (leaf 136617030250594996665729156) (leaf 136617030286623793684693124)))) (.fork (.fork (leaf 136617030286625992707948676) (.fork (leaf 98531217785703672605851654) (leaf 118211393167559))) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679)))))) (.fork (.fork (.fork (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127008023109831))) (.fork (leaf 127007486173319) (.fork (leaf 119310502125765) (leaf 137826103698209809360273604)))) (.fork (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352))) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233317385788735498))))) (.fork (.fork (.fork (leaf 1679437) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012))) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932)))) (.fork (.fork (leaf 121509793849541) (.fork (leaf 130305886871749) (leaf 112713566560397))) (.fork (leaf 130306960629957) (.fork (leaf 121509793800333) (leaf 130305886822541))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109791426989293708) (leaf 52232104534087)))) (.fork (.fork (leaf 61029271330891) (.fork (leaf 100949364644900102929432590) (leaf 131406606491791))) (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214))))) (.fork (.fork (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 1712209))) (.fork (leaf 53331750412365) (.fork (leaf 53331750412305) (leaf 53331750395921)))) (.fork (.fork (leaf 114912858317001) (.fork (leaf 132505178595533) (leaf 132505178595529))) (.fork (leaf 132505178579145) (.fork (leaf 132505178579089) (leaf 102158438020455122562727954)))))) (.fork (.fork (.fork (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 1744981))) (.fork (leaf 64327403610181) (.fork (leaf 48933972254741) (leaf 64327403610133)))) (.fork (.fork (leaf 64327672045589) (.fork (leaf 64327135043605) (leaf 102762974726248130400632900))) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))))) (.fork (.fork (.fork (leaf 117112149942421) (.fork (leaf 134705007239381) (leaf 121510599237781))) (.fork (leaf 134704470204565) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)))) (.fork (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896928613806145684))) (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 65426915254295)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65427317907539) (.fork (leaf 65426780905495) (leaf 103367511432038939215151174))) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 135804653084887)))) (.fork (.fork (leaf 135804116066455) (.fork (leaf 142056975131983386175389846) (leaf 142057860575698924233867414))) (.fork (leaf 142057860602721072089448598) (.fork (leaf 142057860602720521998090390) (leaf 1777753))))) (.fork (.fork (.fork (leaf 53332287348761) (.fork (leaf 53332287332377) (leaf 66526963769369))) (.fork (leaf 119311441764553) (.fork (leaf 136903762043093) (leaf 136903762043081)))) (.fork (.fork (leaf 136903762026697) (.fork (leaf 1794139) (leaf 67626206978075))) (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 138003542139035)))))) (.fork (.fork (.fork (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235))) (.fork (leaf 1810525) (.fork (leaf 53332555767885) (leaf 68725987057749)))) (.fork (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 53332555702301))) (.fork (leaf 68725987057693) (.fork (leaf 105181121517887267174711324) (leaf 139103053717709))))) (.fork (.fork (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125))) (.fork (leaf 143871470702081848601378972) (.fork (leaf 143871470702081848601313436) (leaf 1826911)))) (.fork (.fork (leaf 53332690001999) (.fork (leaf 69825498701911) (leaf 53332690001951))) (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105785658223678075989245982) (.fork (leaf 140202699579599) (leaf 122609976598687))) (.fork (leaf 140202699514015) (.fork (leaf 1843297) (leaf 53332690051153)))) (.fork (.fork (leaf 70925010280529) (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184))) (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))))) (.fork (.fork (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339)))) (.fork (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 7718363235))) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7181459523)))))) (.fork (.fork (.fork (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235)))) (.fork (.fork (leaf 16309330147) (.fork (leaf 15369789603) (leaf 15772475619))) (.fork (leaf 15772442819) (.fork (leaf 16309313699) (leaf 15235309731))))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 64328209031237)))) (.fork (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 64328208785445))) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469))) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163)))) (.fork (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279))) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))))) (.fork (.fork (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805726941411))) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703)))) (.fork (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))) (.fork (leaf 1908841) (.fork (leaf 66527500754985) (leaf 66527500738601)))))) (.fork (.fork (.fork (.fork (leaf 108807456308923179341512744) (.fork (leaf 108807751488355205353373736) (leaf 132506789404873))) (.fork (leaf 132506789404841) (.fork (leaf 136904835915945) (leaf 128108608430249)))) (.fork (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457))) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136905372803273))))) (.fork (.fork (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 136904835670185))) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627146567755)))) (.fork (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))) (.fork (leaf 138004481728683) (.fork (leaf 59930162339885) (leaf 68726792233005))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 132507057823917))) (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309)))) (.fork (.fork (leaf 139104127590605) (.fork (leaf 139104127590573) (leaf 148707174039094307952623788))) (.fork (leaf 1957999) (.fork (leaf 61029808201775) (leaf 69826438094895))))) (.fork (.fork (.fork (leaf 110620845065368920025317422) (.fork (leaf 140203907735783) (leaf 132507192058063))) (.fork (leaf 132507192058031) (.fork (leaf 140203907735759) (leaf 140203907735727)))) (.fork (.fork (leaf 132507191861423) (.fork (leaf 140203773452495) (leaf 131407143362735))) (.fork (leaf 140203773255855) (.fork (leaf 132507192107241) (leaf 141303419363565)))))) (.fork (.fork (.fork (.fork (leaf 141303419363561) (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720))) (.fork (leaf 149915694034844014924660912) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)))) (.fork (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491))) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643))))) (.fork (.fork (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635))) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109)))) (.fork (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013))) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 64328208916533)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434676557187077582389300) (leaf 112434528969722038816768052))) (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028053)))) (.fork (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941))) (.fork (leaf 136905641074869) (.fork (leaf 139104664330421) (leaf 134705544077493))))) (.fork (.fork (.fork (leaf 151125025727869210456785108) (.fork (leaf 151125025727869210456785076) (leaf 151124878140404171691163828))) (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271)))) (.fork (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127))) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 113039213253971786519461942)))))) (.fork (.fork (.fork (.fork (leaf 113038991888536552793096246) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231))) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))) (.fork (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323415))) (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 151729562424653919393988790))))) (.fork (.fork (.fork (leaf 2039929) (.fork (leaf 66528440393833) (leaf 113643749955258445950943320))) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 152334099125940578825339096) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578019901624))) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8523849851) (.fork (leaf 8389615675) (leaf 8255266907))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 16980599027) (leaf 16980599019)))) (.fork (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 16846315755))) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171))))) (.fork (.fork (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797)))) (.fork (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789))) (.fork (leaf 139105067180253) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))))) (.fork (.fork (.fork (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991))) (.fork (leaf 69827243728959) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)))) (.fork (.fork (leaf 140204578889967) (.fork (leaf 140204578824415) (leaf 140204578824383))) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473))))) (.fork (.fork (.fork (leaf 70927023611969) (.fork (leaf 70926889394241) (leaf 70926620958785))) (.fork (leaf 141304358969537) (.fork (leaf 141304358904001) (leaf 141304224751809)))) (.fork (.fork (leaf 141304224686273) (.fork (leaf 141303956250817) (leaf 4210947))) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (.fork (leaf 4210951) (leaf 4227345))) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265))))) (.fork (.fork (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4227353))) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))) (.fork (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739))) (.fork (leaf 4292891) (.fork (leaf 4342043) (leaf 4227357)))))) (.fork (.fork (.fork (.fork (leaf 4243741) (.fork (leaf 4292893) (leaf 4325661))) (.fork (leaf 4342045) (.fork (leaf 4210975) (leaf 4260127)))) (.fork (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4276517))) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369))))) (.fork (.fork (.fork (leaf 4276521) (.fork (leaf 4292907) (leaf 4227373))) (.fork (leaf 4243757) (.fork (leaf 4309293) (leaf 4358445)))) (.fork (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4210995))) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4358453))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4227393))) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4358465) (.fork (leaf 4227397) (leaf 4243781))) (.fork (leaf 4276549) (.fork (leaf 4260167) (leaf 4211019))))) (.fork (.fork (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4309325))) (.fork (leaf 4342093) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4325715))) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4342101)))))) (.fork (.fork (.fork (.fork (leaf 4260183) (.fork (leaf 4227421) (leaf 4243805))) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4227425)))) (.fork (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729))) (.fork (leaf 4342113) (.fork (leaf 4211043) (leaf 4276579))))) (.fork (.fork (.fork (leaf 4358499) (.fork (leaf 4211047) (leaf 4227433))) (.fork (leaf 4260201) (.fork (leaf 4276585) (leaf 4309353)))) (.fork (.fork (leaf 4260207) (.fork (leaf 4227445) (leaf 4243829))) (.fork (leaf 4276597) (.fork (leaf 4211063) (leaf 4260215)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))) (.fork (.fork (leaf 4292987) (.fork (leaf 4358523) (leaf 4227453))) (.fork (leaf 4243837) (.fork (leaf 4292989) (leaf 4325757))))) (.fork (.fork (.fork (leaf 4358525) (.fork (leaf 4211071) (leaf 4260223))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))))) (.fork (.fork (.fork (.fork (leaf 4424069) (.fork (leaf 4440453) (leaf 4407687))) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4407695)))) (.fork (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4424085))) (.fork (leaf 4440469) (.fork (leaf 4456855) (leaf 4407707))))) (.fork (.fork (.fork (leaf 4489627) (.fork (leaf 4538779) (leaf 4424093))) (.fork (leaf 4440477) (.fork (leaf 4407711) (leaf 4456863)))) (.fork (.fork (leaf 4424097) (.fork (leaf 4489633) (leaf 4522401))) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4473253))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105))) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4440491))) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109))))) (.fork (.fork (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4555181))) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4407731)))) (.fork (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))) (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887)))))) (.fork (.fork (.fork (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4424129))) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4424137))) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))))) (.fork (.fork (.fork (leaf 4538825) (.fork (leaf 4424141) (leaf 4440525))) (.fork (leaf 4489677) (.fork (leaf 4538829) (leaf 4407759)))) (.fork (.fork (leaf 4456911) (.fork (leaf 4407763) (leaf 4424149))) (.fork (leaf 4440533) (.fork (leaf 4407767) (leaf 4456919))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407779))) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))) (.fork (.fork (leaf 4555235) (.fork (leaf 4440549) (leaf 4407783))) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4424177))))) (.fork (.fork (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097))) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4407799)))) (.fork (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))) (.fork (leaf 4522489) (.fork (leaf 4407803) (leaf 4440571)))))) (.fork (.fork (.fork (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259))) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4407807)))) (.fork (.fork (leaf 4456959) (.fork (leaf 1204235) (leaf 1138707))) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))))) (.fork (.fork (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515))) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990)))) (.fork (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138755) (.fork (leaf 13422362635) (leaf 13422911560))) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 14227767307)))) (.fork (.fork (leaf 14228217940) (.fork (leaf 745483) (leaf 1794059))) (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 876555))))) (.fork (.fork (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091)))) (.fork (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 286739)))))) (.fork (.fork (.fork (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))) (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796)))) (.fork (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347))) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))))) (.fork (.fork (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867)))) (.fork (.fork (leaf 13691412556) (.fork (leaf 14227767315) (leaf 14228283476))) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794195) (.fork (leaf 876563) (leaf 1925139))) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883)))) (.fork (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675))) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331))))) (.fork (.fork (.fork (leaf 16644202616) (.fork (leaf 11677319203) (leaf 11678277678))) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651)))) (.fork (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))))) (.fork (.fork (.fork (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 14227767331)))) (.fork (.fork (leaf 14228414548) (.fork (leaf 745507) (leaf 1794083))) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 876579))))) (.fork (.fork (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347))) (.fork (leaf 16644333688) (.fork (leaf 11677425710) (leaf 12550783022))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126))) (.fork (leaf 14698266670) (.fork (leaf 131953073193006) (leaf 11677884462)))) (.fork (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 100067638165556))) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 109963242962996))))) (.fork (.fork (.fork (leaf 112162266251316) (.fork (leaf 116560312827956) (leaf 12080341044))) (.fork (leaf 14698315828) (.fork (leaf 12080472116) (leaf 131953475846196)))) (.fork (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836))) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 109963377180726)))))) (.fork (.fork (.fork (.fork (leaf 112162400469046) (.fork (leaf 14698332214) (leaf 12214689846))) (.fork (leaf 131953610063926) (.fork (leaf 12214755382) (leaf 16308944950)))) (.fork (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499))) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683))))) (.fork (.fork (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236))) (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 1794107)))) (.fork (.fork (leaf 1531995) (.fork (leaf 876603) (leaf 1925179))) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 16107044923)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16107659376) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843)))) (.fork (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691))) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772))))) (.fork (.fork (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 745539))) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243)))) (.fork (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))) (.fork (leaf 1925315) (.fork (leaf 16107044931) (leaf 16107724912)))))) (.fork (.fork (.fork (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832)))) (.fork (.fork (leaf 112163608428616) (.fork (leaf 116561655005256) (leaf 13422518344))) (.fork (leaf 14698479688) (.fork (leaf 13422649416) (leaf 15772221512))))) (.fork (.fork (.fork (leaf 131954818023496) (.fork (leaf 13422714952) (leaf 16309092424))) (.fork (leaf 136352864600136) (.fork (leaf 116561923440716) (leaf 13690953804)))) (.fork (.fork (leaf 14698512460) (.fork (leaf 13691084876) (leaf 15772254284))) (.fork (leaf 131955086458956) (.fork (leaf 13691150412) (leaf 16309125196))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136353133035596) (.fork (leaf 14227824724) (leaf 14698578004))) (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 131955623329876)))) (.fork (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 136353669906516))) (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1794155))))) (.fork (.fork (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520))) (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163)))) (.fork (.fork (leaf 1990875) (.fork (leaf 16643981403) (leaf 16644792440))) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763)))))) (.fork (.fork (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736)))) (.fork (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 113))) (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 1275125763))))) (.fork (.fork (.fork (leaf 4496351235) (.fork (leaf 13087318147) (leaf 10939949187))) (.fork (leaf 13087432835) (.fork (leaf 20341837570051) (leaf 20342374506501)))) (.fork (.fork (leaf 78582687194285503361908741) (.fork (leaf 108311895646339) (leaf 21441483431939))) (.fork (leaf 21442020368391) (.fork (leaf 83022725570691) (leaf 109411004637315)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 23641312026627) (.fork (leaf 94018647187587) (leaf 1155085))) (.fork (leaf 15944059559941) (.fork (leaf 42333143932933) (leaf 119691183116071077963448452)))) (.fork (.fork (leaf 43431850270727) (.fork (leaf 81605370723245044522893318) (leaf 9346855575561))) (.fork (leaf 44531361898509) (.fork (leaf 1220629) (leaf 47830836371463))))) (.fork (.fork (.fork (leaf 118209782210711) (.fork (leaf 48929945346057) (leaf 3959660571))) (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 3959676955)))) (.fork (.fork (leaf 88521223397517) (.fork (leaf 106113677910161) (leaf 106113677893777))) (.fork (leaf 29140078370853) (.fork (leaf 55528357437477) (leaf 29139809902597)))))) (.fork (.fork (.fork (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 29140078338053))) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 56628003282983)))) (.fork (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059360903) (leaf 127005875364007))))) (.fork (.fork (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 57727112241189))) (.fork (leaf 89464347826474012186542088) (.fork (leaf 33538124898341) (leaf 24741897609229)))) (.fork (.fork (leaf 33538124849165) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 1433647) (leaf 25841409253391))))))) (.fork (.fork (.fork (.fork (.fork (leaf 34637770743823) (.fork (leaf 34637770711055) (leaf 91277957880799342247591950))) (.fork (leaf 35737416622121) (.fork (leaf 35737416605737) (leaf 29140480991253)))) (.fork (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568007182266614972436) (leaf 134702322573461))) (.fork (leaf 34638307680295) (.fork (leaf 34638307680279) (leaf 30239992635415))))) (.fork (.fork (.fork (leaf 34638307581975) (.fork (leaf 65425170161703) (leaf 93696104730989123407855638))) (.fork (leaf 93696104703966975552176150) (.fork (leaf 135802505322675) (leaf 132386453874649108426571926)))) (.fork (.fork (leaf 35737953542185) (.fork (leaf 136902151184567) (leaf 1548349))) (.fork (leaf 139101174472861) (.fork (leaf 96114251522628260181950494) (leaf 4362592305)))))) (.fork (.fork (.fork (.fork (leaf 54430590853123) (.fork (leaf 124808731320451) (leaf 55530505150469))) (.fork (leaf 55531042021381) (.fork (leaf 98531217821732469624815622) (leaf 118211393151111)))) (.fork (.fork (leaf 99740291233316286277107722) (.fork (leaf 138430640403998419151503498) (leaf 51132458688525))) (.fork (leaf 59928820162629) (.fork (leaf 1695823) (leaf 52232104534031))))) (.fork (.fork (.fork (leaf 52232104501263) (.fork (leaf 61029271330831) (leaf 100949364644900102929465414))) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)))) (.fork (.fork (leaf 122609439694991) (.fork (leaf 139639713815581685712470158) (leaf 132505178546321))) (.fork (leaf 64327672045651) (.fork (leaf 102762974726248130400518164) (leaf 135804250415303))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 142057860602721072089546950) (.fork (leaf 66526963769429) (leaf 140202699579551))) (.fork (leaf 53332690051161) (.fork (leaf 70925010329681) (leaf 70925010313297)))) (.fork (.fork (leaf 7718396003) (.fork (leaf 6644326435) (leaf 15369789635))) (.fork (leaf 16309346531) (.fork (leaf 16309313731) (leaf 57731139264549))))) (.fork (.fork (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 128108474425509))) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854647335)))) (.fork (.fork (leaf 108807751488355205487820872) (.fork (leaf 136905372803303) (leaf 136904835915977))) (.fork (leaf 136904835899593) (.fork (leaf 67627415068771) (leaf 67627146567723)))))) (.fork (.fork (.fork (.fork (leaf 1941613) (.fork (leaf 68726792429645) (leaf 110016824881924623630630988))) (.fork (leaf 148706731317236538923385004) (.fork (leaf 69826438291503) (leaf 110621361578709332567834702)))) (.fork (.fork (leaf 132507192074449) (.fork (leaf 132507192074417) (leaf 141303419347177))) (.fork (leaf 132507057856721) (.fork (leaf 132507057856689) (leaf 141303419314385))))) (.fork (.fork (.fork (leaf 132506789224625) (.fork (leaf 68727329169461) (leaf 139104664461525))) (.fork (leaf 139104664461493) (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519593014)))) (.fork (.fork (leaf 113643749955258445950943288) (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736))) (.fork (leaf 8389615723) (.fork (leaf 8523833451) (leaf 8523833403))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8255332459) (.fork (leaf 17114833147) (leaf 68727732019293))) (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 139105067180221)))) (.fork (.fork (leaf 69827243663423) (.fork (leaf 4243717) (leaf 4276485))) (.fork (leaf 4276487) (.fork (leaf 4210959) (leaf 4260111))))) (.fork (.fork (.fork (leaf 4292879) (.fork (leaf 4227349) (leaf 4276501))) (.fork (leaf 4260119) (.fork (leaf 4276503) (leaf 4325659)))) (.fork (.fork (leaf 4292895) (.fork (leaf 4260137) (leaf 4309289))) (.fork (leaf 4210987) (.fork (leaf 4309291) (leaf 4292909)))))) (.fork (.fork (.fork (.fork (leaf 4292911) (.fork (leaf 4276531) (leaf 4276533))) (.fork (leaf 4276535) (.fork (leaf 4211007) (leaf 4292927)))) (.fork (.fork (leaf 4211015) (.fork (leaf 4227405) (leaf 4243795))) (.fork (leaf 4211031) (.fork (leaf 4292957) (leaf 4243811))))) (.fork (.fork (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4211055))) (.fork (leaf 4325753) (.fork (leaf 4325755) (leaf 4489617)))) (.fork (.fork (leaf 4407703) (.fork (leaf 4440475) (leaf 4440499))) (.fork (leaf 4473267) (.fork (leaf 4473271) (leaf 4407755)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489675) (.fork (leaf 4456935) (leaf 4489727))) (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880)))) (.fork (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11274616867))) (.fork (leaf 11275624488) (.fork (leaf 942115) (leaf 95668786282536))))) (.fork (.fork (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864))) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616)))) (.fork (.fork (leaf 112161460944936) (.fork (leaf 116559507521576) (leaf 11275034664))) (.fork (leaf 14698217512) (.fork (leaf 11275165736) (leaf 15771959336)))))) (.fork (.fork (.fork (.fork (leaf 131952670539816) (.fork (leaf 11275231272) (leaf 16308830248))) (.fork (leaf 136350717116456) (.fork (leaf 98967723868206) (leaf 11677491246)))) (.fork (.fork (leaf 116559910174766) (.fork (leaf 11677818926) (leaf 15772008494))) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 15772057652))))) (.fork (.fork (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 116560447045686))) (.fork (leaf 15772074038) (.fork (leaf 96) (leaf 64)))) (.fork (.fork (leaf 738254851) (.fork (leaf 7147429601283) (leaf 37935634358277))) (.fork (leaf 8246941245443) (.fork (leaf 79791760605869319544422404) (leaf 42334217674757))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46731190509573) (.fork (leaf 46732801122309) (leaf 83417800140907063963435012))) (.fork (leaf 83418980840614172431630340) (.fork (leaf 84023517546404981246148614) (leaf 6107127827)))) (.fork (.fork (leaf 4362575905) (.fork (leaf 55531042086981) (leaf 64327135158293))) (.fork (leaf 103367511405016791359471638) (.fork (leaf 66526963769431) (leaf 106390194929471084095537232))))) (.fork (.fork (.fork (leaf 68727329300565) (.fork (leaf 66528440393817) (leaf 66528306077785))) (.fork (leaf 8523833459) (.fork (leaf 4227337) (leaf 4325683)))) (.fork (.fork (leaf 4276565) (.fork (leaf 4276567) (leaf 4309347))) (.fork (leaf 4260199) (.fork (leaf 10200743947) (leaf 10201686040)))))) (.fork (.fork (.fork (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 10200834072))) (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 95667712540696)))) (.fork (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680))) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688))))) (.fork (.fork (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 116558433779736))) (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 10201423896)))) (.fork (.fork (leaf 15771828248) (.fork (leaf 131951596797976) (leaf 10201489432))) (.fork (leaf 16308699160) (.fork (leaf 136349643374616) (leaf 12214558774))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [3, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [23, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [27, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 46, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [57, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 13 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 51 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 61 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 15 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 1 2 (by decide))), (sz.lift (by decide) (m.bitC 15 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU0⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [5, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [6, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 1 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨extraU1, (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed32Bank.Shared0


namespace Packed32Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x6b302b34059a1ccc0ccd813306334119a00cc1f4dc1e980e9a1b4d05a601a6c3a981a9a054d0ca604a6f00a60f26839340c98349b05260126871341898089b861302134009a1f8c0f8d81e306e341718071be1d8c0d8d02c6866302636018c1e8d074681a306a3705460146872341918091b0c460446802307c3783c301c34361a0b0c030d8743034340a1a190c090dc02183c1a0e0d03060d06c1418041a1c0c0c0df810302034001a1ff40ff581fd06fd417ea03f41df5c1be80bea19f504fa00fac3de81dea06f50d7a057af017a0e7a833d409e831eb047a007a87dd41ee80eeb86dd02dd406ea1d740d75815d065d412e802ebe1e740e75033a869d029d602741c75063a811d061d7043a003a87ed41f680f6b0dda05da80ed076d7836d016d4336a09b401b587ad03ad40d6a1ab40ab5c0568396a0cb5025a0c5ac1168016a1f340f35fc0e68366a0b35019a0e9ac1a680a6a1935049a009ae1e340e35031a868d028d602341c35061a810d060d7820d000d43faa0fd407d586f502f5407aa1dd40dd5c0ba833aa09d500ea0f6ac1da80daa1ad40ad5f016a0e6a8335409a831ab046a006a87d541ea80eab86d502d5406aa1d540d5581550655412a802abc3ca81caa06550d2a052ac04a838aa0c55022a0c2ae085400550fca83e501e561b940b9501ca0ecafc1b280b2a199504ca00cac3d281d2a06950d4a054ae02941c95064a812506256089400950f8a078af038a0d8a82c5406283a2b068a028a864541228022b8785038540c2a1a140a158085070541828082be18140815000a87f903f9607e41be505f280f90779706f202f28679413c803cb0f72077281b906b9782b900b9439ca0ce404e586390239401ca1f640f65c0ec836ca0b6501b20eb2c1ac80aca19640965fe01641e6507328199069960a6402650e328319011970c320432801943f481f4b03d20dd282e9407483b4bc1b480b4a19a504d200d2c3d481d4a06a50d520552e02a41ca5065281290629608a400a50f920792f81c906c94164a03241d25834901494324a09240125c3c481c4a06250d120512c0448384a0c240425e18240825001287f103f1607c41bc505e280f10771706e202e2867141388038b0f62076281b106b17e0ac402c50e6283310131618c408c5006287d103d1703a20da282d1406883a8b06a202a2865141288028bc3c881c8a06450d220522c0488388a0c4502220c22e084400450fc283e101e161b840b8501c20ec2f836101614330a0984018587a103a140d0a1a840a85c0508390a0c8502420c42c1108010a1f040f05e07041b05058280c1074160d0405050c828241004170f020702818143408140b01020e02830101017f0402000287fe41ff00ff30dfc05fc80fe43bf01bf3817e067e413f201f81ef983be01be435f20af802f9e1cf80cf9027c863e023e600f81f7907bc81de06de705bc01bc875e41af00af30cbc04bc805e079e7c1cf00cf21a79053c013cc38f018f204790c3c043ce00781fb907dc81ee06ee60bb803b90edc06dcf02dc0cdc826e403703d73075c035c86ae415700573872e032e4097218b808b9802e07ce41e700e73f0d9c059c80ce43a701a73029c0c9c824e402703c73838e018e434720a380239870e030e408703073c107000721fd907ec03ecc37b017b203d90eec06ece05d819d904ec807607b660ed806d90d6c056cf80b60736419b204d818d98236003643eb20f580759c36b016b203590eac06acc0ab032b209580159e1e580e59032c86960296602581c59062c811606167042c002c87e641f300f330dcc05cc80e607667fc1b300b32199904cc00ccc3d301d3206990d4c054ce02981c99064c812606266089800990f8c83c601c6786c602c6406321d180d19814606464123201181e19c1c300c321a19050c010cc3830183204181819f040c000c87fa41fd00fd30df405f480fa43bd01bd3817a067a413d201e81ee983ba01ba435d015d3c05d039d20ce902740c74c11d001d21f6907b403b4e1b680b6901b4875a035a60568196904b400b4fc3cd01cd206690d340534c04d038d20c6902340c34e086800690fd483ea01ea61ba80ba901d4876a036a7816a066a4135201a81ea983aa01aa435520aa802a9c3950195204a90c540454c01503e520f280729f0d94059480ca43a501a5302940c94824a402503c53838a018a434520a280229870a030a408503053c105000521fc907e403e4c3790179203c90ee406e4e05c819c904e4807207b260ec806c90d640564fe02c81cc9066481320632608c800c90fa483d201d270da405a480d243a901a9302a40ca48252402903c93c1c900c921a4905240124c3890189204490c240424e00481f8907c481e206e260b8803890ec406c4f816206624131201881e8983a201a2435120a880289c3910191204890c440444c01103e120f080709e1b080b0901848742034260508190904848042078270704030486824141004130e040604810202027e00081ff107f881fc06fc60bf003f10ef8837c017c70cf804f8807c43de01de303780d7882bc00bc7873c033c409e218f008f1803c07dc41ee207701b71c16e006e21d7106b802b8c32e012e201701e71f07380338869c414e004e30e380638811c430e010e3801c07ec41f6207b01bb182ec00ec43b601b63c0b60336209b100d80f58c1d600d621ab105580158e1cb00cb10258862c022c600b01f3107980398ff0d98059880cc43a601a6302980c98824c402603c63838c018c434620a300231870c030c4086218300831e00301fd107e881f406f460bd003d10ee88374017470ce804e8807443da01da303680d6882b400b47c39a019a204d10c680468c01a03ea20f5103a80da8e0b5003510ea88354015461950095100a80f28f072803288694414a004a30e2806288114430a010a3801407e441f2207901b9182e400e443b201b23f02c80cc88264403203d230748034886a4415200523872403244092218900891802407c441e2207101b11e0b1003110e8883440144619100911008887840384703080d08828440420382306080208820400047c3fc01fc207e10df005f0c07c03bc20de102f00cf0e09e001e10f7083b801b861ae00ae101700e70f067002708638411c001c30fb007b081d8436c016c380d8075841ac2056019618258005843cc01cc3f81980698414c202601c6183180118430c208600061c3f401f4207a10dd005d0c07403b420da102d00cd0f04d000d087a841d400d430d50055080a8439401943812806284114200a01f2183c801c8436401643e03201d210690814806486092001210f108388018870d100510808843840184302100c1082080008787f003f040f821bc00bc180f0077041b8205c019c1c138003821ec107600360c3580158202c01cc1f833001304318208c000c187d003d040e821b400b41c06803a820d4102a00ca0c128002821e400e41e06401a4105208090071060c4004410c208210001070fc007c081e043700170301c00ec0836001607c3300130201810f400740c0d0035020a8101400e40e0c8004810c408220002061f000f0103800d80f05800180874041a000a030c800480804043c001c03818006804140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd0b0fc582a4414c20b709764c30043e4e0ca70f6d85f6c2db60a471ae085e02599327c10be14d3263eea17c29264c5a243da138c98f938329c3db617db043385e9c62413749860e87b542daa0c9510d84cd263f8623498be187c0c50812d498b9c82c926a930c010b8a88c24188e0ddb059d82d1c3d8e08b5064682d0419c12a498fed87e9a649316cd070f489261bb617069e24c31f41b392c498bd882d4c1c8a094515704a1263ec616b29824c3714178a2ee09fc4c39142f492f898bd882d4c150a16850bd24ae26128a1eac99c4c5fd42e6523898fba8b6c27b130847072387b6c3fb608670fd38bc8263130d75059f48626183a17530f818320c1aba0a330fb68f2c265131ff30f4548a2612c2081d05a983914155a17a50f8482f141ca20ad3058185ccc18b20add04314ac263eea33099a8483072461308f51ce84f4263e160c0b040d4d4263daa16d5064a8a42610aa0d5c9884c211c1c8e1edb0fed8219c3f4e31209d04c5e0c1b392a0985908228411012209840e82d4c17da0cad056987e0c178a16d918c087ecc3e7a0e129bf8cee043f4d27f1855585e9277e31f950faa4afc61a16170b04f987fcc17161e8b16c8497c62f860a7514f8ccec43e4d31f18bd882d4c3e5a08ad1c7882dc46f620b8b06d9827cc15160b9b05d887fd43f2538f18bd882d4c10920b6d06d882b4c7d420a8a93b8c20042f620beb0ff58206c13e61ff3060587bcc17161e8b0f85836c41762084905b8829441c122b909538c30745d6228b09138c219c194e3a809638c7dd4446134718fff87c6c3f363fb09438c7ffc16360b9b1fd8c59f42f252fb18fee835726f6317b1179882d4a776308fb15d8c376c3ff533b18f6d8231a47631f7518988b6c63f2a16d49ad8cf9844b6330d1064c4e6c61cc20c3905484c6c612820d1490d8c29541ab93eb1853082a425d630a4704a385f6c18760ca70b7d8d5824563323106534f2c615260c430f394d2c61002081d0ff285bd251631ecd0f6a830043d9a35309798c7cb4115a2ae09398c211c148e2b318f6d85f6c10ce0ca71fe84b4c63daa353193b0894c6152a17809c98c25441419293184f982a2a62630847052387b6c2fb6086706538de0274630a3104404a8c62fb60a469918c5f6c19f5223191b087b6c118e08671bc08329c2fb60cfb052389f427fa31fc3182085f0a6fa31f95066a49f46183a3e61064c8a74455a209bd066a820f41ab925d18f668e7462e2a1ed494e8c30047cc20c9915688335414ea0cc1041085e0255a30c01060e8215418aa2cd186ae821a42f0124d185a9835cc16e60ad29868c3004183a0ba906d48dd461aba09e90bc04ed461a161f0b04f98302c18b6081b18c887fb24aa30c011f30832642dd221518bd485e027ca31fb1059285d4c15da0d8505c2833c43de2082904f24b146179a37e09a28c200415220c9106208270411012051868582a2c5e212f91840e82d4c2e3a1f1d05694ae46110209c10f8848e4613fa0bde9ec8c37f41c1d2d918bd882ec41b620d0914c8c212416e131918bd882d4c1ada096d1b48c2dc42d5a0ad29d48c2d4c1ae60b7304d28369415a63491862d8256c13e60e0b068582a2c10962f1185d88e4441b6127118b6d82f6c10761edb0bed830ec3e4e0a6707138de02722317b1064882a442f120e0905b84b846400217809b08c5ec416a60b8b062d82dc415a608ad05518ba82682309e11208c318416e1381184b68bb8250231f751bc04c0462f6617a49008c30e477c13fe18ff68bf8677c217ec9bf0c20ec6a0223e09df0c5ec4192229e1054848f862db60bdb0f6d85f6c1b4e0a6718904a78614920b0905b8487863db63ee186d38254a5dc317b105a982ab4195a2ae185b882b4c10960e0b04ad4b38614120c089a70c32b415a524e18600830747cc20e2104f48fd864a420ad497b0c34cc1b660ad293b0c30742daa1ed504aa8948246c30c1d0fbd87c9c6ac31fc30be18e5867cc20c9905ee826f41ab93e61859285ce4113136618b6a87b542f861fc31930c7af41bba0d5c9e30c7b6c3e4d2c618f938329c3db617db0fe38219c2f4e25c09fd0c22b43e5a37a185b882db415a53ba18bd88372417920b7091d0c22543da93da18b96839843fda21a10bea4e6862e5a1fed05ea88686708217ea9f50c27cc18b52ea1860687fb411d60bf30bf54aa861a4a09e49950c2fcc11d522a185a9824343ed608eb04f982fcc18b6179b056985f8c3f252f21860e8ac842ea527218f6d8219a76433821060e4ac861aa60953058987c4c14660a6306ae49486192a0d5c9c90ca88440423121860e85d4c1aa6095307318358c74432a4105194a886183a0867053387b6c2fb60da706138e0861aa6095306b18ed02404317530fe387b6c1b4e39c093e0c30741aa6095306b18a502478317a506e282dc25b8317db05ed4d706152a0ad492e0ccd042ea539c186a98254c1cc6274090e0c5d4c3f8e0c270f6d85f6c3e4e0da705338270c1aa6095307318f502498317530f938329c3db617db0fe38219c2f4e314093a0c2c4c14653b418f898357256831f0306ae4cd0612a62d411ea0c21cc14652d41860e8354c12a60a6314a0c5af41ab9314186a98b9047c831f3305194b906183a0d5304a98277454830d1306ae4c90613ca1f4505194f106115a0a0c9620c23b4139134418f9682b4a48830c55066a4e10617e6086a9420c290c1ab93041860e85d4c3e060c831a404de063f862b810be14ee063fb60e4695c0c290c183a175306ae85c0c12860a3292c0c250c73030c8305194a6061926095298c0c5b141ad216d89f40c390c1ab92e81860e823f412fa0d5c9d40c30742ea61fc30be18220c1506348186ae8310c14653881840085ec43ffe0def0fcf821fc72013701840085ec414be167f1c804cc0618020c1d06d482ea470013501861d8389a4a0316e90bc04e40611020b710bf9884063fe61f8a9f00c2c942ea608f30579828ca74030c01060e8326411320da905d4833a415d2380186ae8a0062f020e271000c30ec1075) (ReplayFast.packedGroup 6 0x16990f6c4d756108e1edb0fe38219c7c02273090eac376c16cd3ed58549828ca5dab1fff063f837f419bd3ad590d882b5255ab0ae906ae4cb561b521780916ac5b8416e13cd58bf182b4a59ab1edb1a6ac5b6c2f0124d58f6d8281a71ab1edb0fbd4a3563ef61edb04434835613e60b8a9faac2b4c16da09489baace55476a9275592028d55276ab0a7d06ce4ad562d9a0d5e99aac5d4c1aa6095304b189d026aab2a0904004955615720c789caacc55410392955862d82b4a62ab0a19059e820627cab0e5b12684b956198a0e589b2ac211c3f2a08d49d2ac8e2444aa2794992ac7b6c3f8d225584238f1564e423e00962ac2694692224d0922ac5ad470ab1fc3142ac2d1c1bb608a6902ac39543ea93f9585198250c1785379593908369a4f2b23b111c487f1c3db6084691cac2a44192208611de44d65613e60c5b12684e656168634c894cac7c2c57e20c0b040d85fb25d2b09491b4ac5f1415a526958fd882c941a9208c904f248a56183a175306b18398c690124958fd882c945e2a098d05448222413c92f158fd882c941912098904f24ac562f620c1d05a9830e46eca0c85054285a143d0a0985047785fbc11a629e506d387e9c3db61fdb0fe382bec19323e610654825a42dd209bd0674822bc1aba0d4f0bfc82d743f520cd905e7830ac13e6092b054d85e8c137129e58ba98354c12a627c10731821cc184e0a331572c5f6c14cd32e58fd885a344992088c9672c354c4f82176306b187f1c3db61e7b0fbd879a4193137658ba9838446b4a3ba506a98254c4f82176306b1821cc3f8e08270f6d8376c19760c7b0fbd87a1c2f0e08470b6385a1c7cc23a010b7488e24132a1fb10ba98f9446e523f850516824b419193ba586d387e9c3db61fdb0b6d87f1c6b0935a5935287f1c3db61e7b0fbd8369c19320d530bb18ec124d4b0c1d13e08369c174e17a70fd387b6c1bb617db0fed87aec150e0867055d87b1c14f60d87065382bec1c8e0c991f3089384195209690b74826f419d20d5d06b187ea417ba083d0fe1859d4128633851ce28237c100217b10ba98f94414660e330f9b8d7143d4209a10fcb87f9c17ce08910bfc82114500935c5856f8383c498939c5840e82d4c18460a23049185b3c175e0b2f0b6282fe4108a1f7904dc85cac13e6092a9262c247c3f62175304b7828cc1c663f8504c682eb418120b891ea287f3a468b081b0ff64f516155e08010bd882fe4648a08810f9087e8415220d0b1402827cc188a0b8b05b84c9162f620b530bf987fcc3f160e5b05b882b4c188a09c51a424fe163f620b250f6885dc41512088915504ce163f6217530516824b411193585857d8d6c24b0b0c1d1d9082e9c3f4e0ddb0fed85c9c15f6268586c182f7419312a858f858a01418160b730b5585e92690b1ef30bf9827cc3fe608ab072d88fe27e0b1ee9044982be26e0b1fc7067d8d6c2760b0d630f344ac1617ba1e689982c3004104e0e2706ed830ec1c0e083b1f0285e02620b1683072c4841654620ca69f02c30041bb208210f6c498163e4e0ca70f6d85f6c3f8e3c058bd38ec82580b09f304554d0161102240584f987bca700b16b305194a01616a60d0b0f85827cc18160c5b0b558934415a609c50bd248fe649a217a49efcc7ffc13fa0bfd0f6f497e62dd21ee916684a7e62fb60c2698fccc4a42f4d21f98f6d8271a7df308010bd88207416a61ef304858322c17160b4b0565830ac3cd60a1b068d8266c18b60cdb129c85fac18360bf307058292c2f96086b0b4d82d6c3d5638b916dc82dc41c8a1f0917dc82b4c12da0bc50fc187ecc2f4a0db50b6c85cf42f82097906ce87da411020d031c2c4bee6103a0b03062c830d42e661eb90b6e8203410c52db984008207416a60d6d06e28b2a459720ad304a282c0c18b20c3506a085b7411020bc117144b2e6103a1f831e9c87eca717317b1040e82d4c195a0aad18248c64415a60b710fc187ecc59523d3986da85b643f1a29a8929cc5ec416a63f291a1c8bb6414da0bed065682ab460920ad305b887e0c3f660b8d16544d0e62f620b530b9682fb41ada096d05b882b4c58920b0318ec8302c14d60c3505fa837d43e12173306a58382c11b531d984a587d6c67121f08976cc20042f620b5311cc888241ada096d18c882dc415a62c4905818e16411020b691a548856410d60c6b0535859ac17e61ff306058382c19561e9b04a587d6c10562ea890acc2074186a08351b0c87ad42e661fc1066e822c4162a1f0905d587fcc1c953859840082aa418b21fcb04158302c1c16094b0b3587c2412820c3491ccc20042f620b531574837142e4a1f250b6282f1460920b71050982b4c17da0b031df4830d4106a1eb504da8ec6414020a510420824c43e1216b1052582fcc2d153b198400820743ffe0881120c8d8642e660cdd06ce82c54197a0dab0f3e82fcc2e353619840e85d6c3eb61ff3060582eac3f960b150b6e831624833081d0bac85da410b20d9d0fe58337418161f5b0b994efa61002081d0635829ac2cd61ff306058382c1996094b0fad820ac3e121733062c82b743d7220e89574c5ec416a637a905b882ab41c8a0bed04b682b4c16063f689074c39043d513f69953487c2414960e4b04a58352c17e61ff306058382c19561e9b0fe5829ac11b617a5062c830d42e6608050f6e8218a54d3081d0658829441ca217a5065582fcc119617cb05ad831642e660add0f544dea6103a0b5306b68b2a417da0cad056987e0c3f6616d906da8a6a616f208bd0709486a63ef6083b12a84baa6155a22890722832c43e112aa98bd8837143e4a228905b84b2a61ada09489a54c20042e420ca104404a2a6164a0a830662835627e5317ed06b6884a26e5317530fe38309c43821edb0bed8369c14ce095306a982c4c7c812929853e8f122625317db0653484a63fda38110bf64b8a616a638291a7082074705224d105f682fac13e61e6b050d89f227053081d052d8396c17e61ff304b58386c4f933a0906da4ef26100217b104f087b8411021ef30bf9827cc3fe6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ffb1bfe4a90e164a0c1d0ba98348c3e463f831221c3394635a2843865385f6c148e24409fc1cda0c7d061edb0f7d8a60c18f2247d0ffd8301c1bb60c3b062387d1c710529838f83891f42fb608069f41c2c1c69060c789b41c229c194e0ddb0bed85c1c168e0a471c41831e26907084706a38e20e4612170d0b5a4c20e18021fb10fb0823842f02330306048f1f43d7533038f66839541a62230905a6887e4108d390385928d6745efa1ee505328c6b47e1a1f2704538329c3db60ddb0bed87aec3df608c70fe387fec148e347d061789ff46ffb343d1e0e49ff618021fb10fb0823842f020c0916fec2d242e923a1d062a829d253fb0c010fd8830742ea60d5905ac8fab43d3209ad06d6828cc18120b43067682d2414ea36ed062a835742cd2178097bec300470fa0c2f0b8a8c9f4635a3f0d0f938329c3db617db04338291c6cfa1f610bc087b3440a9367d8ba98fab44ada09ad05194c9f67c0208671e3ec7b6c108e347d8f6688c2248fb346d06ac4e1f6487a27bd144e8c6b4194e17db052388c224f7b0b25144e8c6b47e1a1f2704538329c154e1edb06ed85f6c3fb61ebb0f7d8241c158e09c70fe38219c157617bb0ffd85c1c2f8e0b67052382e1c3dea09e51b9e88e8464b9373d8fd888cf41812215d04688f972467b0c010fd882c94183a1753049289a543d920a25051987a642d660d59072c87f743ec20d5d0bc0825541a99343d941e83072487b2b9d144e8bf72507b0d5905ac87a6414d23e8097eec30043f620b25060e8c6b47e1a1f2704538329c154e1edb06ed85f6c3fb6093b0f5d8241c158e09c70fe38219c157617bb0ffd85c1c2f8e0b67052382e1c3dea09e51be885d543e2a089506ae85e0464ba3e5d10ae830243d922695056487d34177a092090aec23841b113e5d8ba98274411c20b5912b685ee47009325d97ce827443f620b250ba982bb45f3a0c090fd6820941166255497cec5d4c11c217ad12b6828ca573b1fb1059285d4c513a24ed18d64d6763f6217530516834b43e7e0e2f0b8a8ba763e6a0d4705a387d1c3db60ddb061d87bec3f8e08a706038f472713b16d10bc04a2767c02086705338399c3db617db0fed85fec3e4e0c2705fd8f476743a0dc2968ec7b6c2fb6086706538a4767c0231ac988ec29a411c60c3c9f0ec30742ea6094305218e0d2743b0c1d052182d0c79d9221d8510829d2783b0c0106ac82d64603a1e9906348f332603b0c01060e8270c3e4e08a70f6d8376c2db61efb050387f1c3ff60d5905ac87a6414d20c6905ec835741bd217809b76c7ec4183a0b490ba4829d41b7a1e729e76c7a641aba0a69072c493b63e4e08a7055387b6c1bb61fdb0f5d8219c16ce0b871ad6827941466092512b6823841811256d9fea8f9b41bb609fb0ffd8f9327cdb0b250ba98261c114e09e505398270a64db0c01060e82054142a0cb49a36cd0d43d31246d845d87a4270db177505218370a60db0cf505b082ad27f5b0d591f0089c842ff527ad868587c2c13e60c0b05c58206c76a217ec9ad6c26b4509125ad8b838376c11f60c9898d6c5a0c11ea1fc29f56c23d45d5b17150b41891524d5b081d05a98388c2de932ad84e68dca2455b080105d8892b418821f109256c5ec417620db1052885e2416e13f2d8b8587fac5fc1372d8fd8830242fc2292c9596c20042f620bb106d88fe34138221349296c7fb4505a17ec9496c7ec4164a0c1d0b6d87aec140e1fc706048c3441aba0a25072182f62585b081d05a98308c14461f929416c22b43e5a3e0c9016c7bcc2fe609f30ff987e2c40a13bcd9ee683572579b0c6905ac4cf3610220de905ec4f7363f8e0c270f6d85f6c3e4e0a671f0082f0a439b0b2504838221c3df209f90682832e2559b0c690fb082d62459b0bd91e66c20442f012ccd841882dc2699b081d0411823fc1b3928cd8f7985fcc13e61ff30fc588d326e9b0c1d05e18370c7c020cfd141a48d3615160beb1f4687fb26a9b0c010b6d87bec140e17810b4c8f8127c9b1e9906ac4b93614a20b709b26c5e9412120bb09d26c2944549b0c3104404c93613e6224d854582ec2789b1ead06f64b1361736085b04f98382c3de60b8b06c58fe361762373506d84de36164a1753043385d9c7c020a3304a187db4184a1e7292c6c2c942e8a0ad10b3c4c6362ea63e011fca4fa365b2217ec9746c2e6c5a1a1f9a9346c214c18a62a8d86f182a8c15a5228d9f008de02791b1fc7071387b6c187621a89c46c30742ea60c0305018370a7e1b16db05ed820ec3db617db061d87c9c14ce0e271d404b43613e61ff30ff587fb42fda310d8556832b47c1b17b105a982e2c18b637a09d06c5ec415220c9105308292416e12c0d8f7985fcc481b09f30ff98342c17d61f8b1ff04ffd613aa0beb04f987eaa4feb0c1d0ba9827743e660ce291fac24143e5d3df58ff685fb4155a0cad1bd04e7d62d9a0bde94fac7db43ce531f586ba87f7a43eb24d50f934fbd62ee60da5050f82ffc15fe2c54957ac2f6c65eb2ae51f0048bd6114a0aa506d28d3d649a23485062d8256c13e60e0b05458bdd6109625749bbac5cb43fda3b7585f587fac13e61ff30f798b5d617161e8b12bac20042f620bb106d88254416a23334973ac7f1c184e1edb0bed8369c14ce3354913ac27741ab93c75851282f6258eb1f0b14ca8302c46893875840e8307416a617530bf98282c3fe60e0b072d8246c15a60d9d0f59828f4706935b5850d827cc163539b58b4582fcc1a5531b58bd882d4c17aa1fd50584832b46d2a0b70955ac20042f620b5305698d21418b6095b0440827cc1c160d0b042588b5419213735840085ec41aa20e51199ac22042fa20b709e9ac20746eaa0a189a9ac2dc43fa20db09c9ac2ec468a20db0989ac5b3411ad21358f88838243ea12e35860482ae415a20c789d1ac219c50212a35860d8382c3d5522358f9a832d41b5a0ce09a1ac2d0c2eea0dc29c1ac28cc506b0d5d14fc8299a406b3855065a4ff56164a0d4307128270c13ca0aa70fed82e1a47ab1edb0fe389cc25bab) (ReplayFast.packedGroup 6 0x17970bdb8274c6ed617c30fe18b1ac46b61edb192d48d6e2db61fc713e08dfc44355255b859285d4c4f2a0917049b8374c6ed608850be187f0c4036325b8600830743ef60847059383264113223090b6a82f74137a0e2119808360a4f371f2104404ee6e18021fb105928846c2f220c5106f882fc411ce1ed705bb87dc411ee24d11a4282f3418b6095b04f98382c1516084b144d87c147f1a17d6944dc5d4c15da2e2b0be187f0c53ca0da705d387b6c1bb61fc7043387b1c2f8e3fd1114a82a341966086c908dcbfac103e1e7f05ff8986e179a0b25150dc22145c5617c314f28369c3f4e1edb0fed87f1c6a55301b8fe882dc240371edb0fe38d2aa5fd71fb112688d21418b6095b04f98382c1a160a8b04258a3ac2d4217f10ff887b9c19ae0bcd197589bae5c5617c316758a79265d70b250f828fe342fcd2ceb86d387b6c3f8e08671bc04a3ae100217b11ab587a84134217109bb5c7c9c3db616db15b5c7c9c194e1edb0bed87f1c7355356b9a358b1ac1c9e296b840085ec4164a3f8d06d882ec43e5e0d050fd7830c43fa22e4d04404b1ae110a0b249a35c92ac7b561fc7071387b6c18760847041d830043d9a3bab8f6a85b54152a0e550bc04f6ae65560e1f1f5587b34635539ab8523886aa5357083106d84c6ae626221ab9698830027d5716db05ed87b6c2fb61f2705338de0265570bcd1a558329c2fb63c049a55c8cac2f8524ab864782dfc179a26050be188cac3f8e1edb06d38354c2ec63f8d071748cae4f821fa70fed8d4ae1c8e33089295c320c3e063e1c9495c3004183a17a90fd48dd425c5724c11c648b1847b993a2b849e8367254570c1d04338299c3db617db0f938309c56821fc29415cf32c2f49302b840085ec41736085b04f98382c3de60b8b06c582dc417620db11ae5c2944746125cb85a982b4c18b609f3054d82e6c18c60c529b65c2f34624126cb86a187b6275970d9d05698386c3fe60e5a9e65c2ecc10a52ccb8bd882fac183609f3070582e2c3d563f8905b84bd2e17d638f106f649d2e649a0c5a9da5c5ec4115a1f2d141682dc45f2217c515f94952e3d763c6104dd836ec2fb60c3b06138259c5495264b84b38ff4274970d751cd84a92e5d023fd09925c7bec140e2dd49e25c5b6c10761edb061d87c9c1c4e2e810fe14812e128a0ad29fc5c2e2c131625749bc5c207415de17ef17c4822ac155609f30ff98286c13961f9b06ce88a2c1831218b8f518314c5d170b9b042d827cc1c161ef305c58efca45171f3d04294f22e103a210b04f982a2c17362c2d06ce8386c12361ff307058a42a4e1717b106f985fcc17e61ff3051587e2c16e209e106e285b6252171f8b0505895d24217081d0f7982e2c1436257506ce8362c585a0e0b042d4f02e13d60deb04f982fcc15160df30bc5895d2401724410bc04ffce779a0c1c97f9cf8341bd937f3872a833524fe7095105d84efce1b16257495f9c2d4c18b60cdb0fd982b4a5be71fb1057687cd4196a1e890fd64c7ce168609d890f9c31542f013ef385a1837625de70c0105928307416720b45147982ca43e52168f05c78293c6cc60e589479c7ec42ea63b531d698cdcc145a0d2d0f4f825fc5d39337386008307448662473060a8285412be212304708b9cc3db62c729739c2c9415da0d4705e387c9c3e6a31ad057987eb258e708671f008c64a48e70c010fd888acc2f2208510bbb8aacc77661f951cc94eece164a0c790fdc829a443661edb0f9385a9c635a16f305798338a43670c1d0fe38219c1aba3e0113988bc8a55670b071d3185c1a45670c010592830742ea6263318d683394513a0d230f918e74c46660b0718e987b6c3ec234d49199c300442660879063485e0413a216db0f6d832ea42670c1d0ba98348c3e460c789319c30043e4e08a70f6d8376c2db61ffb156685e0248670b2512218a10c635a3bd31f008219c3db6084712204ef4e183a1753069187c8c7826170706ed8311c488139d384708f04c63a70b0714c187b6c3df52ed38ba982bb411661fac9d69c30742ea60aed07018240c3fa61ed31c468229c1bb61ffb05a385f1c1ab21f35047087eb276a70c010fd8830742ea609f51fc98297414060e03048187f4c14ee388d0f938229c3db60ddb0b6d87aec118e1ffb06ac87d8411c217810604831543fc208749fc9c3004183a20e30fb08238451c63693060a8257c19aa0847168e8291a73270b2506728c64e635a0ca70bed8291c19a93693860087ec4164a0c1d0ba98a44c19ca31ad0f938229c194e1edb06ed85f6c2db61ebb0fe38249c148e311d1c8982c8c2e4617770bc08cc0c181139139f918307252270c1d0ba98d04c1a460b230b9187c8c2eee2c130f6d82c1c782709a9043c4b04e2db630829a09c30043f622ee30f938229c3db60ddb0b6d87aec3df608c70fe387fec2e0e39e30bc0830245bfa2b9c9cf1c30043f6217910428826a43f712ee398d68370c7c02086705338399c3db617db0fed85fec184e0bfb1d0e4a38e3d3e097f1ace4838e3f620b250ba98b58c145a17b70f4f825fc5d5a0ce51c814b58e18021fb110918dc8c2f2208510bbb8ba8c78c636638bfd87fec74c71edb06ed8219c114e291c9e31c2d6414d22fa30f6d82c1c3e4e0c7906e187d8c7c392fa3860e87bec3f8e08671a1e835747c020dc31f5689cc4114e0ddb042a85c1c3eaa0b0d063c4ba8e164a0c1d06728c6b43e4e08a7065387b6c1bb617db0fe387fec148e0b5905348fc8e1aba2f23842a833526e470c0105928eb0c64460ce518d687c9c114e1edb06ed85b6c3ff62bcd0bc04848e18020c1d050a8257c64da20351e2a8351a64470c0117e182d6418d217810b6d82f6c3db617db0f93837ec48f92fc38600830742ea617fb0ffd8201c3db60ddb0bed85b6c10ce08a70f8385e04635a16d106348f8041a4616789d61c300413022a4316a18a274635a08a715d882c943e4e1edb0b6d87aec3df608c70fe38219c2ece3e011b3e8299453f92d4385928339410ca31ad1f8687c9c114e1edb06ed87bec3f8e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f8f860082c942ea6358f05b287e94198a0a3318cb833b44439358f8fd8830741cb20ba918688357416aa0a750664824824d1f0c010fd882c9416862f0f0f9387b6c2db61ebb050385e0418121fe106748f1d25e1f0dc306be8dd324e1f0b251a07839942eca3e011e9b8219c18ce0a6704b382d0c3db60ddb0bed830ec7b9a17fb070382f6c1b760b59135b8c34417b1340f91fb8a4dc7c6e0bc30fe187b6c184e0b43067e85fec2fb63e1d06fd8d29a47ef0c010592830742ea61f27045387b6c1bb616db0f5d87bec140e08c70fe38219c2ece17bb0ffd87e1c168e0b67125b8a6dc60ee0b431b3b82d641b520ba9186885e041aba372d05ec835f410ca0e2517ce828cc2d6a16b310ae87c341b2936778fd882c942ea61fa504628331418120a3318cb833b43ce6094d053a4c1de18020c1d0ba987a645eae28a904ac828cc1b520ba904a1833b42f020d5d05aa829d2536f0c01135b87a645eae09590ff08cb524d6f0c010fd882c9410220c110bc0830241b523156925bc3004164a0a6505b28356416b21e9906d48c344168622cc959bc7b6c1bb608a7149b4f4de7c022a37073387a643fb60bfa949bc7f1c10ce3e011f1bc307417861fc3055e8e8de19fa0d5c951bc2c942eca3fac911bc2c9468ae1752961bc207416a60c5304298268c2d4617e304098eb2a5faf081d05c587e2c13e61ff305cd8386c18a6085304d18204c1b3939d78f9e8367253af0963043c4c75e12c60a3290ebc2fa43df13ed7906a82faa5daf17b11e6b82d4a4daf2ad70bd84eb5e147a0d9c956bc2e2c1696094905b84f35e2cda1e6d15704d35e3f620b250fd285d143ce60ced06044fd5e1092176c97abc7ec4164a1f27045387b6c1bb61ebb0f7d87fec18121e9904628356252af1f451ad64c55e118a0b5890abc2d4c70ae0b6d102585e924caf17b105a985ab416120ad30fcc82f1415313457867987dcc146538578bd887e2418920e491a8b837b25f2f0c1d0ba987c0c1906383495cbc23841ab133979f0e8ffca472f1fb10ba982bb413120ab30fd64e65e2fb60dfb0b4c4c65e2ea61fbb04338272419da0a32934bc286c1c36091b04f987fcc1c160a8b0fc58282c7f19389785b88a25e1c8a3097845687c22412f0c1d0b6d820ec3db60c3b0f938389c1aba1f7d0f8187f0a5a2f1edb19254d45e2f620b530b76822b43e5a2e9505b84f85e16a60ad30f5682714188a17a4950bc5ec416a60ad30f5682ecc2e1217a4920bc39242ed9381787288a05e460e0bb0980bc2d441762090d17f3cca842d1537e78456825441c193be786a98b41c12a533e78f7985fcc13e61ff305f58979e1cb61fed11b385fb263cf1fed0bf685ec416a6166d0f368da4275cf21e110e64ab9e1bb61ec69973c5a0c3f86285518364b39e168625f09a73c5ec43de617f304f987fcc1a161f8b05488d044192127678bd882d4c49a23df499b3c7fcc7ca923678bd88fe8416a52d67926887fb449a231910bf64a59e2f620b530fe6820b413d92e679f9687fb26ccf0d0b1aca89eb274cf09cd17158aa1c2f8624a71fe84b19e1b9a3ba704338a8ac3db61f131f704819e2ee63aa70bd28b014143527a791ea8211a774f0dcd15438bc8463f22a4a9ed3c20ec6a0234269ad3c5dcc2f4a08ab0555827cc3fe60a1b04e587e6c554e3d349d53ca4a410392aa7840e8de2c15ba0c529e53c5e94546a1fec9a53c7a64515124a79bca8a792714f392711b04a29e1b9a09bf072782ffc69e92f278bd887bcc2fe609f30ff982a2c3f1632269e93c200417620db105a88e8c2724f1edb1d1a4a49e3e4e0ca70f6d85f6c3f8e23c69b13c2c6c113609f306058fe2a644f0bb106d8820c412a20b709a13c5b6c17b61edb0bed87c9c14ce3fd09fe3ccb6c46c21edb04338ff44194e17db11e3c33ec7b8f3e611495832626b8f0c010f8a821a473f60cd498e3c30044bf20c1c9f63c20042f62258716638cd1c1b2216710fdb825dc7a0d2cc78bd882c943ce21f9706ab85a5c11ae24d10f828316c17ce09f30ba888932668f0b2516a382214143d2d4785928e51c110a0e4e9ca3c2c94428e0885057f4851e164a08851a234b91e2f86252b0fe14991e18020c1d0f938329c3db617db0b6d89e1a688f0bff1a428934418b6095b04f98382c1516084b14b549e1e3f8e0a470f6a85b543e2a089506ae825542f0125879903826fc143e08d70fbb8393c17fe0aff1a7a49a1e2f8625810fe14aa1e43f617529943cfc1c3f861f2706538b1843db617db1ee68219c2f4e3e7a9f83c93043e060c831f0e85f0a760f0a910fd083184556923079cda836e27a0f274b12684b41e57f60c1c9a83c30742db6083b1e2587b6c18761f2706d38389c2f860d5311fd8254a640f29fb06428285c146e17f70f778207c69ea1f6e9803c30741aa6095314bd8291c2fb60ca715fdc5f0c3f8623fb8b5e889d27bf70c011f30832642f5239fb871085e0253f71753127d887ee3f8e0c270f6d85f6c3e4e0da705338cbee2f861fc306a98254c3e663d40927dc307474f61edb04338f5ec2f4e1fa70bed87f6c194e0e471b304cdee3daa32610b6a4f5ee1aa6095312e08a5ec420a17c294bdc30743daa247b0b6a4f9ee183a175306a98a1ec12a53a7b860e8211c1b4e1ed50b6a8354c12a6247b8bee836f41ab9287b85b18258c7441207b859287ffc4a761eff072b8255c2cee1e770bc7837bc17de1f9f063f85dfc1bfe24d11a4282f3418b6095b04f98382c1516084b14ed892ec3e0a3f8d0697492ee58a21fff1fc6834bc2ec60d5306d387e9c3db61fdb0fe38391c4355233b90ed87b6c3f8e310910d5494ee42760a6f054f8986c1abd213b911d8321411de261b050f498ee10020bb106d8835445499223b85928a0ec3dde17bf057f82f345435283b840085ec447b60d9105c8825dc49a20c5b04f982a2c136123db9dcd8936c11ae0e4f05ff8e76e690a29db8400834844f3521db860087dec108e08990f6a85b541c422530996dc5b6c10761edb061d8389c46c124db8ba982f344ab6) (ReplayFast.packedGroup 6 0x16ab0f55827cc18160e0b05c587c2c183620110bf65cf063d962d7f04e558f061932292b044c5f70617160c5b16b35b70618023dfb0bd482d3418421780a2e0c96b410f179c18fbd82bec3db61fdb043387e9c2ea609cd1ce05fb061926177523205bb061b620bb1061c8d142ad831fed0bf687cb4115a2ed6ad60c5fcc420233e6a560cb45c3e4d72c18f7483572a58317530fe38309c3db617db0f938299c73021fc2aa60c2a2c3d1609f30ff98316c3fd624d112965c306ee8227f2a860c2e2c109609f3070582fac12b624d10bf65dd062f620a8b0b45827cc17e60b8b06b5823ac16e216f51bf358d063f6216c90fa487d32ba8317b10ba882ec41516168b04f982fcc17160d6b047582dc42dea3c40a8a0c2ba41c860b191c6a8c92abc831fed14668b67a9c8308050bfc8373aac831f7b1598833ea8c832e47292087c9c1ca61edb04b18de32a4830da70bd3909063db617db04338329c54dd4c4185d3889242cf154418bf68be7c151544418f65921041395584186ba8b1d47361484184f987fcc17160c5b0ff589d9aff0309a30b518b7badf031ec104d853e063de617f304f987fcc17d61f8b072d89d9ad7031f17046f87cdc87026381848282f7a87033ef5163a830e415220e610baf5d60664aa1f7aaac0c2e6c3f36085b04f987fcc1c160b8b0ff58362cdd022d912f405fa06100a23f4af40d3a042fd96e818ff693a0652ce17730fbb8fbd2cd030c271ccb8cc12f503081d042987e4c585a1f5d063154a061002081d0714824a419b20cf6b640c35cc16e608a505528269469fd448191568acb4110158819cd89a2061a161f0b04f98302c17160c5b1e8f5fc063e2e1e6f04ef82b7c11be1f370be482734cc017b0186d88a5fc17616b018b629d8041516168b0f45827cc17e61ff30f7582aac3fd6206f0bd259406108a306ea280ca76c16223fc7179f8226419321fcf0fa78c71c100a08450557938062d8a3484bb00c5fe41c620db0b300cdf84627e16752600568062d8a39dab500c342c3e1609f3060582e2c18b6081b0bba89d9c2ebd4c0199568ec841b4e1fa70f6d87f6c3df60a07057d826642d324000b000c2b441b114001864c822647b8e2f3f18e3830e45dfe0ac507078247c3e9e1fcf055782fe4108a3485175f8a76c457d2eff87078247c3e9e1fcf055785b1417f208451ced8aefa69ff2ebf1d83493fe15223eb104308aad261ff081d1d538f4d46a3e0853060c82b7473ad2b7f84b0839143e11237f854587a2c5aff09f30ff982e2c72ff1feb17334a5fe100217b114d58d72c16e12e7f84e682eb45e4216b310ea82e9a64ff09cd189f489fe16861ed89e3fc2d4c6f7e1fed0bf687cb4505a38f104f98dec4115630109bdfc229469e927bf86ba8b91c2ebd2bbf9a428bafc192222bf05708fbcc3e9d25bf849982b4a737f1713057c4a6fe183a0d5304a982d8c76812ebf868587c2c13e60c0b062d85aac47f122bf840082a4419221ee1125fc7e84110138bf9d37828ca517f1fb1059282494184a2e34979fc3004183a0899064c82ba419d22cd0919fc354c12a60bbd17d84d4fe2eea340f047087d844d1d313f9bcf8b8fa427f0c7b0f438f9425c7f24df066f8ddac2f86235b0f6d8211c3daa0a951ff74d0fe3f621753126f828b41a5a09d30fe489d7c6dbe0c01130287f0c2f861f031c6f87f1c3db61f7b06a38369c19322ce50ba087a54116936df930287f0c45be1edb0fe38961245bf0c1d0fbd82c9c4d0934df85f08fbe249bf325f13754e37e183a27c106ae87e9c137a1fdb057d822624ebf0c1d1dd28354c12a6205f0fe387b6c3ef61f27044c832643f8617c304de836a42d060b83198085b045629325f8600825bc50be34ab0fe387b6c108e3baa942fcb8ac56d6096e902fcb41c456235b097cfc27cc6219379f8b6d820ec3db60c3b0f938369c1c4e2cc896cfc2fac68de1fea92cfc2294154a24d11a428316c12b609f3070582a2c753f084b1fc64aa7e1bb6097a994fc2e541bb61f869e4fc200417623a4d06d84927e2f620a8b04558d932613f173d0bca4827e3fda17ed06568e3c26e3f17b105d8836c412a22990998fc35d45a3e23949e8fc206c4ecd2d1f9e8487fb26a3f0e1b0fcd8a07a723f16db041d87b6c1876084707138cc226c3f1ebb04dd836ec3db617db061d87c9c184e096711464907e17b632f513884a07e754e0c52980fc2f6c65ea3f0c9ff7c30042daa2b09062a8a00277df1ecd1d2a4afbe18020c1d040a8305419a92def840e82d4c14360c5b1d174a7be16a61ef30bf9827cc3fe608ab0b7582fac17360e5b06298214c19461ea305698a85c51df0db306f64c3be18120c2104e44fdbe168e1f3497b7c5ec416a60ad306998fd5c1bd9336f85a982e6c3f36222f17e7827cc3fe60bc506e2827ac18b61feb0bb689cbc15a53a6f84a18a7d254df26870ba94c9be2f4a3485045582aac68df09f30ff982e2c3d163f8c9837c7f64665d206f84a2839143d5a2ff29bd7c207416a60a1d06f182b4c4b960c5b072d8256c13e61ff3070582a2c2fe62f749f57c207416a60b8b0fc58212c13e61ff3070582e6c1c36095b04298314c2d46262e9857c2d4c17362fcf04f98251452a9272f8b56837b2765f0b2506418a55a665f16c51f6748cbe65120aaa9e97c2c943e8a0963063c494be10b6312f07058362a625f29ab1815484be699e3fc69f17c2c942de609fd0729498be13463a2f85698378c1b39322f86988b102445f1f9b17e787fcc179227f09217c5b14586e2fd70fcd8ee843fe627f097e7c5ec417361f9b04f987fcc17160aab1dd088f025b9f0cc10f344d73e1a8e2b3705a34e73e3f6217530b3987b241a493ecf8bd28d21415563289131d4eb3e10762711061d8389c699d3ccf8600820842e3134cf860e835f4746d38cf860087ec4184e0e270bed830ec1376083b0bc087f841811334f860087ec4164a0c1d0ba987c9c114e1edb06ed85b6c12761ebb0f7d8231c3f8e08670ffd85e0418121e991fc78290c12860d5d051982ea45ca9)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x845193782b148fe22f3f0fa751fc61002332f06e282f14155e41f104f982a2c17620db11fc68354417a2178b0425822042df20bf30705828c413c60deb04ad8bdbc3f2541f18bd882d4c17160e2b062d82dc411725a71056951bc62f620c531f5785a8cb2e20b70b978c25d4752248f11466830e491a15cf1840085fac3fd627711dba82fcc3fe650c1044587a2c890148f18b5282414581a23912f50503c6fe021f5ebfb8c5a0c60d95f718bd88f49c3cda0a8b0b45827cc17e60b8b052582dc412a22b7eb9b8cb03446fe7b50b1b8c27cc3fe60beb0fc58396c5acd4d7184f48f982eae31f9506e69fd442da945718b7582fac7899597185a983944188a0bb1054587a2c1b1609f30ff98382c18b60aab042d8a0ac15a5467185f182b4af4e335d52938569c62d463816b538c37b4109a16ad150b549c63d9a3bf0b138c59f418a5427186ba9a20419215c7185a98314c10a60aa31e6a551c612861f6d0b49879caf0e317b1040e82d4c10e2095104569c30417620ded054585a2c3d16176d0bd9827cc17e61ff30fa9835ac2d360aab1a5885e949c620c45066e87e8adb63081d05a987bcc2fe60a0b04f987fcc1c160b9b072d8246c754e0c53042987a8c15463a2eb758c7a8c1b394eb184a88a25aed6308010bd891f448c623b751e059d4c411021ee13e9885c4418c26f310b92825141b3260b105b882e2c2f1609f305f982a2c14560db106e082362c16317d11c78836c4526226d6b798d1cc41b8a17d10bd288cbc1b6147318bd882dc4171609f3045585e94178a37b12198c5db41bd97d31868585c2c13e61ff316ba5d4c62f621fa105a882ec41516168b0f45827cc17e61ff305c58292c2e16171104f08e25a9c630951045682ec45fce0a0ca318c5ec416a61ef306f985fcc13e60bf30ff98342c15160beb05cd828ac3f160e5b05d88dc7c12a20ded05b887cb43fea0dc504f082b4c3f2634850b88826cc1b320ad8abe8ce92c1aea6880a3e8c25d417c2366706485af46405a48d0a5e8cb03446fe6750a9e8c2c94119a6dd1192485ce474a96dd18b6682dfa9ba30c01060e85e04560a3ccea2e8c23741b3979d1952585f0c1a8652c0a4e8cb9d4537e1763262058746fda23a54a0e8c2b343d6d7ed1859287d9481a16ed186089b9829da30c010fd883074112a1f1506e885e041aba0a430fde8308410420875049a838d4146a16b306c48c65c181164d1b2109cf04f22257510ff991d4291a33a9111bf99e82a1a30847192a8c42281a323893fa8c211c64aa3d88b7a8c2ffcd9014f51903d8a29c7d8d57518fc58e5facea3090533d051d461c0a30febda8c7ec4183a17533f2882e143f0a080f0b378207c183e096f047a933843ede17150fca87b343eaa084705239c5463db617db0fe390546194e3348bf28c5dd4183a17532fc88208c1a460b230b918377c88a21f0b2b308302c3d7e081b0f6685c543f2a1fed0faa82cb4188e2ae704465114680a20ca70bed85e9ccf42090506fc8394c2ffd40519cca88afc3d9d5f918600830748b2217290f9485a3c189e090f2dc8d0e44acc21f0f0f6685c543f2a4e90a1c8c324415c222bf057b8e65443ea31f2aac8c7dec84820cfaa2c8c3004183a5291040a830543d3e0e5f068f99a44acc2089f0f6693a463eaa7691842390904148d6691864882b84f04222bf286085d3c18da2ce6a948c7ec42ea67f113d08902441c5a0d2d0bcb879fcfa2267a10482959841bf20b7f0f9f96584179a343ea048d3844d2217f11866f8b91c3e4e08a70f6d8376c110e08670b8392c44112e6b60a588c30043f6217910fc882144c8217d11864888afc15c20ccf05a199584732965118f9f87b346a91791185cd8b5fc3f356911b708831dccf4208050bfc837e4125e7d2104d75b846f42271e0a708d9e841bf2090516338335a8c230da30fc95e84618021fb10bc887e4410a20bf1172387c9c114e1edb06ed8221c10ce17073208c2c942ea667a106fc82414100a17f9047b85f5c106e7fe19e97828cc184a17130b7c5df8610020c010bd887ec4174217a1054b9a20419220a9111ca8fac410c20de7044082d0c732a16e10f9382dc43db650c10463831b418e971e18ff49d384fdc20df933d05fb863f62175323d082e143f0a1f75267087dbc95c20b6f34409858295c317150f6687e543eaa08470f6d85b6c3f8e2a70a670d5984c2c174e1840e82d4c18460a23040f824743e3a4f612fb082ffc3eea7f60a070c2f34627d7f6186e68a7eabec3287116bf8d1c29ec30b2506fc822142e0a0bff05978b1343f256b61859282b7c123e756106fc82c142e0a0e0f0557898ec3f9d756184b78337cd4c1656194f8831d28ac31fc3142a82ad2b2c316db104b87b6c14861f270be15858619220ae1373088afc169d6e6185a18376443ea17c2ab30c342c3e1609f306058206c4a596a61b9308277c8f417261859285bcc7c020867053387b6c2fb61f7b05ed8309c1c1e09df048f82f7c7cc20c99179f8f71c638e1f4f0fe782abc457e0845060295e862d8a2a84b3d0cb1d4726947a1af508383c3eea3acf37508343cd1023eb106489b684bb433bef0b875b6862f6254c10b9687fb417d609f305c582dc42f1209e10f58833dc2ea23995149385bdabd434ea132905ba86ba4260a0a750d62043eea3acf3e5097484d94227951df7837342fbe0b3f2a608241472697ca1b05099284d9432c75048289e541b9a0b3eb250de084457e50c10467831b4732a2c71192a87c9ac14327a7172387c9c114e0ca7149387b6c1bb617db0fe3825ec19f63e61064c9cc866b8e2ad10f348225419a97d219e46884baba4331ad0f938329c3db617db1b8259486b1024621068587c2c13e60c0b05c58316c10361fed0bf688d9c2ebe6a010faf8e99cc7022994a310c5d7c457e17750fa78eb3c5c8e1f27065387b6c2fb61fc7067d8bcfa98430d2b05f985e6aa8432a85115f590861436240d070d5e0862f620a913810890429043177513875c08610020c91054885b84497d7fc18bd28f29c1156) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x55910ba98360c3e6657d8a91cc3004164a0c1d33ec82054182a166f0f4f85e7c12be17390442960e61b9a17530faa8211c148e0e47201cc7b6c2fb61fdb04338329c3f4e32faabecc37341aa567d98592830742ea66ed906018280c14ae0a770bce87b0c2e7208850f938229c194e1edb06ed85f6c2db6097b067d8291c19320dcd30ecc30042daa1ed51efd8b73addb30b25060e85d4caeb20d23059187d5c2eee1f9d0b6985ce4110a3e2f06d382e9c2f4e1fa70f6d8376c2fb61fdb0b6d825ec2e4e0ca7057d8391c3f860c9906c1837342daa1ed51efd822543cd15759860087ec4164a0c1d278c837e4134a08050bfc99264b0b27e9906d085e842fe208f10bf38205c2e724659172395644650e1f27045382f343db60ddb0fe382d1c2f8e55690f8a9cb047cc14659854b9d1643db61fc704338a044194e17db0bd39e9a4119a0d753c549df82e8b30da71d25835d4d10208cd14c05616618021fb1059285e443f2208510628837c43ee208370beb85ce4b4321eb720e899664156e172d31cc8e654663e0dd6b1ccc2c942ea61f27045387b6c1bb6088730cc5566651aa0cf8b2ccc2c942ea62e4739b487c9c114e1edb06ed9866610ce17073ff05fa66164a1739360c87ec42ea60d8505c285e142f9e0caf060e8cb6c791a292711b087f0c3db608871f828357413ba0bdd22e059266164a17970bdb838bc3d5e1739398c82b34ead20c1d2cb08a49c791a3348a78cc2c94923217970bdb85ce4110a7319056688bd4a6317319a07087cfaa6333c0b1dba83734b2322f272b609b5a4e9d2083f3a988991c732a0cceac8cd1fa4b5d20e2ea48cc30043f620b25390c85e4418a20df10fb885ce4110a5a190f5b9074445ea6a18ad0cc2f3451356a19ac208b19c156d721985929fba4a8326c190fb28373481a16c1986e682c94110a29faaa0cc2c94122e1739044283844427e1edb0b6d87f1cdfd208cd05668c97c3edd6fe9ac2082dbc1b9a30071bf8916a28fd308010bd882114c352175119378f1fc17620a8b0b45827cc17e60b8b05a58292c1b5638573ba082dc4ba820ba33c3893ac414821e75068a5fba61ae60b73045282a945d7e46e90f768ec1a8dd30b250b9c999a2b5d3238904238391c3db61fdb0fe387e9c537d7ce9866387ed2b9d31715286887b5299d30dcd0b6f5d3a6100217b117938f49c11020a8b0b45828c413e60bf305c582d2c18b60a4b248482dc470ae1e6d0b7089b5a8ed317b10fd882b143d8a49a937305cda6110e0c870f6d8376c3e4e0c6715375b5a62e5a5f7106f65d5a6afa2083eaab4c5d4c15da08b5065a832cc3f5969698456837b292d30b250fff87e3c2de6094ea0b4c5ec416a631e716b385fb42f662416ab34c23d47b4d6669845282a949ea17a698fe38219c7cf56a698f7e8243a94d30b75071f5c9a63eea0d1ea934c307488d23921111b8219c14ce1edb0bed8211c184e3ad4a234c30741b4e1fa70f6d87f6c3f8e0e471d6a581a6100217b1062d8396c12b609f30ff98382c1a1617f30425832447d620a912f1482dc2a75308c314fa58ea613e60d6aa1d4c5d0c53e97da9bfa88b6c2bb530a530fd387f6c1c8e2388aad4dda44a4e165a986228c25a8b530c1d0f6a85b543e2a2908a4d4c2dc418222ce0a8d4ca33491a161a9862d8396c12b609f30ff98382c151617f31d4f59aa655ce0c46a354c20042f623a0d05b882fb42dc2340505f558aa61a8a1f08a154c37f477dd7ca985a982ecc4b7e31b4a654ca76c749574a98fc987d7410a564a99d158314a89530d3d0bca5e2a61aea4f80ac54c207416a60be30ff182b4c19460d9ca054c2a2c90821e8aaf94c2a8414720818a794c2964c0017729855091ca2ae531fff0482837fa8e530a3925e85eca6183a177d0b7e8357296530b3122945cca616a61fed17b085fb286533e0104338299c3db617db0fbd8309c7b8d65298b6692f428a531e9310eb5e4a63ffe1edeac94c7aec13760dbb0f6d85f6c18761f2706138992abc5316e10430822029c530c090bc087f84645d662986669ec028c5317b105cd8216c13e60e0b0f7982e2c1b160db10fe88f27c16e16c29859291d241bf20865044282c142e0a0bdf055787f3c2ee62c4d134b8b0dc10fa44c90faf95f249792175eabe4c35d49f0268812f20973c4a882263aa5e4c5dd45c8e0c390f938229c3db60ddb0f7d8281c3f8e0d27043385d9c124e081d060e88624b5920d5d051e8290c1aaa0d9d04d187e4c13c61fbd057487d3cf5930845199756b26103a0b5d0b4a83674127a1f930451830f417520e190b4c8211460de227f0fa751326103a0da30ba887e4c17620813060982a2c2d163c8b04f982fcc11ba0d6b047589ab412194749b9789d524134a09050bfc8201417be2391055787f3c9a927ec10baf535261aea48f0baa4dc5242ee622f51d4882f7c47221f5f0b3a8c9fae29317b12844821f4472234cf067e835f43f8e082706138289c3db60ddb0bed87f6c14760b0706b38381c3ece09bb06fd8299c1a0e6c890baf85dd4187277890fe78b1348de208530629821c4ff020da30b51827cc71e24570bbc4c5ae4e712218b1e458ba2c10a60c5305518debae71317530faf8ecbc146633971f0e87acc2d061699334487d3ced120aaf358087db4dd12085306298278c114634d7145f879cadd13336f07228c2baed130b250612951c2cd131fb10592838944d960dd9198282464182216d10f4a82b042ec20c08b644c2d4c1aea4f8134408ba34b9e217ed0ff68827c10a60db3177054226a2120bdf238487f3ce2126f098bba8b91c3e4e1edb0fe38ff1a8e1317b13884830e4108a73711937903c476ea175105d882a2c2d1609f305f982e2c16960c5b05258e15c16e24909863093ac2e21357d10baf544261b265e090baf835d4d7015e098bba8b91cab223da70f9387b6c120e08870fe3830e4a0121ef30bf9827cc3fe60a8b0fc582ec41b6264091fe387f3ac81317b104228c9bc1ca21f8905b85202613e60e2b045c540267f8e0cb90fe78b1345b3e) (ReplayFast.packedGroup 6 0x6d15bc94954547bf26514aa8ac5f64a7c9651585928221458a251150fe387b6c1b4e3920a88ac7ffcbff260e5069787b6c100a086735e88db2c10721fa73a3282b3ab42b0b250fff9d0543dbe29db3c54838fc110a0b75360ac2ff458a2233aba0ac2c943eca701514ed510569f021fed20b485e941c8a2b88b80ac7ffcf1521edf28c2838fc16ea5ce8b7f2c2c943ffe0abf056697b942fb21f651efc9f794fb0a29db29f2c2c941a7245853c945f7963ffe16753ed487b7a9bcb29db0488834443de60df30bf9827cc17e61ff3062582fac2e961f8b072d9f892bdcb0b2504428f7e4f2524ce50b3a9bce43db61fc7317287ffc1aea45a9071f58b961c8e09470fed830ec3f4e5f64a672c7ffca9827d8514ed9a3941a5e2e752ffc5a3962ea2080505d85c39616fa0afd06ae583963ef60da736325fd963ffe6f64afb2c5becd8c96f65ba92929a29ecb0b250fff834e49df21edea3b2c3004164a0c1d0b7994594102a0c150b3787a7c2f3e095f0b9c9c9a48ac97565840e87ffc1c7a0842a2b2c2c9413fa08852c1c8347a92cb1ef331b885fcaa2cb0c1d0ba99c99418060a033b3287bf42dbd7665a67482c942e7209c3065385f6c148e23890b6f5c996bd8a1efd243285e5c2f6e097f32325b19619324385044c5d1963fb60afb179f591965a921f7506e682c94110a4824a432c30742ea64c2504118348c16460b570fab835dc2eee084f0ff78297c2cfe08ff0fce98c943eea64a50592835d41a7e088505928394c1b4e0ba70bd387e9c3db60ddb0bed87f6c2db6097b065382bec1c8e4ca5061c99f642e7208992a528a76c2f86399504b482f343de60b830f6787afc13e6270b062592422994b0b25059c8c6b2a94b5b25059259296164a7325069f8373414a60da705d385e9c3f4e1edb06ed85f6c3fb616db04bd8329c15f60e47044296c962e720c9918d698762e64b688127c0932a2c64b08cd2ed450c96103a0a4d184f83132da4b0d75065b53496480a29daba92c35d4c0d24271344089344c24959258600831542eaa17810fb085ad2c24b6d85054850496759e6ea0bf12c5ec416a624d13512837b43cda166d05b882b4c12a262a8b512d48942f614a258fbd8c954ac81522584568b3346a2d422585ca83352f84b78a914ed570963fda3ff51ed053096164a0dcd30e88245c126e2c6b0b9c87dd4904b0c1d37c28d41cd78a0c9905d387e9c774a0ddb0fed825ec1c8e61d9041e87b52b78b264718d65af16de72325518035cf163db60ddb0f938319c45197dc58b68831a493a16dc5856693e0453b649c50b9682b343fda4f813440973c2938b0d7305b982294154a0da5175f893fabd8b7cc516a4822dc164a088504b79eb128d8b09c505695eb161bbe0cdf044b827f481e172c5861c9b204e6e162c58f4a8358411697cc586ef827f4c9896cc584f987fcc17d61f8b12f359316164a173933228233419be60c4a462c30743ef67151067d58316123e096f045b8225c1c1e0adf0f378237c3e2e1f3704ef9b0a4164a088514ed9f614f152167513df85d7c65b61f272ac887b6c3f8e4500a2a2c7dec19f61edb0bed87f1c44e17145a6b883572a28b23491f1b58516c7823e61064c85f3c638e0805042293804195d6645846f9b1142cea096f066f82c94110a2a8725c285f6c194e27beae22c20843f696c4584ef82b3419be0897045b87cdc15be1f170f379f61412de7f85048f8383c53b57f85848f8383cd8516f858fbd833ec15f61edb0bed87f6c3f8e0ca70fd38ef9a970b0cfb0bd38f98419324385919f83072fb0b17f319b396b02db0b172d1f58821843fda3ed72354516163ffe4ef90b3a94614fd0a1f750fbf546163ffe3df906fe837fafd0b1fff3d4287dd413fe1f8f063f9aa12cd0b17a9067485e02f50b1fff0fba8217ad50b0b250fff9ec1419ca16e50fba8255c3cee0bef06ff888dc10ce0a670f6d85f6c3ef60bdb06138bcfcc7820c99044c82b3c1a5e31c70422836bc2d8a0bf91a4295082f60b1fff2f7c9cc143eea0beeb982c2c94880a1f6506e682c94103a0c1d0fff85ce41c720acf36408d39c457e0d0b0585827cc17e61fab050d821aca80a0acd055f9434472420da70f6d87f1ce80a0e611a6f827543f2a0ad5070a832543faa0d5d06818eb5ae80b1fff2534550163ffe6881253451016164a1fff0fba8255c3cee088506e687ffc9ff25881253457fe693f279f931e053fe63ffe0acd055f83004183a37e128688e4843f2a0da70fd382b543db61fdb064a82a543f8e0afb0bc08357413d20898bcfcc7dec15f61edb2f5c527e62db60bdb0f6d85f6c1b4e0a671f3d57be63ffe1f7506ff53be6164a1fff27dc8253c16be0b7f066b837fc1c3e16ff047b85ffc1bfa173923bc837e419ca0865058285c14a7a21faf0f9792de4108a332f04e7946a4631235d51cca82d0c3e4e1edb1aa6822546fa14779b53c8cb6c86f208cd39bc52de6134a6668b9bcdba84167e31892c4050de6183a69790fe387b6c3cf61f7b042387c9c19321fc305ee98762d2f30c1d196d94f44acf263c1149385bec3f8617c3061d8251c66f556798f979fa044b3e5841375082cfad4f309731f008219c14ce1edb0bed879ec3ef6084705ed8309c7b8e1f2f064c822645e7e084518e38273c3f5e0bf90b6294f44ff82732118c453ee6164a1fff1efc9f4e413fe09570f3b87e3c17de085f063f87dfc110a757104b985b94446e0867053387b6c2fb61f7b05ed8309ca37208cd3c5c546e63ffe21db055f82b34f1715eb995249e9a2dd733b753a989d3a2ed730c1d0ba9821542eaa2ad106ae82d8c1ca60c3d0b8987a0c146542b9860e85d4c19aa1f1506ae8224c3f7a0e530ba18c75af1731fff064c82264c7822f3f18e3834bc1b5e4e41328082b3ade730c010fbd8211c74f60c99044c87b542daa0e270660838845c215339864c8226486731fa939605f4e618020b25060e85bcca4720b290b948203c2d1e0b8f0527821742e720885058c823ec19f60afb06ed85f6c3fb61727065387e9c3f86))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8ab0b7582fac1bd61f8b072d910528a5b0b9b13aa9e442b25b1fc90b6687fa4164a1739048282b7c1bfa0d753b168efbc117d762d840087ffc2e5a39a10ff68245417d61feb1dba827cc3fe61ef30f4587c6c3f3608810b3e8314c3d82080d04d85e0b63ffe09050bfc82014e99a5ccd2fe682a3ce41a087eafe6def343eee0bff046b8357c11ee0b7f2a065ef363ffe5dcd0f7f8395c2cee1e770fcf831fca8197dcdbe129d492bb9b0c010592830742ea64765059485ca41152080f0b4782e3c149e0df70f7b85ce413fa0b190fbd823ec3db60ddb04438219c2e0e72cd051983094737d72cd859287d1453ad62cda3b28387a859b0d932b945f3368eca1f76ae66c7ffcbc196ccdbc6685c3a999b476506af5d3363ffe0c290bc791d941c9d78cd8400820743ffe1f010614828a41c520929057387b9c3dae17f706078263c2f1e084f058e832741b1a172d0ff682fac2fd61feb060d827cc17e61ff3070582e2c1856172b06b58266c18b617cb047587c6c3d5634b104829a6342f620b53292687d4c15461f931bf38244c16e21ec50fe885de2a49b0b2505a987ffc15a65f2935c6859f47b220ca50b92971c418a6085304fb8368c13c609b3058285bdcfb1a528139da820343f8a08e90fbd826c43db60bd110e65ae3616a61fff0b3e8214c17660c390bd25f6362f620e4505b8839849d6a0de104485963616a60c53042982a8c8ce1698d859285f6412720cf7073087e641122172504f08b32a9d1b0b530fc982cccf501668dad4685b9c2dae6774ad46c7ffca51a0e570b3b99dd2a51b7c8d0b508339ccee97c8d859285ce4ee1a548d05ab99dd2a91b448d042b99dd2891b588d058b99dd2b11b488d06cb99dd2911b508d050b99dd2a11b408d0f8b99dd2811b08010bd899dd43d4209a128865dc36100217b104c88364417220a37059b836dc10ee0d770f9b837f4ca1a0df9060287fe417ae4db50feb5943613621e8b0ff987fac3fda172d1df785adaa21b0b250b9c837f48c697e0d842295e82bc1b1ff706f791d94143d760d860087ffc1b027ab504ab5e836603e55550fbd8f1548a89720da3b2835faa41b476505ff588368eca0afea106c7ffc2f92540d3606c5a3c18fe740da3b282dfaa81b0b250fff9efd42dca480d0b9c87e3a901b1fff16a482fbc10be1f7f0fff827fc12ae4ff586ff99fd4afeb0dcd3c9459fd6dfca09f5256a5efd6164a1fff3c7a9f3d413fe095705f78217c3efe0dff04429e5d43ffe08cd05668f7e4856a0abf256a888dc10ce0a670f6d85f6c3ef60bdb06138bcfc193208992aaa98f04159e31c7069787f641b5e4e410422968048b097cf5ad5a91d942dfe0b5f06ba9cc9473ea518529e85e3d618020b25060e87ffc16521729040782e3c3f1e0a4f042e8253c92d208853fea59dd62d9a4574a3bac35d4db897b7585338b70486516b75860e9f9d486522927066a8e29c3f861fc706ee87b6cd4ea1f7b0bd4832628aeb1fc93cbac35d4e64959758b3c85ba471394975860085b6c1a4e178104f487ef2fceb084704a387b6c187616db0fe385beced694675934682d4af4eb17e90b8c569d62e0a3dfab53ad31d43db61fc704338f804451a313104538ca7c19a94c758bc38211c8449547585a987e2c10961ff3070598ad46a3e7f3504ad8aa32c0eb0e271740501d6183a0c99044c87ea455a94fb5860087f1c1c4e1edb061d87dec10760899334283262e76b0c01044c83264db6a16e90bd48a002db6b5339060e536d6791a7eb50fbd833ec3db617db0b6d8219c194e43291408546d610a658a90629506d6e952081cbf5ac30747cc24339064c53ad62e5a5c24bb5adeca4c78156b5992282914690946b5a3b285bfaf56b4765066b56ad68eca17feb55ac26e498420c52b95ac2c941c4a26cab15ac386cc96942b58fff952d43dbd5cb58fff90cd41cad4cb5851c8d554c9a154b5a3b282f7ac96b1f9b1d538214af16b08010bd887a8413427d35219a85dcc9e6a5734bf9ac20741c366eb11a8f53cd61aea53350f8b55cd6986a1f0b06058206c3fda1f17299a85cb4c6695335a0928325ac66b1ecd0b4b50cd68eca08d6be9add0d411ae1773371a534d614720891068585c2c3e1609f30ff98302c14360c5b0fcd8d47c10363aa72f1adcca410a56e358fe487c5cb46a0c9706ba918d6b86a2d1f261a568d618023da713d3928943daa16d5044c8225473f55c358b968efbc2d2d4c35861c82242e86b0d9337ea9c0d4ddaa0c01060e82ca42e520b18b81ac5d4c3ef60cfb201c82beaffab5ed53bea87c3adfab6ed50fba8243aefab17c905668243c3dfa0dcd058c85d4c3ef608fb067d82bec3db60ddb0bed87f6c10ce1ea7065387e9c1aa633550f7b87b8c3e661fc30b3a9f614a98229db347257b569daa6ed58fe491d929dab0c01060e82ca42e526a6905929e7042e720b18a56ac2c943ffe4765072b859dc2f1e1f9f042f92c54110a3df91bf08e484a1a20da705d385e9c3f4e1edb06ed85f6c3fb61ebb04838221c138e1fc7043385eec2e0e1ec704938361c15f61fff0f6f909541a5e08052aaa915529aab171505ba949c2aaab0b25069c96c528aab1fff061c821148b0a29db1ba487bcc2fe6348504f987fcc114a0c4b05e5822ac15360d5b0fc58396ca4aa0acf15549d012a4ab0b25071c8bcfa84ab0b250fff85d8c872a0c3922c297fe453b60ab10f90834846e920e390f7985fcc2cea0acf04f987fcc1a160c4b05e5822ac15360d5b072d9d01449a20e6111448224413c23880a1cac30043f620b2505a29f7142f020e55324a99a54dd2a0ab9043c831e414d20ad10604834c4169a0d0d29345ba56183a0b31304a82fa47ec166958fd882c94183a0a6505729325418120889124a831e4192a0ab9259483572992b1fb1069885d242e996495860e85d4c3e260b1306ae828cc13060c95188e582563f620b250ba98eb9c104a0c250604828cc175a2e7f279489632b62b25b1044c5ac56e1ca0c1ca58ad6854da2a16753e8a85f649ec97d1596359b054f251) (ReplayFast.packedGroup 6 0x167706bb82c943e6e0dfd3f4e5060e6baa4e9cbf41c7dec78aa5590b741c7b6c2fb6086706538f8042eea2a6ebd41c20042f62090104b899a34192d52838f738385c2e2e0b97062b9dc0c152d4c838fd885d4cf4fa080906c285e142fee0a6f0f778207c19e20dd331668364c2ee6570305b79dc0e2d9a668cab81cc9241b2617753d0185b6c10761edb061d832ec3cf61f7b05838211c3e4e16a707138d33cf206096ea281d380c1ab979038592830746fa21f15044a83574cc0650bd06728326411324e038f34826f42d060dc2b301c2c942e0a4e7cbd01c2c94183a096f06fe91ff41bf20ce50b8285f3cb0061edb0fe39d3b43ede25d1052385f6c82a158038600879ec3ef608470f9387f0c635a1f0333fe85e043cd2171907109f5f2cffb1f8126fe51ff6120a78fd0fc082254abfa1fc70f6d87dec108e0c990bd485f3c9bfb6cfd12e887dbaabfb0c01337e85f3cc78217a9047d8376c2e0e0b470be387a9c3f72087905a085b444fea2ed30b5a59bf6d9fa1f6f12e88251c187616fb397ec32641132525518e382d3c96fa0caeb67ec2004b58254c10ba89a394df020880bc7ec30042f024d7d0be797df42df60c3b04a383154faf95f7d8600822641c420ce90b7482d3c195e437d0f6d87f1c96fb08450fec9851453b6306ea1bec211cfafb0cd50b8a9d3b43edd4d7dbf3a945f4c7823dfb0fe3833543db6697d865d82c1c2d4e4e7ca8bec23ec1bb60abb0b8387a9c6fe64e7d8f8a85c5419c6667d84e8831e28cfb175d0b995e9f63f621753206e828b41c5a092d06968323c153e17bf0f3f82bc413e2740d0bb9983745daa0b25060e8241419be50dd047a974f411ca0ce50b8282c141c5e1eaf285e9caf4eb7a0d4705a387b6c1bb61fc706238229c19aa17c30fe187af4568175bd8f9a822d42d061f032462926f4e9da6510a4dec3004183a0d610bc099af41aba1fc70f6d87cec3cf64dd10b4859af613d209550b8c833543cd22a9f06235caf616a60e150b8a87cfca9825cdd06d185d4413620e310fe88d2c44542090d0fa987dac13e63610a85ec3004183a16db041d8f12c3db60c3b0b4187c0c3cf61f7b042387c9c1c4e0d5d0be1826f43d7a171916e783352ba7b4d3d066f5b4f62d061f34a69ec3004164a483d3c1e9f0f42f027a3d045a85d041ac20c990fbd823ec918a1edb06ed839942e7608c70fe382cecebb97a3d86a382d1c3db60ddb046387f1c11f60c4713e85f0f618020c81062a83354188e4cdd06ed87c0c7edd783d8b8a9d3b43e7d683d857187a32907b0c1d0b6d8276c10761edb06ed830ec3ef60d470b5d8371c1c4e0c99044c9f7741aba4d710f7482ef42f7a17310fa65f776183a1f03041e87cd29bbb0a430bda5d77618020c1d0f9a822d42d061f030561833841aba0c75064085d04a2820a10af6ec30043cf60d470f9a822d42d061f030ba0879a2b5bb0c0131e085ea47bf608270bc08376c10427ce8ae6ec35acd98a0b6aa66ec3004183a084704a387b6c187616db0fe385bece28a1780a86ed4a34107d60dd86c99b74281bb0801040e97e7417ca17e50ff28267c18be0d1d044e933341b261773048f837f456aa0b252f2e837e411ca0ce50432825942e0a7e5d04fa99974163e08f5327694576944a254b1aea9c072fcbb42a90f8f57976120a765d1df787c7aecbb665d2eb682c7accbb1fff174685cb473421fed05f585fac3fd609f305f987fcc17160c5b0435823ac3e3617d50606859f410a67ca90bcc82e64794d505d85a987e4c181a0bb31a2057e76b73a08cd33ce90ad41b2639f4b3cec37f42d9a3a55215a56e76c75a799d04b985dcc114a0aa504d283694c41a74cd215a8d2141bfa1f7514ed93d42f33b0b252a4e98834e99a4765215a837f4e53a7e9d847a8d754c9da4e9dbfd68239419ca086504b285c14944a59291df79c072e53b420d059f54a7610ce0a670f6d85f6c3ef60bdb061394952e93b0df93c16552761002081d06c9934741a521e8f07078f644ee3a0d0f3440902a488822e8d3c6697682ee3b08f51aea993b4b63a25d10b8756c76164a09f51b0f9feb411ca0ce50432825942e0a4a25380e53476103a0b53260e87ff410060e1d0b8e82b7cb25a0dfd061f823d46baa09053b0e822fc2e2a37d0bb0ec2c94b43a0da3049785c14ff595a1d8fff908743de609f3058d82e6cc4e1421d8fff8a76cab023627313853076a51a541cba0ed17441219541d85929a3b489da0df90672906b49dda4cecb80ec3004183a2e470f938229c4c8e1edb06ed87bec140e08c70fe38349c10ce1767055d85eec12f61ffb0f5382d9c3f2a2189066a822543e2a178106ae85b8c13d20a43276885c64679a0e4d0f3487a642f6a093506ac53bb6e9da6ced0f79837cc2fe609f305f987fcc115616eb05f5837ac3f160e5b061c91052d9db29db3962533b6acda74edad6095304dad964ed957a959a289db456d347682414c1d968ed86fe8d33cc35a32f50613583b6bada61ad1f008219c14ce1edb0bed87dec17b60c27064c82264c782525518e387f3c18721f4f323682ababadb08f520365b5b653b625751dba9430463e21feca2b6c5d7c1bfa090533368f804acda09f52d609530453b668e50fba820bc65b6786cab36cefbc2fbd666d84338299c3db617db0fbd82f6c184e0c99044c98f04a4aa31c70417830e4119e16af3236c2114b40251a8bc36dadd4865229271efd9d604714d506d847a981b61bfa406d9aea9feb6483e6ea11f0090ca410ce0a670f6d85f6c3cf61f7b061383264113235b1399058eb6103a0b5304ce8308c1446091d0f8e948341b2617731438827cc3de6090514ed95604585961ad84ef906b6164a48ad06fc85c14160a0e0f361482abc3f9e29db0f79837cc2fe67d8504f982fcc3fe608ab0b7582fac1bd61f8b072d830e43fda41691a42829147c2d48ad861c8383c8e9229db04829acb2fe5b5e35062957cb69e5a0c131a5853cb6103a0b5320da87a8c11ba17e31a2083032d65b1ef306f985fccfb0a632d84f982fcc3fe6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f41047087c542eaa17810604835742dc60d3104f485acc12420a33054998d0288e71fb1060e85d4c1c5a5a630f9387b6c118e7bd338695fece3f62175330d997484976635b13d0687dec1c5a1edb3d1e92cca97670c010fd885d4c3f8e0827061387b6c1bb617db0fbd8331c14ce0899064c8f8041b520e2d0bc083154b88961b3bd199fccc3f8e0c270f6d85f6c1a761e7b0fbd8211c3e4e0a67044c832646b8e67d3060087ec4112a17810f34935c4b1661fc3055a8f80415e20ce0ac59c7ec42ea65add07168be5c86520c730be15fcce96661edb0f3d87dec108e0899064c9dad46b8e1e69044a97b7296670c010fd8830742ea608c7329987c54112a0d5d0bc0984cc9ae165338fd8830742ea61f35045a87c0c1aba7e333099db58c1c5a5b52bf19c3004183a0899064c9058c2f7a0bbd0ba0925d2f4670c1d06a382d1c2e8e1edb06ed85f6c3f8e08fb06238229c1af60899064c9dad46b8e1e6906ae82254906756d3066a5c0ce2d520bb9069582cac17e60e0b0bcd833ac18a65f2d0fc959f4e19aa3dfb2f6e5ef4e3e2a4bd2ade9c3264fbba4bd3ada983572e7a75ed3059254f4e3f620b250ba99a94c145a0e2d0496834b42f2e17b70578827c413a61f3f066f85c541bfa44d32769920f4bda70ce50b82942f29da74ad30f6d9c34aada70b25060e85ef43d7a3e61067285f0a95a70b25065d87dec108e0d470b6385a9c19aa1f35316287c0cb4ea6162a269da54ce1a61edb06a39b4f4d6a570d3859283074118e1fc72da9835743e061f3505a39e8f41bb60ce504539698ab6a7085526ee5ad4e18020b25069d87dec1a8e16c70b5387cd4116a1f03067085d0416820c990f4685c1415c56953859285b6c1076483d0f6d830ec19ca1f2707139698a9ca70b2505b09fdc465ce0b470f728376c48d96a53b47192b8cb34608b704ba82c943ebe4c93061c9fa4cdac64823120f8d87c9f26485306729b0a290a70899064c8f71ca4aa31c70fe787d3cf5920aaea7c9d4e4c11320c991ee394954638e1fcf0fa782abce72708452d0054e4e164a0ce50b8282c145c8e1fcf055787c9c53b608450f6d85fcc690a1efb0ff985b142d321f8b23b487d3afd27087d067e835f4699e1fc704138309c3db60ddb0bed828ec2ff61f2706b38381c13760dfb05338f80492254c938b419208411c21f61134798c4c10fa0cfd06be8d33c7fe61fc704138309c719e16c30f6d8376c2fb6334f051d85fec1ace0e0704dd837ec14ce4912b189c30043f620b2536b19208c483e361f1ad885e0418120ce50ff08cd3c5c8d4913861c99f8c2d321fb105929704c19062f97066187acc8c265ee30fa75184eb42629db36145684e16a67e6314f79ba2470ea0c5304a2834ccd4c55c1385e18c63416860e331d9787d3c3f9e084536148a76c3de617f33f31827cc3fe6336f3531822ac2dd60e5b150b8214acfc717b10fd882c942d06482118c68d4fc11c209ad1d97833143e9e1e99060487f3c2d66310505c48fabc11460ca905b88314c188a0b9b121792024d5695ee387129cad41bb26681048c830443d2a0c09066885d8415814ae38592837f46baa6d6332769638cfac6361f3fd68239419ca086504b285c14e03958e39df787adad1c70c010fd883684174217a10f4b8225c2e2a0dfd31b187c0c19066763860e9208c7c3a0d5d042a821d4118e73c5066358d8e6b9e0cb4a1b1d1d94137d7d638b8a9d58abac735d51be85b58e3ef63c5525125d58ee38670a317405958e14722f8910338d69c4eaa08aaa4b1d1d9411ed7163860e83974b56961638f689a0f282c73961060e5f98e3de617f30505827cc3fe60e0b05cd8396c123651b4ad31d451418396a639a4282f143de60df31a42827cc17e60dc505f5837ac86617463859282c142f5d64638bd88207416a60ded0b36879b415a62c4905b8831843e120a51072899e8c53de1f5d233e59e8e103a0b5306ce87aa43fc60c59049987e4aa747467506ce58e8e103a1fff06ce8d6d42cf96da3862d8256c13e60e0b05458212ccc5179a3b75c9dac2b3470b253f518295c2e7209053e91837f4112d7ea3a5518b524120a16df06fe8e234194e17db05239d3b44ba20cbea551c2414f94674a2a951c2c942e720dfd3e915f28e164a17393e91837f4116d74a3b6e185f64e9da652914ed87bcc1be6632d0bf95c28e81461fc6a851c7e543d9a08d4a051c7b6c3d9a3654af91c3004183a5f433e91830a41652172904078283c151e168f219185dd4fd061718a191d9a34161d7d23860083074bc460de5040a83054181e166f0b4f87a7ce246668d0b8f5c48e2eea0d1f066a8211cdd060a46af11c7ec4844617f10ff88339c3dce171705cb94a0c2eea35d5044b9d3b44ba21e96a111c7ec4b786099106f882fc43dae173705db822dcf78608f51aea99f0a90471fc7061387b6c2fb61f2705338f8045c8d6fc3859287f1411d255991f3059f0ee9da25d10f5b5ef0ea91a0ab6ade1d0f0c146e17f70537833bca3864c82a1e1dab0c2f9a0db736e1c7fa4f4f94dc38ff49a30aeb870801040e99a3481522e8d22209a2041a526cccb8e1cd7544ba151c3851c914b4996a1ef30bf98282c13e61ff3070582fac1cb6091b1d539fcb2d5871fe920619a30c136e088f14b382fac3fd6081b04f987fcc18161ef30f4587c2cb18729db37605a30e100240dd05809560cc187668d065b5030e1a6e0c9f3d3e57d0e100217b105928380412020d010b5087a8413420971047385b9c142e0b1706cb831c4f5060dd5269a9910c2e0a0be70f8b823d46baa5e43261a5250e1516092b05cd826c41b720d790fc95790e1a160b0b0b8587c2c13e60bf30ff98302c18b61eeb0fcd8206c2fda1fed362187cb44ba21696b621c2d4c15a61ead06d991842c88708010bd89b60c99061ea104d087c5c1bfa08f52ec19e2d47c020867053394a743db617db04f387dec17b60c27041c832641132089118e39f8343fcd5d83a6c182f9adb07506d0f375360ede127b751f005560e3ffe0991051b836dc10ee) (ReplayFast.packedGroup 6 0xb1eabedc207417d61feb04f987fcc14361f9b32545cf6e183a0b5d20da8357413c60855057487d0c3f7975db8b3785c7c2eea6aeaa2edc30742ea61fff072e8208c3e460b5704278297c11fe09ff2d5a87fa4b5d67adb069f835d4eb857adb86ea9d3b4b35609753e6d91c6ce6b62e8b26f55f36ecb564de5040e8edd45e4e6da31e9382a2c13e60b8b05a58336cdeb61f93049e82f8cb65608dd33b55bd6e103a0b530f5182a8c172663a30569838f4d2d6166d0fd95cd6e103a471b1dba8ba2c78164f9b0f5182a8c172663a3071e82cf4d0b6765b04f982e2c18b63b4b12ba837b42d163e0d05f98292c9211765b840082d4c15160bb106d8895d416a21ff505e885e2c11020ded17a582fcc13820c310bb6828ac2f5e17b337e191a6c3d9d685b8f7985fcc13e61ff3054587e2c1762371f0ffa837b29f3717b1040e82d4c3f26093d31d182374e13617af3d4d87bcc1be617f304f982fcc3fe60a8b0ba585b2c14560d9b0fc58396c17620db104898254417a2696b04d982dc4df8617d10bc487b3c3ed2469b841c85b62f5376d2b214d82a2c2d1609f305f9823acd935429b86d882f44df865deab64dc2e2c16960d6b062d895d469627741060685b842fa23516b84dd75acda560c3106d882a2c2d1609f305f9835ac18b608eb2f9651c6e53b609110f9087bcc1be617f304058282c13e60bf30ff98302c1c1609ab0fb582fac16360b9b0ba58366c15b61f8b072d85dac123634b12b0d87e4ca8365f2d20b55586e2f62081d05a987ffc3d460aa305c9859f41a2a0ad3071e9a5ac3f660b6d0b768e4c416e1541b8bd88207416a61f931bf3824f412260b711a6682ecc1b6608dd04a487cc412194feb840e8ba2cd1ca1f93054585a2c127a09f305f98f22c1ad608eb046e8d2c412195deb8f67820e4ed614deb859285c14e8c644c90b97517ae16a60e2b0b958316c3e7246c50fbc547ae164a0da93b75832642eca0cfb18948c6b2edd7168306d487d8419323bb105ac56bae1bfa0ddeb575d33ac3dce1ed706078323c85d70e0f23358f64483060b24a675dc3ac1bca17170b9b82a7c123e466b0592837f4830570eba7b587a7c1a3e0dfd15f788954ed222beea7b5c2414a7a609f5353559dae16a62f2736d18f49c15a6168b0f9682fcc1bda08eb0bc683032bad71ef30bf98202c13e61ff3060587dac1cb6176b2f965a5ae2f620b531c2b85eccd2d20b70a0b5c200416a61f930bf182b4c3e5a0c0d18d8838328cd7083b3276830ecc0e96a6bbcd58337cb3460d8d0ff48225c116e59ab043e9b58c483e48233ad587f3c1b464fab04f987bcc164a29db36148ba2c89920ce536d582aba9f57081d054587dac17361f93049e98e8c11ba68e50ba88a76c121a080b1a588302c2ed56dab864c8c71c113175ab859285c14c78165ab85cd934944a5d79ab86fe98aaab357081d23558a76c16221ef30bf98282c53de09f30ff98382c17360e5b048d94e8a8d572e8b10c58214c18a63c8b05518368c6f5d62ab860087ec4183a662b06d082e842f421ff11aea9208c8b5260ab042a85d541aba1f0331b1582ae183a0cd50f8a83574cec60a430641821d453e2386ca395db6c4a8ea712aad95c2074c7460d9d050d8386c13e61ff305cd8396ccb196d2b84008a76c11023c8b05a887a8c17623017054598ea46961712b9a548ba2c4aea0a8b04f98286c18b63aa7233a8862c7915662b860087ec4164a6e8b0bc88214417e20a810f4087dc42de235d536b19208cf7961705058285f5c106e0da30ba8940ac3e2a37d0a815c30741aba0a3d040e82114928609f306b58286c18b6703306ce5ef2e183a0899064c9332c80ea7eb50fd4835742f7a09bd05de96b2c3e4e0aa70f6d87f6c2e760a8704638219c2ece167b05c38f8041c220a11053a8e73c164a17530576820a474de3240ad65c2c941b8617c30bb28f80410ce1edb058385a9c4fea0c78a665c30749296694b35a5835742f7a0ae904de833541a6a0b3506e187c9c114e1edb06ed87bec12f61ffb0be387a643cd2239706ac5ad2e164a0c1d057687c0c107a0ba931b19652c1bb608a70fe18a4dc15e61edb05e387eb2b2970b3b2c255a52e146a37d0a4a5c2c94b716464b0f6d87c9c46c20af30fca833543e2a0e351f0e8370a8c970c1d0f7d8219c2ece3e011c538229c1bb60b3b04bd87fec168e684b06ae87c0c107a0ba90b5a9612e1c220ce0b425c2c94183a175305ce85ef415d20bbd0f34833543d321683049a8356451521fa51c5f56e2e183a518b0f6d85cec118e08671f008a92c114e0ddb04bd82d1cfbba0d5d0f3485ef415d209bd27298284410e9518b860e879ec1a8e1f273eee9140add171fb10ba99322c1a5a35d536b1993b490460b2536459feb411ca0ce5043282594b252701cb645d0c2c16494c8b8fd8830742ea60e11338585b6c13b6083b32769cf4c3db60ddb061d828b41c5a1f7b06a38331c1c4e5bd2b385c7ec4164a175333f9828b46baa6d6324119f42c861717051ee35f42e18020b25060e85d4cb81616833d068339412ca592933b98c6b4b78a1edb045387bec10ce0ddb0ffd8df443e2a0b35044a85d541aba0d5905ac85e043d320e431b96925d42f5a3ed4ae05c2c94183a400b06728f80411320c9904338d71c3db60d5d0f3d85ef4d2e60cd4a005d9dcc3db608671fe88229c1bb6097b2cb959fce164a7fb304728339410ca09650b8282c14918a60f30fe38209c184e1edb06ed85f6c19760bbb0f3d8211c3e4e087b0bbd826ec14ce31ad0fe185f0c3e064af3071787abc732a0c3904228333cb402332ea579c30043f62175329609e74418860c732479822542e6a17810f34837449ba2171906c48c3ba91e75edd066a83954f4e960f3a2398d754b25267730f6d8219ce6e628551fe859dce3cf61f2718d68a92cd2e6483315155cdce12760ac704e38219c3dea3fd104538991c1bb6097b0f5382d9cdce659739be89a5ce18020c1d0f8a822541aba17810f34827a42e316e73860087ec4183a17530b41915843e6a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x66978fe4973328d2f17b105a987ffcdc2e17cd0fe6820b4185a099705cb82edc111e0a8f06778327c2d3e0dbf05df821fc14fe167f2e8b96c5c164a1fc906f685fac3fd60bf30ff9823ac3f366b170b82828bab62f1fc939065ac5e103a0c0506d187e4c181a0c53046e95f6aba2f1fc939068364cd22e16750bba87f7ce93a52a3046f5a45e822e49178fef9d27411be31f529515045e164a173930368237adc2f1fff3433837e42d4a1ea520f387bfc13fe0e5704ab859dc3cee178f0fc782fbc3f3e085f063f85dfc3efe749d071f90b341bfe1fff0bfc820141b5e0d2f34f38f7e4164a79292bf385b94eae157e786009ced4fcea1f7b047d82bec3db60ddb0fed85b6c3f8e0d2704338249c3f4e223737f29dae419aa42b9044a89402d3cf1fff0b3a9f6143dbe29db3fb25079e183a4ee7072e82414b5694ee7859285d4cf1ce0c3306cb85e5c1b6e17b70b4787a7c2f7e1fbf0f3f9d034e93a0d930702820fc2e724c830b3a9abaaf1cf696739b39c39c120a0afeb873dd274bece0ce7059b9569c196d5f67a7b382414c5994f6784829d834978e16ff05af823dc140a6bc70b3a9371ae6cf0c010592830741652172904078363c171e42670b9c8243c11ea0dfd3f4183462d2cf0c010592830741b2616f33a6692f1c8eca0b290b9487ca42dae080f05078363c171e0c4f048787bf484ce08f53e335099ef05a0b0ebe33c2c94a8ce0d75058785ce4af8d5467bec28b524fb9a29db2dc882c3ad0cf1fc938335219e16ae3700b833c20043ffe45a7058085c0413220ce70b6b828dc166e0db70fdb821dc2cee097706bb9f3341b2675a70b3a9b494164a1739252387cdaeb4f60c32ad3c2c942e725582a2d3c2c94103a0b530fff9176cb14e1e9d04ce8308c14460d570bab82ddc189e081f072f879fc19fe1eff29068b0b4173609f30f799729c2e726dc2ae53c59d4164a173914ed93d841aea093f30368277ab14f0b250fff94c9c18520ae70f7387b5c2fee0c0f06478263c2f1e5727ba668364c3fd217393d3e859d41aea42eb068754c9e3ffe40c73b0692f1cc04e1e770fc782fbc3f3e085f063f85dfc3efe0dff3713859d4fb0a29db0fff8ddd494d27928b713c2c94e04e46270b7295fd4dfc946278fff87b7c164a3df904429889c446e7570b113c219c14ce1edb0bed879ec3ef6084705ed8309cc7825555064c9a5cc55a20cd4b813c7ffc8eea0e3eb013d9f1c101e0a0f0b478363ccd8e177539e355f1eab220b18b3e3d8b34e81a42b50fba9cf1ad78f2d49264152f1e2dce5cb4b9e3d1b1cf38e46b52e5a91d9492c60b5f26e3c2c942e726dc318c4981b4856979c7860082c94183a0b290b9485b9c141e0d8f05c78253ccd8e173904fe9fa0c163166c7a3ba82c3a8d8f0b250fb28239419ca086504b290b1c110a094ea163d1ad4b96a476524b182d7cc98e318936e15931ef18e5185215a5e31e164a35d53f418f69c6c3e1705380e90ad2818f0b25040e82d4c3ffe0d9334a382a742ffa1ffd040187e5c18ae0c7706c787bbc173e17bf0bbf838742e3a592d061f87fa42e725f9d0b3a9291c15bd69478fff9f0ec2cea4c470b508239c2dce0a17058b8365c10ae0e57059285ce41aea0c970f8b9291ec0da466b06fe8239419ca086504b285c14a2b94c478fd882c942ea61fff2d1d91cacc50e0d850bc28245c126e080f0b37827bc17de0cf106e9825bc2e720dfd32c39761c1baa73870b8294e1ae70f7d8729c3c5f3c87f6507b2cd55f61efcea6d86aec3c35d416dd6d879be883004112a5a8734be5961e164a08a30f518368c2f9e1705060e9f9d48eea59ab05b798e8c147a1f95066a87c54112a0d5d192a9ca1ab50f1edb0b6d935f42f017287865d82c1cccf96287860087ec4164a0c1d0fff9541c1652172904548275c2d1e0b8f0fc785a04121e173906fe9cc1c11460da30f7b85c14163208fb06ed82aec2e0e0a79043c82a2413a17307859291dd4b35643fb283d82c3c3dee7e830b8282c62aa0f17b10592820743ffe6dbb04ab879dc10be0c7f0fbf87b7c97f617d9071c91dd4b3564c7b21fd82b3c696279a314ed8344412221f210f79837cc2fe60a0b04f982fcc3fe60e0b0625822ac13561f6b05f582c6c1736174b056d87e2c1cb6091b275882dc4ac3621571c2b87e4c1292093d0f989d07297f70d750fff838fcfbf643fbbe6d966aafbf70b25040e830743ffe59ab043e87e5498f634b1327d87a8c15460da305c998e8c1a5e0a3d071e82cf42e0a7e75066a87c541aba1fc727da87b6c159e1f7b041c9ced41b5e45eb04f99e68c189629db248489c2ac9f71fff303d941ec1a5e7e75066a838543e2a08952dbd8a76c3e421ef304f987dac6fce0c0d048685bb4ecf55b7b860082074183a1fff174587e4c13c6093d31d19c26c1b5e73b50fbd87b6c2db6093b05638271c3f8e17810f7a83574166216e924ba87d34176a0920bb3dca76c12220d210f9887bcc1be617f31c40827cc17e61ff305cd85d2c1cb6505d04a4531ee1ad60b6b0bb5827cc3fe60c0b054587e2c101629db12ba541eef276081cb03dc5ec4164a1fff058285c141b5e0d2f0ba893fac53b60d110f7985fcc13e61ff305458312c3f1609b132d48c06adb770c010fd882c94183a17533b9d8297418060a0307018240c3fa60a57053b85e743da616df0b9c837f4711a1f2704538329c3db60ddb0bed85b6c3d7608c704bd87fec168e17c7067d91dd4147e2df30fca8225410ea17b50bc08f33c11da082106048f98412ca170515cb879a2ee770b253d9d85ce41aea783abd9dcb52496760d753aed52cee1aea4ceb041f82adc2ebe0dfd040e8907cb3567cdb231d820bc1b46793b8ba893fac53b61ef30405827cc18161f6b05cd85dac3f2634b1049e8243411ba63a2a31dc2c942e0a786cad1dc2c943ffe0a0f05378367c3f3e173927ed5f0ee3ffe443b068b8283c1b3e1f9f29518247a8877703b3a765e0ee18020b81052b93dac152d703b859287ffc10ae0e570b9c97c8c1bfa1f16a7edc35d4d5d6) (ReplayFast.packedGroup 6 0x2c370fc99d594167a16a3056987acc138a1fb304c9823e418da0bd10ba6595be164a0b530fff974dc2ee608392b3782c141b5e16c50bd295ad4148a1fd104f08fd52acdf5d370bb98326411320ca904b49acb41a225a2ea937d12a41039626fa007906bc164a0b530ba987ffcba6e1773200787b344ba2391f04238251c3db60c3b0fe38219c2ece16fb3ad5834bcc3522c4d061c9e2e4108a0ce5043282c1464de0daf04e285b1415a60acf071985a8c14661f9304f194ea28b5f09751b339259453b65cf13ee0827cc151658c2a0d7dc28cf6517eaf8fd882c94ba6e177320079b2dc2e7252af0bf88295c966e528306ba82a5aa55f4ad72007932bc126e09ef24bb87dba995f0e112a575d2be3ffe64aeaa57cb524871d64af840785a3cb41e1f8eac57c30742ea61fff256b839741a460b230b9182f4c2fa61f570bbb87e7413fe1ebf16a498adc1a7e0ddf0b8a823d41bfa0c392e9b85dccd29e602f14ed87c841a421ef30bf99acb413e61ff306888312c17960dcb072d970bc999e7fcf064c825a419525a2f376785cbab45f08451a4287e6415321f591385839444cae1f08ae17c2c94ba6e17730b829d18c2e5e08451a4287b1490ce3245072885a8c9285602fb1e797f3cff9f4ccf1f3057f3e164a5d370bb98339410ca17053a3185cbc108a332f0f6782d0c95823994b1e7c2c94ba6e177320079873c19ca17053a3185cbc108a332f0f67833a4732a1ecd0fca8bb22c39f4ccf064c98b3cb59e6ecfa00787b349aaa08470f6d85b6c138e6dc0ad67c3004801e1e690f3d9f13c59a962cf8600823043d9a4d55335485a32999f16fb061d8251c4ba164cf8bd892b5cba6e177314ed834843de60df30bf98202c14166b2d04f982fcc3fe60c0b0705825d418961f4b05e5822ac2dd60beb06ad85eac15d61f8b072d85dac12366463057a85bb4d4e22ccd21925a53e1802400f0b419e13ca3d67a4f2d278f9843ef616fb0f6d830ec2db6094710055e93e2d722ef2ad27c3004801e7c4f0bc085b6c3db6084712e85f13e18020e21066a8311c1bb60abb0f6387b3465c9784f860082c94801e0ce518d687c9c114e0ca70f6d8376c2fb616db071d82d1c148e2309066a83154b24a17810b8687d841b520ac0a1c7d74dcb51e16cd256b974dc1b261773200798adce31e6a533f47859d4ee51718fa56b9003c2ebe55f70bef5fa3e95ae5d3706c985dcc801e6a53259b859d4116e5b9cad47c30043f620b25060e85d4c95ae5d3706018380c12060a77062e832fc2d9a16df06fe98adc147e450f047a85c54711a1f2704538329c3db60ddb0bed87aec16f60b3b05a3833ec3e6a0cb5111a836b4190217410604832642e320ce5043282c14dda217e8a287c3004801e0a3f047a85c54711a1f2704538329c3db60ddb0bed85b6c168e0a47065a833543ec221f2ad07c3004164a0c1d256b974dc1652172905c78293c3e1e16cd0b9c82c94c01e090f047a837f42e2a7e83058c83394ab51600fb15b82c3a801f0c1d0fff8379412ba0b17059b8303c18de169f05cf85e7c10be0e5f04af87f24164a17392e9b8364c2ee616cd315b9d76aabef0b250b9c90aa28bef0b25040e987dc2d3a1f970fdb85ce492ed61f7859293bdc132e09b7044796bda9def0b25040e9abdc133a0d5704bb96bde2e725a76b57bc2004a1ee7cf7387b85c042f925f76be7bc2004164a5d3706c983404626a17c90b9c837f491ee08f52d6b523dec56e0c96b87bcb524b4ed50f7857382b5c2f925727059257dde2f621fff256b8264414e20ce70b6b828dc166e0db7043b859dc1aee16b70592974dc2e7216cd2e9b8364c2ee64dc30b3a9a5dcf5ae1f36b4bbd8adc196d4977840e82d4cba6e17732d3b82a743ffa0803066987bbc1c3a171d2c969ab5c187d5a77ae9b8364c2ee6747705378327c18be1fc915aa9b70c2cea5a3aba3bd74dcbf6e0cef053f87f242d9a60772e9b8364c2ee64916b03bc5c5411ea0dfd2eb157eded76e081f23db824fc3f920d7536e151ede2e2a08f506fe9e9c2d76f6ab706ea85c5411ea1ecd2e9b8364c1bfa53d1335b85f24120a1ed513238211c128e1edb061d85b6c3f8e16fb3ad585f3c164a5d370bb99698c19ca72fcb35bd74dc1b2617730fe49c3aad56f1fc92e5b98adc16de42a8b15bd74dc2ee60d753346572de2d9a5d36b65bc5d4c2f9a0c3306cb836dc191e168f047782a7c3d3e17bf0fdf879fc12fe1fc92e9b85b34120a2d49066f974dc2ee64b37041f835d4a1b94b37a56b974dc1b26177306ea823d4a7a55d378fff85f24b99a760d3a6692f1cd81a1fe90fff944dce46e49630f3b544de164a1fff256b8203c171e1f8f05278253c3e1e496904fe85ce4110a743505e68243ae46f0b250fff92b5ce4ae69d70f7f827fc2cee0bef0fcf8217c10fe177f055f837fc110a0b250fff9e75ccfea16e5111b8219c14ce1edb0bed87dec17b60c27358a90ad4ed6a21db064c822645e7e0d2f0b3a8c71c18720acf0402836bce7267e84bcebc7ffc179a1edeb4ebd2b5c8eca71633e669c834c59a4ccd21b18b52416be5f9d0b3a8c62417be7ad786fe96b5e2e2a5d62b56bc23d4fac54ad784fa82b343ffe745704b985dcc1b4a0ba53b069d334978e5ccd3fab85b5c141e0a8f0b478363c3f1e0c4f16a49e3d2feaf1fff392b9dd5cc41a177ebbabd255cbaae71633e6691d94e41a4963290693334fb0a0b5f35e38d554dea15d578fff87bfc13fe16770f3b82fbc3f3e085f043f831fc9fe949578fff859d4ccae1eff04ff859dc3cee0bef0fcf8217c18fe6256b32bdc58c8eca740d24b198b3416be5c56b92bc7ffc8d6a1f7eb12bc7ffcb8ae087f27fa5715e8eca318926cb82f7ae8af17b105a987ffc8d2e0d71064282a142d0a1e85060b8385c186e0e3705fb87fdc10de0c6f047782bbc2dde0def0bf787fbccd2e0d930fe49565c2cea0d7506b7879bc9b2f0b250b9c9291aab2f0b2504829958c2e7256970b96835bcc8860b050b82822bc179e0da30ba89250c9a4a2816ab4bc30e4794d)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x5d370bb99fabc12ae1e7705f7831fc3efe0abf315b838fc2e2a7def0bec82b942dca0c6506b287d941c720acf2ccf8a76c3e420d210f79837cc2fe66b2d04f982fcc3fe609750b7582fac15360b9b0bd58396cab3e739f0422825141c8a4e8d056987ab451dd739f85a9974dc2ee63485353182f141b8a0ad30b568e202ab3f5d370bb99f98ca4de64ceaccfd74dc2ee6400f3294859d4835e0c010fd887ffcba6e1773200793554108e0c4704a387b6c1bb60c3b0b6d87aec3f760907044387f1c10ce17670b8385becde3e5a1f2c8f836bc1572462906298228c10f20c790bd482b449c516f1f85a985d4c3ffe5d370bb9834bc197261a904228c1bc64de0daf05e28371415a641f10719827cc14660a8b0b49836c417a216f8ac8fc5ec43ffe5d370bb99687c1b5e46290b629e07c18b6095b04f98382c1516249f04258d4d2b43f0c01060e9003c983e0d5d0f7487a4c3df21f19059888542983f0c01200787ea411c659750f8c5e07e183a400f0f3c82ae4dfde63a3051e835743f5208e3043c5bfbe183a0b530ba9974dc2ee6400f05ae906d41aba09e30bf182b4c1c6643a905195f7be16ea400f22d7989bc53b61ef306f985fcc141609f305f987fcc1c160c4b05e5822ac1736174b0f958326c15b60dcb072d8246c835e0b25040e82d4c3ffe5d3706c985dcc801e1ecd0fca9428c723e084704a387b6c187609c70fe38349c134e16fb3ad5834bccade0acf179f9cf6c160a0d9d06d7828f41026) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa0f0437829bc153e0d9f0fcf8297c3e3e60df048f540fe3ffe4ad72def832143fee08ef0b77837bc3fde176f2007957dc3cdd5bdf8fff98f7c3dfe087f0bbf94b7ac7bf4ad7365b9677c2ffa0c57063b8363c3dde08ff045f9837c15bd59dfa56b93b7c1046175705bb8313c103e0cff0b5f9837c13bd4edfa56b94b7c172e0bb70547833bc177e167f0b9f9837c11bd52dfae9b85f24120a1fff256b97ddc81be16a1047385b9c142e0d97042b8395c16ae16970f8b9837e801e45f6a06fd62bce95e1fff2baf87b7c3fd2595eabafc5d4cd96e6b5f04198295c995d6b5f8fd882c94801e173926af85fc4112e4b37315b82a5a9abf4ad72007932bc126e1f6f35db825bab2bf0b2505a987ffc95ae) (ReplayFast.packedGroup 1 0x2e9b85b343ffe4ad7211f830a43dce1ed705fb85fdc191e098f0bc78213c2e1e60df0707508fe3ffe4ad7281f85c5c2e6e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 12 ||| neg 22 ||| neg 32 ||| pos 36 ||| neg 48 ||| pos 68 ||| pos 76 ||| neg 84 ||| neg 103 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 12 ||| neg 22 ||| neg 32 ||| pos 36 ||| neg 48 ||| pos 68 ||| pos 76 ||| neg 84 ||| neg 103 ||| neg 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 12 ||| neg 22 ||| neg 32 ||| pos 36 ||| neg 48 ||| pos 68 ||| pos 76 ||| neg 84 ||| neg 103 ||| neg 107)) (b8 : f 8 = true) (b12 : f 12 = true) (b22 : f 22 = true) (b32 : f 32 = true) (b36 : f 36 = false) (b48 : f 48 = true) (b68 : f 68 = false) (b76 : f 76 = false) (b84 : f 84 = true) (b103 : f 103 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 25, 45, 65, 72, 97, 136, 152, 169, 207, 215] := by
    by_contra hno
    have : (neg 8 ||| neg 12 ||| neg 22 ||| neg 32 ||| pos 36 ||| neg 48 ||| pos 68 ||| pos 76 ||| neg 84 ||| neg 103 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 25 ||| 2 ^ 45 ||| 2 ^ 65 ||| 2 ^ 72 ||| 2 ^ 97 ||| 2 ^ 136 ||| 2 ^ 152 ||| 2 ^ 169 ||| 2 ^ 207 ||| 2 ^ 215).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h25, h45, h65, h72, h97, h136, h152, h169, h207, h215]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek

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
theorem Packed32Bank.L0Proof : Packed32Bank.R3.H1 := by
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
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed32Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b12 b22 b32 b36 b48 b68 b76 b84 b103 b107


namespace Packed32Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xd66056680b343998199a04cd863302334019a1f4c0f4dc0e98369a0b4d01a60ea6c1a980a9a194d04a600a6f0f260726819343498149b01260e26831340898309b8213001343f1a0f8c078d86e302e34071a1d8c0d8df02c60cc68263403183d1b0746034686a341518051b872303234091a188c088d802307c341e1a070c1b0de0b0c030d0e86834301436190c090d008687830383703060d06828340418381b060602068203400183febf07fa03fa86fd417e807eb0efa06fa817d433e813eb807d07bd41dea06f41af582bd00bd439ea0cf404f5e05bc18f5047a866f003d61f7409bd00de83dd01dd70dba05ba80dd43ae83d7b06ba02ba825d402e83cebe0ebc06bd073a819d069d60a7402750e3a86af02af7023a015e861d410e800eb0e5e0fda83ed41978097bc3178117a00bd0f9e079ec0e78367a0b3d019e0e9ee0d3c053d0c9e824f004f61e3c07b50dda82ed00ed7f0eda071e836d40b68136a01b587ad03ad40d6a1ab40ab5c0568396a0cb5025a0c5ac1168016a1f35079a039af0d9a059a80cd43a681a6b029a0c9a824d40c78347b804d078d41c6a06341a35828d008d4386a0c340435f0c1a041a800d41fa80fab0dea05ea80f543ba81bab81750675413aa01d41ed581b506b5415aa1cd404d5e0a3c023d0c6a8235003561f540f5503aa86d502d5701aa0eaa835540aa832ab04aa00aa879541ca80cabf0d2a052a8095438a818ab0c2a042a801543f281f2b81e506e54172a03940595866502654032a1c3c0c3de043c1e95074a81a502a56183c02950e4a8325012570c4a044a802543e281e2b038a0d8a82c5406280a2be19140915008a878503856083c1a15010a870503057020a0c0a820541fc80fcb0df205f280f943bc81bcbc33c813ca003d0fee0f72c1dc80dca1ae505720e72e0ce404e50c72823903f761f640f650db282d900d97f81f706f743aca0d6405650cb2c02c83cca0e6503320d32e0a640865003283e901e961ba403a506d281690669782690069417ba1ea403dd81a907774054a0ca404a5c31483e4a0f2503920d92c1648064a0d2502920c92f8249004943c4a0e2406258689028941bba02241c25c1848084a05dd0c120412c00483f8a0fc503e20de2f05e201e28677413b803bb0ee206e2817143388138b807107b143dba0ec406c586b102b14058a1cc40cc5f813103b74318a08c400c581b703d140e8a1b440b45c35b8068a1d4506a202a2c3288128a0145056e0f22f0722016e819143488148b01220e22831140888308b87370337409ba08440045863703e140f0a08dc1b85f006e05c280e143b081b0b0fae02c2866141eb8130b81d706d74030a0b5c1e8583a101a14350a0a840285e035c1c850642812106216088400850f8283c10757703820d8282c1406083a0b06820282864141ab80abbf824106574020a095c1e05838101814340a015c1e5dc1cb80cba0a050d2e052ec0408380a0c0502020402f00020ffc83fe40ff037f305fc01fc877e41bf00bf3867e027e403f21ef80ef986be02be405f21cf80cf9f012e027c863e411f001f30fbc0e2e81de436f016f380de0317408ba185c1d79835e015e432f209780179e0a78085d023c861e001761f9c0f9d043c81e7001e70fdc07dc81ee43770373b05ce05dc80ee43b701b73f02dc01ce826e403701d73035c0d5c82ae405703973832e012e4317200b81f398767036741e7207381b39e0b3803390e9c834e004e60e38059d0cce818e068e7051c011c870e4187008730c1c041c800e43fb0133be0fd807d90dec82f600f661dd80dd902ec86760276700ec0f6c83b640db035b3056c016c8736419b009b3c31b011b2019d0f4e074ec0d38353a0a9d014e006ce03581d5906ac815606566095801590e4e879603967fc19380cb21a59024e0e2c8316604581859042c8016062770fcc07cc822740138173301cc0f8e83c741b300b33c3d300e3a0a99014c0d8ec3130163a0899004c018ee1f180f19038c86c600c661d1805190c8c804607477c3c301c320619068e028ec3430143202190e0c060ce00181fe907f481fa064761be80be901f4877a024778047078741bd205e819e9827a007a43dd20ee80e1dc0c38343a02e906740274c143831d208e900740fb4fc04381ed207690db405b4c06d03ad20d6902b40cb4e096801690f34839a019a61a680a690134870703077871a0107418d20468181d861a021a400d21fa80fa9c0f5037520ba901d40ed4c1b500b5219a904d400d4f87aa03aa40d521aa80aa980aa072a4195204a818a9c115001521f2903940d94c165006521d2906940294f0c9404948207402503c5307140314868a41450003b87fb070a4085218280829800a07f241f9207c80bc9fc07903b920dc907f60f64c1d900d921ac905640164e1cc80cc9026481fb0632608c800c90fa486fb01d2786d202d2406921d480d4981520652417da09480149c1c900c9203ed05240ef6c1bd80bda19ed04f600f6f87bb0092438920eec0c4986120212400920b881d89c1b100b12198903760d76c031015da1e8901760744f03440d4482a240510391306440e76862241110011387c203c240e121b080ced82c2034240a1209080109f8782038240c121a080a09813b063b4381208ec0409c101000121ff1007607f8c0fe037e20bf101f80ef8f06f802f8867c413e003e30f78077881bc435e015e380bc073c419e204f018f1823c003c41ee21b701f6df05b801b8875c41ae00ae30cb804b8805c43ce01ce383db019c434e20a700271871c031c408e2076c1871e087000710fd883ec01ec61bb00bb101d8876c036c70db60cd8826c403603d630758035886ac415603963fc16d8316208b100580f9881cc6036c0b310198874c034c702980eb6864c41260026306b602b6865b41c600c63c346012da016d0f360736c0cd804621c3106180218e183008310fe8869b03f460a6c07d10de8809b02f47c38d807a21dd106e802e8c33a003a20ed10d680568e0c6c046d066881340634608d000d10fa883d4061b781d406d4410da006c1fad80d403eb43aa20d501951c0f5802a21e510dd605d6c1ca00ca203ad05280ed6fc1b5804a21c5106280228c07203b2205ad06c80cd6e09ac01ad04c8806407ab60eac06ad0e48832406ab782ab00ab4395a049018918224032b4095a1f100f11c3220315a08ad00560f96c1e580222072d0f080708f81840684414221c100c1181040204400221b2c0b2dc3fc01fc207e10df005f0c07c01bc219e100f00f70f0770037086b8415c005c30e7006708138431c011c3803803d840ec21b60032d82d800d843ac20d600561fc32c012c201610f300330c34c014c202610e300630e186008610fd081e806e860ba003a10ed08368074b7834b014b4325a19a009a1806807a841d4206a01aa1c15403942092d06500c50c025801421f210f160790f81c806c84164203201d21834806484124201201e21c3440144202210e100610c084030420e2d04100010f0fe007e081f0437803b8306e002e0867041380038387b003b040d82062c1a2d80b007304145a18c008c1f8030008b43e820f400741870b06d04168203401d41c0a8032820c2d04a000a0c3c801c82064102160c16f04160520800b43880188302200c208210400803f0383e001e0437020b800d8187f3016041f9a198007cdf04c000c087a0437981d030d40014082f3439000903862000f343b9a0880008187c003c041b9a07001b01e030005cd0ce687400340609cc01010700818006807050001008700403983d9b076603668100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc8906a2837c4164a1e85044282e4c3e5e09d304688314c3d460c2d0606832e4102a0c150554484a63eda1f13161485e0c12060b030b4e8c8a618a60aa30fe687b4a58531f6d0f8982bf43dfa169d062985ab44f613fc98f148ef225f9308ad06b84df26185a1ed293e4c21cc3c153bc98f54833a25793176119e4c5db42e26168506e682c942c120b450f2882e4c3efa1f530b8c829743c4526c98b1482a02759316850f3082c6265930c0104d887db42f221f91062882dc43f1a178d0f9b87b5c49123e4916908309c144e0a3b0b1d8351c64e208150b4e8238c3e2a0a8c98a4c7ed4429326890fb64f92610ea33309724c20043d621fe105f08be241b6609b3058582a041ae20ca106e68c1c412da09f305398786a5f1308010f5882bcc18361e9104b6832841b9a2a0096c4c20043eb60cdb06d9821cc15e61fb3054887a4417c225089344c21543f2a0815058a85a7245130c011bb087ed46562248985438261c14760d3b04938789c74412f098401824726e130801058587c2c1b660873057987ecc2d2235098b908942619420a809c84c5db42e26096d04e682e4c18060b45052c8d204186617dd06b148826161e1f970fda89022681317630499490263f1a084f0bc682a3c6ec22d2116d88dfc65d021e2693f8c2aac16493bf1868a8265257e30af30f79836cc10e60b0b0f05894424be30a43065a8a7c668e20dc698f8c7ac42e2616cd0f668e3c41ae23c71058582f4c1b660a0b0f2d85ac411ea1fe29c78c7ac42e261e89065682ac45ee30b9314508282a4ee308010f588306c2c361e1b06d9821cc14e609b305858782c13e60ab10b5887a241ae216510bf88df4254e309e50b7a4c9c6128e0b471d304f1c63d6231b10b894d1c614760c469238c7ed469622871868a87e5260e30d61046c87a427f631e9d17d8c7c542d3937b184b087a424f6316e30f01824ca576309850fa94cec61002176d0bb2859d25b63084d042a83004109a22b094d8c7f943f0131b18b6687b3442c13eb1854387a1c1476093b049385f1c6e6132b1842a88ac678c20c150fc04b2c61b660a0a9a58c2a1c3d0e0a3b049d8249c2f8e21809f98c7f4415012f31849d87a1a6e6316431ac08290a76630d1505ca4acc6109a333185f28215246631713059985ccc172535318579827cc1b660a730fad8786c7c220b6c9718c26c4178a1f1305d683414160a1771047882b242cc934318b268a382486308010f4885a44188209c105404ff4615e60a0b13f04df46150209c106484ef461002176d0afc833646aa23d5106d9826cc59a21e0b0485821cc14e61ef30ba585a443d2216e90f7483704148238509668c20043d62176d0b5882ac47a221e890f79835c410e6165105a585ba413920bc105404f54615e60a0b1e884d5461002176d058587c2c1b66087305798282c12961fb30b4887a442d620ab10b7487ba410420b411c28c2724150128518f5885c4c2bf20cd90b5882ac42d221e91040487a245d221f2d060882e4c13d2175306a985b3412320a290fa84ba4614223a91059689242752317130556828c4106609a905928286419d124918b8982e4c155a17530f2985b3410621f5104ec828a414712b11845885ac42df20a309e88c57e419b227e09a88c98843c1525118f5885ac4156208091088c7a241ae13e118f5885c4c115a1f2d1d08c35c4179a0b929908c5c4c166617330f1282494172638118fad85b6c1b661e7305798282c191627e18b588c78415612be1861d878ec16760a3b049d85cec1b8e0b2705638860263c31eb10b4887a44151217f106b849b861b7a16bd0b4e4ab8641420af49970c7f8445c31e6106b84f3863e5a25609670c7ed4430134e1841982c9249c30b6d1c70c83841ad928e1859d8e8046ec120e18f5885a447ac21e909bb0c30ec3c760a3b049d8309c164e3a209eb0c362418120d709ab0c309c1a2525618f5885c4c1b9a09cd10b0c35c417260c8b0f3985b6a4cc309cd05c94e9863e260bad10e04c9863ca6226185e982e4a78c31f6d0fca82154192a3e209c30c36cc3dd528618fca82154148616430b1e82d742d3927a1851d8371a77430d7d0fc14ae861b8e17c7051d824ec2e8e09270b138eb0273431ecd0b668c6861ae20cad05c94fa863d620d4905a4835c24d43171306b587d6c146a1f2d05c94f286159a0d6105b682d5467020a1a9450c36cc3eb530a1853982d6a414316eb0bd98286a5e4317b30b754dc8610e6161a9390c7db46a421f129590c28ec124d332185e282714135a09489690cdf043ed9352185898344c2ec608e306298348c2d393e21840a85a725c43242115e08e8824c4308730f794e8863eda1f1305898344c16461f231a10cee0418a524218fb68249c164e0a3b049d8309c118e37c185898344c3e46264095e0c7c4c2e8e0a3b0613893025b832ac10f894d7063f6a171e92e0c7db416260d130f918e102438317f504068334c3c5936c1859289b061a8a0d709d60ca9043e252ac186e385f1c1476093b04938589c49830b13068982c8c6c8130c18f8985d1c118e0a3b049d8371c184e0b270fc182c4c1a260b2311204d5063e260dc70be3828ec1276174704938589c508136418bb18314a4c8308e30b4e4e90615fa169c9520c344c7882224185198314a78831f6d05898344c1a463841851e85a7250830b131fc08810611a60c529fc0c7db416260d1306ae8ee0616c6169c95c0c5b34172533818bd9829aa47030db305794f6062f6616f296c0c240c2d3935818fb687c4c15fa1efd19804c606179a0b6c90c0c590c6d020a429740c34ec130d3681848187db43e26169d067e88a0616060c529e40c2c0c59031efd06294d2062c8a09a9052c4e2062eb23d009440c7db4177a1ebd0b4e4fc063eda1f130b218290c2dfa09fd1980c5a743c060c529e80c5914135217989a80c20043d621fff040f8297c18fe2a009f00c20043d62170f0b478a8027403173b05634a80615020d710fd98f00610e61f0a9600c2f143e260cb30b598314a50031f81056385cec1675) (ReplayFast.packedGroup 6 0x32a51fda82e4c3d0a1f7d0b8c823541a82165d054085f0464493fb58bb68300c436a0c3293dac7ac42eda171304e68373453b23e1105c9835c418060c331952886d61a6a0a5904868e9926d6b1eb10b898ac945e6a3c350696825b4139a0dcd14ec82e4c1ae20c0306198583465492f358f5885c4c159a096d045687cb41ae20b931eec87df4546a0a730f35823542eea0b750b0487d4c1b161e730bed4a8d613160bdb1ef485822786b08010f5885c4c62aa3909045687cb47c220d7105c98f7643efa27550540836a4454a32d50535859ac3cd6096b0bd9821cc14e61e7306558316c13160bdb06e58c99265ab176d046a87d54592a0bd50fa98308418ba0d3106f285824175608730f4549d56100216290b8c8272c1b960a730f398262c12d6160904a08235262ab08010f5885c4c702a0d450be287f142c8a0b4514ec835c412c60b9304b687df44a2a08d50faa82f542faa259505008594410820a310b0487cc42d1635958bd98582a4b2b08010bb687ffc15023715164a87d4c18ba091d06f2830f41b560abd1e4ac5ecc15352c958bb68376c17b60873053982eac13960de50b2e85c626e2b176d0f4c831a41632091d04e58317414e60bdb0fa9494561002176d0b35879ac12d608730539879cc1496098b05ed8372c2c121f530b8c82974107233e49c0ac7ac42e262d6506b8837342d0a096d0f9682e4c3efa23e499f2c79043e5123e59c72858242d161e8b04c58362c2f6608730539879cc19560c5b04e5879ac2fb60b250b8c823543ea609f90f2e8788a71cb176d0b98859443ca20b25065585ecc189616cb04ed85c643ea60a5d0f944b5962eda171304568ca9412da09cd05c98300c18660a59069a8e9963f721fdd06b14c9961b9a2bc90b4285cc42c1134658f58835143f8a2bc906b84c19610021eb1057985a4415220b310b308258416420a8105d987ecc2f6608730bc587c2c754a0d7090d2c8cc43eb60db305798358415213aa58456835142f1132a5845685e22454b08010f9082a84150134a5945282f12494b09a90b22821e2514b09fd042283262414b09e30b4e4fc962d420ab11a8885a424e4b0a8106d485e62564b0d6d04568e892464b1f130ba38231c61820a3b049d8309c164e0d13058985d8c408136258f9e88f624c4b093b0be34e89616da3ce106b64c8962e262fc5133085db45f8a233104b68306c1b660d6b068d8f7125f8b176d046d8336c2f66087305b585c6c7b8b2f09069a4b71610021eb10ff082f84150209b30fd9836cc10e60af30f858b5143d212ac5840085db415e616f30f79836cc2f66087304d9821ac1a360a6b05a582a0414aa091d0b3082ca42eaa099d0f744b51612c20d709aa2c7db41a263e4505894a5164b820a4298a2c99143d6121458fda8290a7c8b1f23067185a726c8b09d30629499161ae2224506e682ccc12d922458f58835c44ac2096104b68b624466128458b8482b42608b1f130fc1827f418a60b63049949e161b8e17c7051d824ec124e16271d104b6161b761fbb051d85cec184e1f2713904861613621f130ba687d341119268584d882f1416b20ad90b6c83194114a1ea505d288c143de209f1158282f9c3f6a2149124487e342d2d2b0585c688fa42d2d230593028b0127a0b0c0105f28f9242d0e163b065d87e1c128e16d50bfa87d042dc126058fda87e342f1a177f045f8fbe442912c0584d887c4c44122bd9060285c1416ce1e570fdb835bc13de17ef0f0f8593c3e9225f90677836d46df125f98fc685e34163e16ef1f248fbe66fe22d20977cc34ec3c4d36f98f58835845b122331135c889e45c92361905488dc2412da0af304f982b341b9a29d906d9829cc2dde0d7105c585aac2f121ed10afc82c94110a0bcf1f3c885e63f1a0b1e9f3cc328c16260dd10613832bc14760ae3143c489e62f5a307906c68e1e268f30a27123cc58ec140d38798afc8d36250f3160705bc4c1e62eda1713054882bcc2de60db30bd982f2c10d60d1b05358295416aa1f550fce87df4123a0b9305d487ff410660a58935cc7ac42eda171306088d86415223709057985bcc1b6617b305c582f2c2f560d6b0fed85a2c2d960dab05358276c647217ad0f96822b47bb20b9306b8858243efa1f530b8c823543eea0c5d13f44c8e63d62171304b683734139a29d906b882e4c2f120c030619829641a6a160d041e8cf6257b332c91df44cf661b52091491ecc5cf412393dd98f5885c4c2d0a1e8510b04e7663d461ed294ecc3514168a256090ecc20042e2617ad0faa82d543efa177d05c983794195a0a01172c4d36610021eb10b8987f8417c22e49172c836cc15e608ab18388328415020bb30fd985ecc10e6081b0f8582ab41ae208331f2cc5a1416492e59840087ac42e2609b3058587fac15020d710556832842d0a0833183882c9413e60a730b554be662fc20811134c8be241b6609b3058587d2c15020d7104f4832842c5216851838878645d3316f31b4cc5ecc2d952699840085c4c2f5a1f2d061a820d43faa271905c989a8419b60db3043982bcc3f662509183849c663d0a1f7d0faa831ac12d60db30f3987d2c1b96391984f482c625233163b065387b4a423309350b1a827741229361984008306c3c360db30539826cc13e60a910b48859842e420a80940cc7ac42e260a050b0282c925fd31e850be64dfa63c52091c93f4c58a41bc93be98fa488ba44bd223e997748b7a27bd31f750fa94b7a63f6a28709af4c21d453d125e98fc685e341b7d29e98fb6821543f2a17e517d84bba6150e0987051d834ec124e1e27139048ba612ea228916b485ad446d23e49054385a1c3d0e0a3b0b1d824ec4ed3092705538329c2f8e212891b4c7e347ad30db50b9f4b5a63d6209b10b8987c4c3f1a15f90f6782a5c2e6e0d1f0baf82dfc141e16ff05ff87ed41a2a16a10fca82a1c2d0e1e87051d858ec12760dbb049382a9c1af60a0704a38329c2f8e21290b9f8358460e22d89057985bcc13e6233106d985ecc14e60b0b0b4585b2c10b609db0b558cf241ae2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3ac384a58326c7a3a08bd0f744f30e178216e89661c26b42e0634089261c2474117a0d1b06d98326a41870c850f2882c943e620c3904dc827625687160b19a1c5ecc2c5523438442824627a871eb10bb6823b42dca09150ba082d841ae208ad0544825b412aa16349d21c880c1bc92a438f288e9b264870d291a21833a43d7209d89a21c5db41a520a391421c36743dd13043840087ac42e260b93156687d6c2db60a8106d9879cc15e60c8b15de85a424b0708010f58835443ca2218385408fa0e13a20d709741c5db4787a1ee89341c7ac43ea21ff10bf882c62450716570f378a06411560aab0b55836cc10e60a7304d98782c13e627038b58890c415612b038fc685cfa66070af30b79836cc2f661f4b0b65827a4123129038fc682a5a62071eb10b898f8441b9a09cd06b882e4c2e8a09d10bc44880e2cba0b9d0f744b00e192217f10fa84900e118a16c518014a00e3f1a084e9801c37c440070bd9046887ce25ffb17e105404dff61002176d04e48a7f257fb1f510b584cff63e260ad3046982fd25bfb0cd90b474d7f619b208b692fec5a442fc236ec94fec20042eda1ec90674822da5dfb17e115b64dbf63e0617b504214ebf63bf6163b06934cbf618a6169d130682c9a59fb1f6d06e385f1c1476093b0ba387a1c2d3a1f1504ca4ddf6178a17030f6287e0c2cca1fc7069d8221a5afb17b504ea4d5f63dfa2d2c92bec7c4c15fa1f830b818c8a242fb0a3b0ba38fac25cfb1f6d0f89879f412fa0abf0f1f8f92410ea1e8713128210a48fb0de90b2c4e1f62d8a0df0943ec2a1c1476174704938b0047d6137bd84428f6724f7b291905e34eef62c760ca695dec37841ae133bd8fd182e4a477b0a3b0afd4f6f62c761e0696dec20441a6935bd86b8896f61b660b0a9cdec20042eda1e91057985bcc3de60db30bd9821cc1366086b068d829ac10b60b4b06ad82954647a2b3d048e85cf42dd208690540824a446792b3d8bb6821745c99233d840085db42e260b2906a0824742e7a16e90bee85f8c1246165304e682352747b08010b3089b72647b176d102e8f0f67a3a2f9c961ec5db42e2609430ba182cbc6b5a0d6104428b4741472307105158af764f1a249c99eec7ac4110a0a29168e8c1c415221721124e82ecc559a17b304c4823cc142126dd84b08f97459ba17e1054089ab46dd92cdd840087ac42e2636191b8485a441ae20af30456836cc12da09b305c5835ac3eb6095504e682a04126a163505c985f043fa632a49f2ec7ac42eda1721124e82444176636191b8485ecc1ae21fab05b5822b412da0955108c481763d223b8d0f744be763e7a091c9bcec7df43d0a0b189dcec20045f321eb099cec5e3c6b5a309c9ecec200415e62d1d06d985ca460d9299d86088869460ca0db311064ba763f1a0a0e9b4ec7e3416fd269d8fc685d7a753b0c01056085b041971229d8f8982c4c1a2617231b20492766a1208009c4ec2f643e71289d851485f3a613b0acf1716826a418dd2f1d840085c8419d20dc10b484ac76188a1ed2998eca0743e25231d8b818314a7a3b241d0bb64b47615e616f306d985ecc3e9616cb1a0e484762eda1fff0b5085a443de6087305a585a6c3dd20ce90f6e822f2683b09e90f0c490763dd21edd06744a0761466163304464807619b623309ff6c7db43e2625ed06298249c164e0a3b049d8371c118e2d810521497b616060a4306e3828ec1b0e0c470b2a8b3b26ddb08010f5887a442d22166104b08204454012ced8b5685cd269db25e91276c2f9477e138ed8543834541b2930ed96f48bdb454d93f6d851d85d1a5edb0a8715908b0024edb1e251c0888cc256db08010f588306c3c360db30539826cc161609f30540835c418c21e909736c9f242c35366d862982c0c18853a6d84b08582254db247116f4889b62e8e0a3b05434b1b63d2216910b308b71270db0db30fad88cc260db09b30540481b63e0621449fd6c36cc14160ab09bd6c27cc57e20a730f0d835b2675b17890ba282e4a7b5b098f0514878ba6b5b178f051482cba735b09b105e287e24149216649f56c2db45d5b372105a54dab647020bca9356c9e3415e53aad8fb687c4c3e460b2319804f2b613620bc518568303416121e090b324c2b613620bc5068487c242cc9372d8f8982c4c1a2625c10591828cc118e2d2d86298d4b612760b269296c5d042d62359504b94c4b61362080d142282fd25c5b176d0b898250c1a8617430567831bc165e1645057c8221418f20a390495836cc14553fcd8f0d82db25f9b0b0b06b84df363d6217130fd9821cc3e160cdb06b882e4c190a094515664e7363d620b0b05c58ca941ae13ecd84f98f23414e617330b5582c92559b09b30fd9836cc10e608ab066d88432499b0c010fa382b1c2c76173b0efd82cec629a1f8093a6c57f411313b4d844a85e52569b1f230b7e82c4c541a1f8296a6c22ec12f616fb0f708dc32529b2f310be34c536180209590b10859625c9b165d0baa4d936118208989326c371c2f8e0a3b049d85d1c789b162716904b13612960d4b06d985ecc1056162b1026c276414713f8d85928be361b6608aa9bc6c2a044f1b0db304d94ee363de6087305a54ce363da60c5291c6c7d6c5b120db30b3082bcc5b8a169094c6c249c164e0a3b049d8309c118e35449346c5ab460893a8d85c98a2841835328d84d48591466193c8d8b8982bcc13e60db3053987d6c2d56233105c9825141649370d8fb687c641932175d0b544cc36110a0a2906748b43612960b4b06d9821cc3eb60aab1086c8cc416493e0d8fff82e3c3f7a088e9306c24ec118d3a0d857182eda541b26250b134c83614760d469106c20043d62176d0b89826cc16e61ff3058582e2c2c960bcb06b58346c11360a5b0fad87f6c6d6a0a1b048d85ecc3ce6168b0b65829ac10b609db0f5589ed47cea0d710b42858247aea0b930f9682d1418060c330592834d414b20bdd0fe085ae4123a0a69054085df44ea93d758bb687df42e3208d50fa9820e42cba0cf50f114f9d61002176d0b89822b41a8a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8ab05558fc6e1b660873068d82d2c1ab6091d1b0d85ba246370bc306098b46e3cb6175b06d9879cc13660b0b13e54846e2eda1e5b12498d86e2fba0812930dc79b4123a2053060d4c86e2eda256b06d98282c3cb620b3048e85c6c3e3608730f398b5aa5fd7176d0fff8930a4fd708011775836cc13660b0b05e582a0475460be10f058216410e608191f75c7bcc11212eeb840082bcc141616b104a8883ac15023aa305f085c2c112217b3040c8c3ae2f9608589075c7ac417661fb30bd9821cc2f961f0b06b887f841a8a0a5896b5c7c2c2ce63aa292b5c5db413660b0b068d8ea8c123a0d0b1059879cc2eb53a6b84008282c12960acb055885ac419d20919068c82f0416a217c5068882a0418b20bb30bd985f2a575729ab05564ceae3fd6081b06d985ecc14160bb30b858ea8a53571eb106d887a247f5a282a9755c2d444a5936ab8bb68c72c1b6609b305858346c7546091d0485895cc7a3938ab8f6985a8c5b0130ab858185e0a41570aa90b9c4fcae4a661f6c9795c20042eda1ec904e485edc11ee1ef70bfb8283c2eee0ae904a582d2c2e960db30439829cc2c36090b05ad85ac41826095104e1823d4685726130f36490ae77961eb09c15c25442d61282b8f5882c2c17960d7106a287f8418b127cb86858ea8a77970b0b13608cf2e2e261f5b0fed830cc172535cb8bd985a2a4b971eb10b8982414123131cb8fff8eb0a439708a30f9c4fb2e3e061e589765c586c3c360873053982d2c13e60ce91e8e822443fc216689265c26641a3138cb84d982ecc61970db30bd98282c101635929ba5cad2c7c9616429da5c2b1418a52b4b96008249c14760a8705ca4b52e2bf20bf904274952e3eda1f130fa182b0c3e71214b9afe8dff27c9717c7049d87a1c1729264b85058242c1b660a73068d85d2c5d052c4b8600826c4178a1f6d1e398f44c1b8e0bc70be387f1c1476163b049d834ec3e760dbb05fd8591c1a8e1747049387aec18f61efb050382d1c194e1e870443879d42cca3b310f4a85f943fca169d0fc08c42c7a16230b06f887924735a16490f46824f41a41230b8570822227a171f130b6882b84153228f3059c8ce3262172c0b0b68826c4178a1f1305d68b02c1be2162d06628334c71392c0b8f8982b84145a28f306294a02e13621f1305a682334117e162f05f282b542f0e1f870423828ec2c76173b0fbd85d1c178e09fb19798210a7de70a2d04444bbce7802171a9b79c7db43e260b0304818cbf265e71f6d048187c0c69e52cf39aa88cf4a69e70be90b4e822a4113128f39bbe8ddcc2c7608fb0f7d8a34a6ee70bc50f8985c1c178e16650f1987e0a7ae730a10ba54b5ce136a21730f48495ce14e6174a9cb9c5ed41206084298b9c5a4442e70af304f9836cc14e60b0b0f0d8d4c41ad932738fe68e76244e70be9044c4f1ce2bfa08750b214d1ce3e260dc70be387f1c1476093b069d8249c2c4e1e7b04438344c5c62364091d9c5db42e260b430b3a4d6ce189a232492d9c31841ae139b3840085ac47d660c4106484face3d6216b105588594415120d709559c7bcc2c3638e09159c20043d6216b105588f64c13822c029459c2db44e660d6c9059c5db42e26094306a187f8a4e671ecd0b668984a566708090fa84ccce13661fb306d9821cc3e163fd09299cc4cc2d3939338b08835a41ab131338ba38231c1476093b06e382c9c58020c429519cb0043ef23dbd06934f0ce178a0bfb0b0387de411f217f906ec4c0ce2eda085f06af824725fa709b30fd9836cc10e61f0b14e94cf4e77a23d111736835b25ba709b105e2836ec70fa3ed294e9c282c183621d3944982db27da70c01061d87dec2bf61f8106f48c53265a71f7b0afd8f34e1bd209589669c26c4178a08c90664837c251a70be9064c4c34e2ca20d709069c59447ea717d105404bd4e1b663753850585ac24ea733531da9c7d6414523d1c99a9c252c2e960db30539826cc4aa70b0b04858f64a52a70bc50f5482ea43f520d4f0f5782b8c118a0d789529c32141b9a0b610b044f14e1be20c530bb1826b41265385385bd8581c2ed21f789029c36cc1a353f9384ec830e25f271e5b0bad836cc3ce609b305858342c7b2716b112c182ac26b270a3105584964e178a1f13049382a9c58020c53058185ab4158a09329d49c2f14170a08d1065c48a4e3e262c011b364b24e3eb60db31249c252c3eb216e89449c94441ad9309384098304c7e270ba304e182e4a6e270a070b9c49c4e580221809d89c7db43e261e7d04be8210a7a270c3b0f1d82cec1476093b0b9d8371c164e0ac71f804b84e1b9a09cd1309c7ac42e260b0b0fad8c68244271eb10f4885a4412c20d8906b84e04e102609b306d98796a402709b30fd98bf8e1b66087305798306c3e1624e099f1cc1c41ac221629ef1c7db43e260d5d04698268a73c70b6d06b683734139a31a09f71c7e343fbd2ee385e287fe459c62325169083764184e0a3b05fd4b38e178a1ff906bc88c945a4230e39b618581a41c71fff04a58326c19d216e90694822f256c71f6d0f898357419fa364105094d58e13fa169d13468314a52c716ad04994c58e1b6a08de90b1c2bcc2de60db30bd987d2c2d9639189531c358467b9326386b08e6f244c70db5061f4f18e1b6a0c8e9631c8ef41b8d34638f99824941a3e0bff0b7f89db240c71e3b1fd1cd4b458012fa3861282894124a3ba391988ab343eb616db06d9879cc141625a386458ea8a73470b6d14d1c306c2c360db30439826cc6d470b0b0f058ea8e10021eb10b5882ac412a20b5110c14d28e10222efc9251c200412da08d50faa8e08c3faa16e506a0884724e4717470463828ec12760c27059388a725a470d5d0b4e4d48e10021eb1060d8786c1b660a7304d982c2c13e61e910b488598412c208110bf0835c42f6e1e6f05404e08e7486176c9411c27cc6f5a0a731fe64ff0e199a088897e1c20043d620d1b0b8d87c6c1b6608730f3982bcc3e1616730b48835c41bc20a8090e1c7ac416163e831ce64db0e14760c269361c28ec2d8d) (ReplayFast.packedGroup 6 0xb0b0f85836cc10e6094b064d8c72c3f6608bd0f208f30c1501368f84d888cc45a1a2acd0fad85b6c1b661e7305798282c1916210f0f5087bc413e217a70b4b859347a1e2b0f965b8290c4a1e372c9e87c2f14100a3d9304b34943e184e0a3b0ba38249c4301210f840087ac4601e09a106d082242741f0dc7051d830ec581d220f8b21835f4726d2c0f86e385f1c1476093b1407c5d1c78ed300f85e28cddc77ee0cf70bbf820146d6d3bf79b7b8283c67ef08010f5882f147b260ab10b5887cbc2ff2166f0be88374461a60a809b7bc2f14100a164d1bfe8addc69ee3f771f588f92269ef1747051d8371c14861643115b8fdde7b260ab10b58830bc1b6a31e095bbcf64c179d337791db8e9dc2e8e0ac7051d85cec150e0b3b0600821347cef08550fca830544cef08950fc04e9de6f6e0b1f1c3b8213468ed3c778f43891da58ef0bd105584d1de6962247799588300270ef0c3b0f1d828ec12760dc70593886026f6f164d19db85f1c12763c4c99dbc9adc148523b7867b85dfc2c9a264d052189adc2e8e0a3b061382c4c194636b79ec9858ba4d6f25c10f13834ec656f098710a448ade3dfa0afd1b794b2de6a82278515d08c4ca716f176d04d48ca3419d21ed90bce831e415ba091c9d9bc7db4124e0b27051d824ec1b8e08c71d208590a726f08010f588268417420b189f1bc5c4c1956095b131bcf09c16493a378bb687d6c19b60db304398252c2e3638570b7487ba414ce0ba91bf44ff5e1ace28191c2b821cc15553bd78f1487ba257af3857132b821cc3e560aab066d88bea4baf176d0b898794c3d86261a90ebc59447e613ed78bb685c4c1296174b06d9829cc1a361f5b05ad82e4c182608130f618218c123930d784da8c5ca41af1eb10f2d8356c1b660873058587bcc1556161b06b882c94179a0b9917ed4e55e2e260b930fad836cc3f361e5b1b2bc248c182526578f74878a41002176d0f7485ba42c520ba906d48ba5a70af1fb305a585c6c3dd21e291ff34be5e10020c010614858a411720a81066887b043f012d97840085db43dd216e90b14878a43f5217a9174bcde6c123936978f5887ec41b6237170f4282c9419560aab0bd9821cc17e61e0b05a587ba42c520a2915fe4dc5e622e0b25065582aac2f660873042d82d2c1ab61ee90609828a4642d311784428885c1b66094b0fcd8796c3dd20c13190bc78a4124522178b898346c3eb6261305c9879b46fce095b15738356a7fcf176d152d824726fcf176d04098304c174621e70b768248c10b60c5b0bd9821cc2de617eb16734879e2eda091d0f1487ba41a960b4b1573c5ecc10e60beb0f798b39e4a7617cc9a73c791c641a0a8c9c73c240c1a7928e784ba8ab6c76f6276706d387a5c5e552767840087ac42eda2f2704408364418e209010bd888e9c6ea60db30fb985cac1a361f5b0fed8247450f61ee90b7485f743f520ddd05d48204c1ab608730f7982aac164a22fb050c830cc3e5a0a11044848e9e2eda17131153836cc12961e5b0b748204c182617dd0be98270c4d4f091d05c985c6c10e60cda9153c5db41a36091d143d85ba42fba350704094c29e2eda0c1b1f8d8586a5e4f08010bb685c4c73f609650bb28239c1a020bed14838270c530e3d4717638b09c3cda0c1b0b0d836cc10e61f5b06ad82e4c784f17d304094b09e3d621713041982e4c3eb608db0b6d836cc2f661e7305798252c15d61e5b0f258322c2dd216f50409835c42f7217f10b348fb1e173208909763c5c4c7e8e1e6d1a638204c17a60b931eec8fe343eb534c78f2d8356c1b660873130982aac7cb13f478f588306c12360db30f3982c2c3d5623479f2c835c27a8f1eb10b89836c47b0e338706d98592c17961f5b130982e4c3cda161b048d821cc3ce61e0b05a58356c3d561ee90b748204c164a0dd30fd187fa415621669054483162670f0c1b1c78879b27b0f1eb10b8982e242e8a3a8d0f364a61e2e261ecd047a89a1c1726368797a987d6a4d0f17131a838204c2fa60dd30fd18921c510e16e89243cfc1c3dd228878ba5829cc121616b09f83cbd4c2c9616691e8382c94155608730f0585ac27a0f1fe914154b41e3dfa1ed29a83c5d6c3ce60d0b0b584a41e3d62171306098796c12b60d5b05ad85d6c1b6617b30439829cc3ce60b0b0fad85bac3de60aab0ba58342c15ea1ee90f6685b341ae20b930ba282ac4164a0a89050c8224273f708010f5885db449f6287b0b748deec2fba09a106d08d5ec102522fb8b8982e4c3e8a1e850592493ee2eda091d068d836cc14161e5b0609885ec11ea16b09dbdc5db4143a161d0b8b878dc1bda321a9abdc356c10e63eea9cbdc20043c820d4104fa485ee2eda171304098304c178609c3048e8346c2e360db304398306c19b622610f364a1ee2e9633bb05398270c16b60c129bddc5db42dd22a5b0bee8e04a6777171304a585d2c1b660a730fad82d6c17260ba30409486ee178a0da90bd48233c118a17ae9d5dc2c0c12652abb8b14829843dd20d191b4c8352a69770dbb13d08acea717708010f58835c43d9a1e6105b682244136a0dc105084acee2f761fbb049d85cec118e1f27181d494ee1b6a30709c9dc2f1415b208cf141585a143cc20b190b6585ecc2de60d4b0655822442dd20b990592490ee2cca0a3b05834a0ee1b6a0b6c981dca2046e61203b8fbd857ec48f92fdb8f58879b42e5a0d710f308224267b70c3b059d828ec2e760dc705638a2042c8529db8bb68252c2e960db305398346c16b620b3048e4ab6e17861e2906098f5cc3dd12cdb8f5885db42e26219b06d98282c129608ab124982ac42d622a5b0bee8377412a20bb30fd985ecc10e6083b0f858336c1ae216890f4482c9418663a5b8f4282e4a54b7329b04004c96e1002176d05058252c4926211b055885ac43dd2091d05e0879046f371f1b0540879cc2ce52b9b86df878a43dd23d9b84a585d2c1b660a7304d982c2c12163aa290cdc200413660b0b1d518242c14e6174b194dc7ba42dd21629043482a026937176d06f78287c5032)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd4b06d985ecc12560d1b052d858ac10b656a10476834a42cc60c390698829e2ad43176d048e8288c3f5240a10b1c5aa8610020bc5056c8293c70ae265704398252c3de61ecb06d985a44d08209b305f082a02b1437f2104775a2866c4a176ca450c5db469360a5d060958286663e176ca050c34c410f17f2186da857e4178a0a0d3c1082634b6421eb30fc68347ab643176f3690894ec2de61ef30bd9821cc2d960b4b32205b486e242253b040082bcc2de60db30bd9826cc2d964921b42082a02e2430bc50bb6894ec15e61ef304f9836cc10e60a7305e5824ac1a360b4b0b5582474164a08690f9985ba41a3e0cdd056e87e6418f20a4f045782b643ff25dc0bc10c2f142eda176f24609c304f382253b0579836cc1796092b068d824742e7a1edd066e82b741a3e1f99063c829345d3e0a4f045782b64bb830ae306898309c2c4e0a3b049d85d1c45fd79c1840085db42f3a099d06ce82e74a9826cc10f4885984150209b305d9831cc1b6617b30539837cc1416094b051582bac10160ceb1a218cec4d8816cc18b7985ecc2d9625caaa60c20044a761ef3043982d2cea820ce8a460c34cc450570c1a5a0894ec2eda0af30f79836cc10e61ff3068d8782c1696091d0b7487ea410d23592a5a0c2004f28265410540894ec3de6087305a585ba4ea830dc105e08fc92ca830b290b3088172f28308010bb6826cc17660c7306d985ecc14e60af306f98282c12960a2b05758202c19d61e910b4885ba43dd2344319d8859841b820a5d0b2e9b106e8820acd057a5d1063ea22b10aa20c33743f3164418bb6878a43dd2099d048c5a1062c520a610f0c5c10610220d70a820c36a4150160418526836fc141e0bff1dd15be063d6209b30fd9836cc10e60a0b0f8594e02b70308010b5882ac416a23f30a9c0c5ac415620bd104a8835c2bb031e2906745b60614c21718a6c0c30ec3c760a3b049d8371c164e3730acc0c30a463956981840087ac4d0024e813e408364414e217d70f1b8bdfa9d031eb105e2859c4142e171706f382a5c466208050fad8799c1b6617511ba95f2063d6217133c40878142f6e0def050f8de7c1a3d7881967f82f142eda57010676827b42dfe0cbf0ffc820142f5e098f2e80878baae030bc50bb6968043ff20805147f9940415da0ded0f5f85e3c165e5d018ba88cd4c2d6226ef13c68282aca032acd119887d6c2db60db30f398282c19163d1f1d51828bafc030a43115b8590adc030c010fb68371c2f8e0a3b049d830ecd8015a0185ff8ab3446621f5b0b6d836cc3ce60a0b06458cfdad80317470f43821543f2a17e50ff285a74192a1f80b400c85fc1b7e0d1f054b85cdc141e0bff0b7f8ee8a6fff0a431e408590a77ff387f0f894affe7dfe164306e385f1c57420a3b049d8c4cc124e1627125f487fe4b660a809f7fcd50415fa1efd1b798290a75ff1e91053087984608522ff849385f1c59c12cff8f7b85fdc5a1a37fc9c7fcad0c2c7128ff84e7831bc1b5e175117bfcda1c4661377f913f87db24eff1f6d061d82cec67b60a3b0b9d8371c184e0ac7052182c4c58fe0d1290bfcd1fc180a0b670f2b87edc2fde1e1f1dd185bba44ff0a430b218b1fe147a2d229a3fc7c4c7b7e387f8ba38231c1476093b06e38309c164e0a430b2182c4c1a2608d311204f6fe3eda20bf051d8249c4d7e16270f13824ec1a7617c704c38a1824d7f0b1306898eb04797e294d05214f2fe3eda0855199f87e52497f1f6d0f8982c4c7a7e0d12905fc7db4150e0c27042a87e5416260d13199fc7d743c7a169c9e9fc228c2e4634209a9fc5db41452328d18e5827a4133a23429f1fc2f143ffe3cdf04ff8345c162e0a370b1b877dc103e0c1f052f829fc3efe1dff11988ab342c9a1f5b0b6d836cc3ce60a0b06458e1bc73be08051ec9834ba73bf34310fff8f64c1a5e0ca305898309c3c4e0a3b069d85d1c130e24769e6fcd97c11ce0d570f37835bc133e179f0f2f85d7c4662164d0fad85b6c1b661e7305058322c2e1e16a10f5882f14649e1ff9040282abc6dde17ce9b2fc7ac42e26281f060287814120a0d670b2b85edc3dde0def050f8347c2c9a381f13cf8de7e5d3e0d0e93cfcb2dc148616431b96835f4184e0a3b0ba38249c6e6208ef06b0894ec5d320b18974fc2f142eda1ff90402822bc1b9e391f1e8f8282c2c16090b06d985ecc14e6092b068d858ac2e9634431a7782474663f0add0f6e831e27a3f08010b5882ac41aa23f529c8fc5db413660bb30b39836cc2f661e7304a5828ac1a561f1b1a21824743f5216e9056e831e2703f16a106874a07e178a176d0b898e5bc183a0c7d0b3e8285c2fae17ef0fdf833b413da16ff0b268c93c100a098f0f1785a8466a6336e9b77cde3c2d6126ef8fff8d3bc117a0c9b0f4d836cc14e625529a77c20042dd21ee90bd48c3be12520a809077c2b2c2d960db30bd9826cc1616160b1ec94cdbe3ffe3dad0f7482464117a3c950b654e5be10021eb119378364417221e37119887d6c1b660a0b06584c9be795e306f054b8283c17fe2acd1c37c2004164222ae9837c59345b5e1fe7067b825fc559a249d0f474aebe1876174712e08dfc448ed2daf9b5787a84134e17171d0788cc43eb60db305658883a6d5f2a6d0fdb8787c559a249d058748abe11420a809e57c300413620bc513e785e4418a20af10b788269c1b2e0d3705b887cdc46622acd0b2687d6c2db60db30f398282c19162e2f04028f64c18ad2e2f8f8982eb4596e0a430b218dcb4184e0a27051d858ec2e8e092704a382d1c6e623aad0ffa82b4c3c5927cf8bb685c4c6d1e161d04a18350c2e8617170f0f825fc15da0ded05ff85934629e0a0b0b058782c1b6617b30439826cc1616092b0b1587bcc469e2cb705218dcb4184e0a3b0ba38249c6e62253b069f48d3e178a1ff90402831bc165e0a7912c1858e2629f0bc5055885ac4649e08050bc782cbc571e304e9927cb2dc1486372d06138789c14760d3b0ba38cada609f1eb105e287fe418de378f8558879441ba20d7095c7c20043ffe) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1eb10b8982e4c3ca652f10f365aa262e261e5b06ad938248c120db3043982d141a8a1feb0fad8586c155a750905c95e22616062962ac44cdffc3e25688985928ab3411560aab3044c36cc10e60b0b0f058f64ade131e850b4285f34685557098bb685c4c11da0ba305c98e55c3eb60cdb0b6d836cc10e61e73050587ecc4b454d0986e19f822ea130bcd0f3655426178a1efd2a78514264f920aaabc84c2f142f0a17230f9c524262e261e850b4282e4c2f9a5070bf04c5f0cbc130b9305d1824729c130d5b2304821cc169227f0a304c7ac43cb60d5b06d9821cc16160aab1f508db0284130bc518568ac72b8130c010470828b411120ac116be590261a760afaa204c300413621f6d0f89878442c220df10fc082b8415320ca90b6085a743daa4951059a89ec418a57bf18b898252c2e960db3053987d6c16b60c13040987e8c18c60b930f618a76aabe30bc52fb887c4a8be317dd048e5e7c613621f1306dd8249cc3e241b106f8587c63e26092705538314c3ec63abaa778c96f4183576f18f589abc42e2566f18f5882c2c1716178906b85abc6165a172d10b05cbc641de7d50a978c7a24155962f18b6587b2c2f66087304ad8316c6cad74f198539cf42a9e317851939593c62e267b7106568e96c164968f1b9d8837c291e3088505925c3c62d861e12a878c282c129640f18b7497b443dd15f718559822cc18a54f718f3c82f62eee3171305c98288c128a2c4cbdb8c7ac42d12098905c4918c43cd95371840087ac42e26168906b8820242ca21e6d0540820cc3fa20aacbcb8c282c12961e5b3f3885ac43dd208390609505c6e8623bd6bf38c37cc14162bfcb738c7db43e260afd0f7e8cbf2cce31eb10b898e15c4cae4f3104398252c1a962c4d0f65836cc2f6616530b8c820ac2c5617f11fc9511c612960acb0455833a4faa21e990592541c63d620d1b0b8d836cc10e60c1b0f85919443cd957b18f588346c2e360db30439822ac3e1636c0b9d8c314ca7631efd0b91828b43da57db19b798fcaabb631f6d0b4e8fcac2e8e36f3051d85c8c180e1738acd8c24ec19f60de8a4d8c7c4c14f6092704a4906c61b5a0c52bf58daac4fc0265310621836f42e8e36f3051d85c8c180e1f38b558c7db41b8e0bc7051d858ec2e8e0a0710e585a72d9631f6d0f8985a747e56357d0463512c61a36171b0f8d836cc10e61e73050587c2c2ce63d92bf98c35c4be6316850f66858229e631eb10b898e15c746e087305c987c2c15560b4511a35ccc63eda0c3b059d828ec2e760dc7056385a741b7a0afd0b21594c63eda7e0106de85a72b2630d1b0b8d87c6c1b6608730f39837cc14161f0b0b3987ac42d623d931d518acca8c631eb10b8987eb43d9a16cd19d6835c2a46317450bc4588c63d62171305c985f342fa60a0905925d0c63d62171304a58352c1696174b06d985ecc10e60a730fad82fac1556161b05ad8304c10261ec305c982f4c2fa61e6d0592828242f9973d18f5885c4c12960b4b0ba58a76c1b66087305398ceec3fd60aab05ad8224c18263ed738e8c254c3ca60b250f369fb4617120aacaf68dc18410016ed19756835b29da31e5135685db46e9a209510b758d6542d617ad1849d8589ab5a309a9063c5ab4671fe16b0a568c200415e60a0b0f48831042d617cd185a885ac413ea4cd197908582ae9a31ecd04a887bd2c9a3080105798282c2d2209c105585234613661fb306d9821cc18360cdb05b6959441ad94f5185b6835b43d621713059685cb474215b51858987fd4144e73518b1d8251aa6a31eb10604828242e317d51851488d0abaa31f0312f85b5463d6209b30fd9836cc10e60af30f8587a4465c21690a4a8c7bf4145a09d4a8a8c7ac43d22169106309c102bca31eb10b8988cc473c57651843988072aca31eb11cd085c4a8ca30cad06b85e94646620b6d11988f8441ad972518f58826cc3f660db304398306c3e160b6d06b6837345f9164518f5885c4c129a0d4d0b365a14655660b6ca428cb4343dd1705185798e1b442e560518f5885c4c12e20c050502858143c0a09050b2b85edc3cde1eef06f782fbc143e161f05d8821c415261e932c50879542bf24590aac8c29843d2165918b4c82fa28b230bc50bb699b84a3c20d1f0f5990f8415b20a4f2548826cc17660db30bd98252c159617cb32208bfac3dba5440a548c20042eda1fff3bf0826d4e8220b250536821b418da551105009a1042c520a61056585b2c3d960db30bd9821cc3fe617ab0bb587bac14b6160b06a582a6c1ae60ce91e8e826a4117a1e150f3182e742e820ab105a8828c414ea0d0caa88c20042eda0a8106d482f842f320bcb0be587f2c1b6617b30439837cc141609ab057587e6cf4c231cb0fb585dcc5fd609e5051485b742c460c210b5887f443ea233b1057a5d0461002176d0455832ac15560db30bd9821cc179616cb05a59a104c8820a8117f5836a4a88177e1840092f8415026841053085b2c7b021e90a5f0c36a417c216911b5685e6287c3176f043a97b84cbc2098d0bc6893b415dd65e1974f91786149a6ee104938ecdc147608e31ab0547863e6668a105928be341a355ee190be82a1addc30a4d1dff89c84541a303ab370c2f142eda7fa136308347c3d662e9f0bb7821d49ac27f6104d9859cc1b661e7304a5822ac3e3616e905928247417520a4f056c9f182c1c30b3b1d0093602fec3476139308ff9c1a360db3045590982cec317470b4e51d8610020bc5056c8293c70ae08730f6587f2cd0820a8106d482f842f314d6185e285db43ffe08ed23309e9841b660bcb05cd9a98415b20a4f04da8e15c3c520a030439831643d960d110f0c51986d5426a60bd30c252c15966440b530c78a43dd2726185a5821cc1556426185929f1867c7e0a4d10bf5b1863e660b25045582aac1b660873068d82d2c1ab648a117415c186156216b105e08790415017fa184c69ce84178a1f8d06c685e341a3e176f057787accc742087513cf5ce86d5420a6d1feb58e86178a176d0ffc82014115e0dcf1c8f8d3bc1296) (ReplayFast.packedGroup 6 0x1f82b4dcdb4a4937317b5046f5c6e61a9e4b5919468cc343d5e1ea905718bb8a9d730ca30afc85d242d420bc53d9c85f14e57209a524ec5cae63e2649390f5885c4cfe720d4f36a885914168a0d452f8c87abc15e60db3058587d6c1ae20b9305f88294cf3e17f398fb685a64aa72169d12be8237c67c61f031dd05ece6178a1f6d37ec82694e27269392a9c85a743e061f83287485d7419a20cb8aa9cc340ca1d2203b0668825a4713969398f89924e6a2727898b89cd04e41a9d513984fe8cbcc3f0541398f58826c42e261f1336a897c6415e616f304f99a2641b6617b30539828943d0a1685058587d6c17d61e1b1309835c41726096d06448274c199a17cd06f88314c73b24ae90f2a8f2b419fa1614b7ecc26c4178a1f6d0f8985994bdd252e90f8282e142f0a0d4f16868ab341be20c53132b826b42ec61e030b4e933a43d3a0bd917f58be5c7a3949d984d882f143e264ad92f7482e142f0a52e906a7837c418a6164504d685d8c3c064ce90f5752b66105e0dd925ac85a64b3d20a290bda87db43e2608df346c834741a061f830b6982ff2d1b31f6d0b4e9c1643d3a31cb17f5836cc7a3a1f4b0fad8352c13d217b30b658216cfaa21f7d3bb852d663d6209b106a79fa642c8a0d45046e8238c3d5e2ee305bc87aa43c6220e306f8836cc17e22fccb8acc2cf41b7a3e0d0b5e9fc642bf217470fa38231c198e0a3b0b1d824ec1a7608bb04bd85bec180e0b0706138229c2ef61e070b5385eec19f60b27040398164105e70590fac95262e0b3082506129fe62c0b35ee905f494c62ff331eb10b89820bc1bb27e990b4c828a470ae1ee904398252c1a96174b0f858232c3d960aab066d836cc2f660a7304f4820ac2c56090b3ea88830c1ae21e450ba28b1342ca60b92bf4cc353ce63216450f5753a663eda0b1306898228c4c8146998b7d87bec1476163b04938289c4e41529984008221414522d0d15668fb345e3a559105405526614524850b24ccb434559a34eebc4cc314cb13317633c445a26615e609f306d9829cc3eb616ab10865fc664dc21f6caf8cc20043d22169105f095c6614c20a80b38cc2f143e260ac505718314c16461e12b98cc2b8cbd11531984d882f143e260ca30f0985d8c15c60c5305ec954242f0a79090b9c859943c120cd1166987b84694a0aa8bf0cc334418520df10fc087ba440ba0c890f608252c1b6678e8b50cc25143c8a7c18b90cc59cc3f521e730f8d82472f8331eb104a582d2c1b660873058587fac3de6161b06b885a443d220c093c74825b42fc20aacbff4c79842d22098906b853fa610022acd168687ba42dd20929282056fa6110a2d0d16cb52fa6135216e8b9f4c7f3416462d06b1f4c26c4178a1f132cf485c943d8a16c50629837c4164609fd1be4567a613620bc50f89859943f0a084506f88b30c18a55ee985e287c4c19467ae90b3294ba42f0a231cbd74c26c4178a1725120152ba6753a0cd1060654ba613620bc50f8985994170a17851e29533a618021e310b468e14c3c423320bc74c20043d6209b30585887fae1d30ae30f09543a6178a3ed316e985c94118a2002b7b4d45a4aed14f698b3d82c1c5c615769a1b485b7c741e0a4315d7828ec150e0855060a9ab22c6d31e8f21b4cac3cfad30c010fb79a5a4676e1747051d82a1c7ced45698615878ac409959698f818290ad2d32cb7160787dbae2d30db31709545a618760b3b051d85cec1b8e0c2705638a512ecd32b253928999a6183660890b0d5e9a6184a0a2511988ab343eb616db06d9879cc14165c6986458f64ad8d30ae306bc531a613621f1305a687d342c5e0ca32da8561a618021f6d0fb2823943f9e099506518261c5df20b12b7d4cdc843cd94fa985e287db43e261f43056182c742e5e55a905899bca41b0a0a270554858ec1af55da9852c82ea41ac61e851215556a63eda1f130fa185cbc4a9634790589526a63eda1f130f3e87ebc2f060ae30be39eb441a254ea99f63833a2ed531eb104d987ecc1b660873050587c2c15620d710f68942a2c553176d04428cc34c9522d0d05d48995c1b3a091cb254cca341452088504ec82c94147233430655542a61ba20bb71d068344c61c61778b794c328c16263479045c55ca6100216b1106982ac2f65373290f0d829cc13e66d28b994d0ca41b6a238d2f2850ca616160db305799b4a61b6a2c6ca694c7ac4c4520a0b0b058782c1b6617b3043982e2c2ed61f5b0b758276c1556562911d99d344c9e20d70ab14c7ac42e260b2d0b9682e4c1ae22bb104a8835541be962298f5885ac41562095110885b0a63c365e50a614ca68c507574298b26950a6178a1f130fda82654150e16870f438261c1476163b049d834ec124e094704e385f1c3c4e53c905d285b6416260b23062982ff4615553c98f898590c148633fd1140577262e360d5b30e4537261b7617bb0fdd828ec1276173b06e38231c3e4e2712b8e4c78ec7f462be0b0e4da284182541c9947385cf43e7a321ab764c2aec2d760a3b049d830ec501d46c98fff85e6499920858b564c30043f2a31490b8a8a002c593084d187650b2618021f6d0fb28239417294cc985a28280ae9931fe90fcc553263d0a1f7d0fa9513263dd216e9059494102d19316a139a4523262e2609b30fd9836cc10e608ab06f58306c3cb60cdb06098204c3d860bc305c9988c417a61e6cb9a4c7d64ba9208730f858fa849a915d498b8d9a28470ad4d49b0c493122ea930bc505528b00475fa1658bca4c7ac42eda17131c2b8c29ce7a22d971cfd821cc6f761f2b055585fac19b6091d24848346c16360b2506d985ecc3cb63e37060982e4c45f60b8912eb531262eda484918539cf446f76091d068d836cc64b54849b45085cf41a360b1b0b8d87c6c64360db30bd9821cc3ce60a0b06f58306c10361f0b066d859cc2d620ab1248494dc4a3c15d89840094784af6275898f308224417c20d9924905e62670ae08730f858fa84c31274f1132b586263e7a2adb20b85fa263ca66230af44c30041af20b79049085da2ad13))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16c30b4e87d4c11ba0ddb048e821cc1a521e2b049c54b561416094b0f9882ee414520ce8b66ac20043d620dbb05dd85eec1476163b049d8309c2d4e08c737ca835c43ca253550fad8336c1b6608730505828ac11561fb3061587cc4418617d1187754d562e261f1305c98294cf1315d558b5a87ac4832a17c50612825143c8a164506a7965a41b8e0bc70be3828ec2c76093b0ba382a9c194e162737ca835c43ca27685066f85e34675629a31e388cd4c2d621e6d05058582c3c160aad06d985ecc10e61eb505c5820ac2ed61f5b0b15836ac2dd60aab0b3a9ade2df2b1f6d0b8987c4c16161f0b0645836cc10e61e7305058252c14561fb3061585b6c7a3e4515192182e4c131a178d17f58294c19be08dd062985a742ec61f230509506563eda1f1319468353cb2d20dc705e3828ec2c760db50ba385b1c154e0ca7046f9da1458525899066f8314c2f1a29a30ba88294cf4d23353344485ac48a2a0c85050596a941b66169d13098348c3cda0ccd0f6955c56167a7f190ba387d1c1476163b045385a9c8a2a094b19a9836cc2f1a1f5b066f88cc4ed0a6a192df4514562eda1ee90b748d3bc1a527218b88ac57e4a22b0bc5066c97714148a1725065297294fe32721506dd8b61414760c4d06e39071419bd7215a132910543e0e0887049d834ec2c4e1fc7139083134fd8a0cdea20ac5db4d9ca1e9d36f28353cc7ca0cdf06269bda4d3720af30f799a2641b66087305e58346c1696091d132b8f47417520cdd3a6458f962f1a321119998a08cbe316de584d882f143e2616c50f62823141be20c53067e8348ca5ca0cdf2572858ec2ff60a07065382f643da60ccd0b848872c105e178d3d348e68a95cb0bc73b028590aa5cb0c4d061689c843da63bbd05135b3963eda169d046e92594ec0a0cdf062689c84184e0a27051d858ec17f616c70553835ec140e0ca7040085db4daca0d4f34dc82bcc3de60db30439826cc1a360b4b048e9159489916d6585e282314c7d21eaf05ec940928acb69b90f79821cc16965aa4a4b2d859419be0c4d37b4585962f1a29a31ecd9dbe44e260a2506e38bf4c16da0d6d051d85b343d9a26130b63836ccb54a50f0a132c7db4bd8a0dc705e385f1c1476163b049d82fec2d8e0a070b1389c84131a0c4d066f8f66ce74a0d4f132b946943d3a36ab0614828a4105e08a30b9c93dc42c2573a585e287db43e261ec504628314c3d5e0bd916cb96a942d3a1e9d06918daac18520a290b9c820baa34b5aa50b4e586962eda1f6d132b96a942d3a1e9d3b52cdaac5fd616290474833744fd55aa58bb68237411c60903054a8bfac1a7a179d1de4572962e8e1f4704638331c1476163b049d834ec12f60c0706e38309c114e0d07052385eec170e08072e1285ad48a4a09b10f898effc2c860a430f198314c3dfa08d30b2a8584c15c61f0d0b8687cd43e06164906e251496167a0db5046f9c89412962d0d06d982c2c3eb61eb104d885c4c3e2608850f4285a14105e0b9306b88274c191268f0b912c2f14a44b2d97132b87abc118a0d4eae12d3f14167a0dbd3c128337c2f1a29a324425e096189a67190f5782f642fd25025a94c820bc19461f392fe2c5ce419a20aa8a7e2cd6cc19be1f133b0285e345346164305218c8443c660c5305b687bf4159a08deaee2dbb141b7617bb051d824ec1b8e08c73f8c8b614189a0cdf0ba4857e42d4241c5af629fb16ec0a2712af62c5ad44e256ec5b88282cf41b7a16bd3f8c85d1c3e8e08c7066382b1c1476163b049d834ec2e7608bb04bd85bec180e0b0706138229c2ef61dfb0f038291c2d4e0cfb05c38201c16761f490b509ea1419be0c4d05e2857e4968a16650f829c562968b0c0104d882f143e2609a516699da14828a53190651837a43c26176305718314c17b209fd3c8485ce484127e18a0a2c20bc1bb24045064187a0c13621f130bda9626411be165506298294c164642090f09837c415c60c890624821243d5e37cd055a8d3bc2d2a0b4b0fb4821cc1ab21ef336948353a808b08853ac299e142d2209e132c287c0c79a567858bb682bcc2de61ef3344c836cc2f66087304158346c2c560b4b0b748c90cd109758586a79fa649fd16585860087c4cb1320c5305919cfa413fa42091f9587c0c17d20c991b268b5329d0b282316795da163e260db5046f91a16e7d27898bd42c2f142eda178d0afc8a68c7b361ee90b74830a43d524b0504d292214a10a082f06ec912c41a52688594a982472910b32111de8835b2a10b09b10f8985ad41b6a08df2c4c8314cdce253b12ed8837c417b21f89057187de2960b09b105e287c4c2cca1f05317c96414170a178506f88314c19122d9704e98af5ab20b082f382c95262920b1f030b2c5c416b4f20cdf0fa49fde42d4215f9350285ad4ec0b178d14d19dbe4144a0b6d0566926e2d40b0c010f8990be4f3f2271306e382f1c2f8e1fc7051d858ec12760d3b05fd82a9c3d760a0706538589c110e0db5046f94fe458525899062994ec42e46161305718238c17b27eb10b9c833042da153f985e287db43e2609a50bc294ba418a617630f018584c1146169cbcfcc20042f1a29a33b7c8289416da0d6d17e989ccc1b664ad1326882a02edf31713317c82db41ada16cd13998e3c41b663c7104558d382c5f30c251dd150be63e2617471391828ec131a0dc70b218290c534660f9190882db4159a0b0316408237ac1f30db53f008237afef3082f0f7c995e4131a17510b5099de62d62160b0bd9858acdaf16b798f5882c9464867b711b55835c412521ecd15385b5e6145208851b558308c12716579bcbc945e477fd797993908589c127617c71389945e62d6a16a10bc685d445346321105b6835b42d6216cd0f668b2c44c255a7984ba8313451c22dc111928b484ded2469906138289c2c4e16b5051d858ec12760a7b05bd87dec17f6160706a382a9c140e0c8704a38271c194e1f07275c820bc1bb21ef90fa485a84e37216990f8187e0ccb720d7d1969828a4110a09e1198185a42cb731f6d0f898ad346ac6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ea53176507b6178a0ba53a7657bb6985a57cd34569fdb410e66f6cb376cc844d9ea6c2cbd76c2a1c2d0e1e87051d858ec127662ed8ba389da285db0be536765f3b6150e3f6d12445b3b61a2a54ed04ca5d3b65bd254ed85438fdb45dd144edb7009f802f1db0bff24c6563b67c7e604134c0523b62eda1713063e829f42cfa542cbfb6c7c2c89e95f6d85fc9b0b2dedb1df9257a53db62f6a1f6d0f899d9b43c861f4304618330c2fbe696d04f9948b414e609bf0f0d8213417ca0d1505b682654199a168739a882fd2d2db6e6d0be3824ec2c4e6c2d05fc833e42c2617feb736c81b4be3216cebb36c30043eda786d0be487f242dee080f04bb9b1b4a45a1f77042682f941a2a77acb636c5a4413c25f190b5b881b458c63ecabc36c30043eda63ad0fb282394173e0d5f0f8f91eb4a45a169f04269deb6132a57ad85439ad343d0d47ad8b4882784c85a5f192a668253c125a5d50b1d6c26c43e265ead3b96942b42e9a08cd060b825fce95a6c2d05fc948b419f215f90bbf822fcac5a164d31b457ab62dbe7e0106e382f1c1476163b0b038249c140e52ad0f73902b4d95952ad8600826c42f221f910428934b2d95b088f0afc9e3d2e95b16912f8c827843e9e1f033b16881b2d15b1e5b3a7a8356ae15b0a190592542b6fe5a60ad96a59b0b2815b5e2d0bc75fcb6dc5a45e0af96c213449d96f2d85a58356c95e9772d8600826c42f221f91042885bc4fc020dc705e3828ec2c76160704938281c9a596d2db4508a39a9a5b0bc50f899b0b419f20bf904fc85be43e6e0c57052b9e42418a60ac50fb182de2bc5b15f936165b8b619f26c2ca716cd28cab99762d94f8822d2ac5b0c3b3998828ec12060dc705215a8b63e06095916318290aa45b0af304f9836cc14e61e1b14595b0b650462702a616c346c5fc6171aaa16d40b4119d642d8f5887a4445c208010b4887a441bc25718a816db544be320af30b79836cc2f66282b0b658eb22af9b094b3a7a82d2a8f9b0aa70653884a2b79b1f130ba387d1c118e0a3b0b1d824ec114e16a7059391a129b9b1f13062689302ab9b0b6d06b687cb4a39979cd8fd98f00491a169cd8507822dc3e662f2aa8e6c22b478e161cd8bb683074131e17af04678f66c2eb24be8ab66c7c4c2e8e08c7051d824ec1b8e0b2716408590aa59b0a0b0f05836cc10e61f5b0b0d88cc4516574cdb8668e0aaa99b0b0b0645836cc3ce60c1b0b6d88cc41ad970cd8f588282c2c160db30bd982c2c2ed616eb06b8859d4e9a1674d85b68bf4cccd17b4d86138589cd69b0a3b049d8249c2f8e5888b1a6c7c4c1a8e0927198e8314ada9b0a27123c832e2ea9b0d6d38b48282aca9b1f590674515361b6a2823183856536178a243b1e19525362eda091d0f1182b7419ba6e4d2f26c2734a9916e4d8b8982e4c3e5a33caab26c26cc3f660db304398306c3e160cdb2f285c93611b21e9106b08237a849b3ed313d087e0ab89b0bc506228df22989b08010f588252c1696174b06d9821cc14e60b0b0b0d8242cc8a2778d27c685ac41b222510a7c6d5e341ad9778d85b695e36c8a21f330b9b8d18af71b0d270b93858ec1a761dfb057d8f34ac71b08c72cd889332fb1b09b105e287c4c2e4a0ca505628331418a60df10f7e97022d31b0a69052c52636166617330612828943c4a56f4bf46ce6cc45660a80b746cd44460e14e8d98389da3615e609f306d9829cc16161f5b36145aa36156272750b585ca3615e609f306d9829cc16161f5b0f0d85ed4bca208deaa46c7ac43d22169112fe90c3413120d71058585c2c1b6617b3060d8206c16da096d06c682ab2ae1b1eb10579827ccd1320db3053982c2c3c360d7105c4825b2861b08010f5882c94559a08ab0555836cc10e60b0b0f05835c415120de10f98831041501610d8f5882f143e2678f5045287a94174a0ad906a79b544be320af30f79827cc1b660873053982c2c10560d1b0fad82d2c70ae5d490f0d88cc43fbe6bf5052987a1418a6689906a2859141ae21eaf05f882f343ec60b6d04c68344c184e0a3b3cf85afd63eda17130f8982e4c13a60b4506299a264c552168504178984c2e460d6d04b682634199a0b1306138289c1476163b0ba385b1c194e1ed3067e94692adeb68991d7f59bd63d2237b10b308c10ab5eb1e9904f45abd610e65d48a57ac5db4d1422e832ee48204c2dd25cf5852e917c2d9eb0a0b0f059d3d61b6608730585913d62c366850bc7ac5c4cb8ea1fdf1f7187ccc5fa6627506d987fcc16160d1b0fad9a28451ce55750b058782c1a1617b30439879cc17d60aab0b0d85d6c16da5e5104099fa2418255575840082ac42d62727530ba82a043c8256753df88ba0ac2eb08010f588274417820d710b74820247d595675840087ac414021e4105188ba0c3d126ed0b93ac2004c8ea1eb0b13ad43c453a62ef33450571d6178a0de33c3a87abc3ff25114b23acb1dc43ae0d70bc3ac2f14e22a1f250b5282014105e42b504429fed61002649916868ab34ab6a0db30505828ac11567ab505928354446620a81046d85ea42f660ce91071834ac3fb260a0aadac200412561f5b11989a224164a0cab055585ecc10e6162b0f059ead41aa20d31054085ea419d21fd9043c5ead610021f310be882a0412520ce906dc830e2856b1eb10b8985f14184a09450f22859141a9e6cd5239a835c43ca277350b588a74c3c160db3043987d6c2c36318105c95dcd6131a178d3f1a8337a8e6b08010bb682c2c2e161f0b06d985ecc10e60a0b04a5828ac1a561fb306159145464862feb18e587b7415ba0929054085f443e621fd90b3c5f8d6100209b10f8982fc43ca20df1221a94f542e8e1f47051d858ec114e16a7166194d5418a61f5b05299cfa41b6637cd2dea8237a886b08010b8987c4c1b8e0bc7051d858ec154e0ca716618314c14a673e905c98df3411be1f5b06d996f5614160a8b0f988a94c7ea553d58bb687db42e261f13296a836cc1a361f5b05c98294c179a0c530bb185c0c135a1f830499835f4154e0a3b06138284c56c6) (ReplayFast.packedGroup 6 0x801044898e0c150216413e685128e178a176d06598b004124e1727051d834ec1b8e0afb1b7e9b9c42bfa08dd06f4824747f927548bd91c26d4ab995b238b668270c55c21e6cb991ca8ccb29953238f58835c41616170b0f85836cc2f6608730505822ac10160d2b061585ac415621751253e87b64f4fa0b24bf11c7ac41616082b0495835c43db20dd112525188e178a0b59043283194114a1ea505d282b643e922d4b2fae9bf0ad847176d0b89826cc3f66167306d9821cc3ce61e5b066d87c6cd1420c13040982f0c13865e08b7e1de1741002176d29618320413921e970fdb823dc19ee1ef70bfb858043dda08b7050782adcfeba16a10f9985ddc53fa094b06a582d2c2e964c4d06d985ecc10e60a7306da85dac1b561ef305558586c12160b5b04f28cec42d62650337de54b0e3d6217132461825341a9a09d70f4f82efc2cfe168f05bf85a84ba921f3337d45230e2eda1713264185c3c3c1e098f0bc78213c2f2e0b0f0f4787cccfeba0a8f3a2182c841142386f04d982ecc3f6616733ce6836cc2f6608730f3982c442e220a8b04558306c3cb6178b0f2587c2c19b61f1b26218f8041a8a64f1156685e243d0a0dd105c99f10c41d60dd30ffe87f8c84870bc3048e5f10e2eda0a690f6e8d86a988709512f985d10e10021eb120ae9b6f4534633ab3b4182a0417c27e83044887984db0617c50f4283064c7060d71058585c2c1b6617b3050585f2c15620bc10bcc58e0e13a238f105588b2c4cde16d83a2c18351413a20b25228482ac28b071eb106b882c2c1b6608ab059282d1478e20aad0f365fa0e15e61ef306d9821cc6d4576838f588298416a216b105058582c3c160db30bd9821cc1616168b0f79822443fc27f30a641c20043d62176d3e5e8259416ca176506ab85d5c1ade099f0bcf8797c1a02175f0f279fd743e6616a1054f8a39c1a2a637d06d987fcc16160b8b0b2582f2c3eb6650306b89a40c113e0db51e505940e12a21ecd0b58933442de969038b8987c4c19120d450ff095ff410e61ef305558586cfeda08910592993c43cda0c19044287a142f120ccd0bcc83164710217cf05c987b443d5217fd05578274cd07a5cfd0bc18371c178e0a3b0b1d8581c124e0ca704bc8314c1a721ed2abfec7db42e261f130f0582d2c1ab616b10558988a414a217510f68837442f9e0aaf2dbe87aa411d26f7d0f4282e4c13a65cfd1765879b4199a08f50ff18368c78661f79051d8781c120e0dc70453858ec12761f47069387a9c18a62c291c5585e0ab9fb09b10f898218418320c590bfe9a0f42f060dc705e3828ec2c760dbb0493831ec1be23ef306295bdf6d1320b25044887aac10c21e73048d949f2b6fb0ce90bcc820643fd26899044858df615e60a0b04a5822ac18361e5b0b5882ac414a209510ba887b44df7a08730605830ac16561ed9253e82c94f4fa1fe10448821841432527d06745e9f67bb20a310fd196b4294fb164506a2828c2a4fb1eb104d887aa413520aaf0518832243d121e6d0666823d43fc60da31e1987de414761e07043d858ec11120bbb06f85bef63d6217130f8587f2c19b6622906b8879b41a8a1fe10b66823d4164a089105c998af43fc56dbd8f5885c4c13660bb30fd9836cc2f66087305798282c18361e5b0be587c2c19b616b13114825443cda0d710b66823d41a8a1fe105c987f8c559a0891315ec374c18320c58be5ec5a84a9ba1e55336e9c2f43e660b1f0bbf85bfc17fe7f5d17d1836fae17b6f3d0fdf825fc2efe1f4f20ae93522de7b08010bb693f74163e1f370b7f82ffc3d9e7f5d06df8f66c1a2a265737ee87a743c52099d05ce833a43d5209a906d4859bce27a0a81289e9b542e27b0a611755544f63eda171304d987ecc71960db30439835143fc20af30505822ac19b60b25044882ac43d0a0c190f6882e4c74d609d30bfe9a0f42f060dc7051d85d1c414a3c32b41ec7c4c3dfa6e7106298278c1a4e0d3d0b1d87b1adfbb76a50bb653f762eda0dd539ee935243c3e0aed06f69fd7464361ebeb9eec5db42e260c7d053e859f42fde16930467923b4feba0cbf14d18ceac57561e6d0f668a0ac1b660a0b0f2d8e9ac2d6216291775823d411d20c12b36ec20043d620d910f2b8375c2fae1e370b9b85ac4feba1f33050585b5c1b660d1b369655376b1ba1737066b87cccc73958ddb06e836d468c66cf510099b0b2c1bb173f0f9991e72febb084d26ae57d7610021eb1058085c0413420da1050b85c5c152e08670f9985a8411220af30f79836cc10e60d1b379653576dcba725d06ab879bc2f3e1e5f0b8785a84b33a089f28aec94ec1b6a768ca0aec26d4182270510b485b9761002176d04e485edc116e16a114fe931341b6a599d06bb5c976c8ba17370b7f82ffc1a3e084f0f6785a84f652599d0b9f591763e66685d3c2ec343c2d426050b42ed01742f2e16a12cce98e7419ad405dacce91e741b6a639d0b508263c2f1e564d1c3751e76191e0d3f0b1f9ae762d42719d30c4826d49891639d840087ac41b6a719d06c89ba342d61759d86478263c2f1e17971e3193a32b33b0be5068a9ebb41329719d90099b3d4bed9619d85e2826344bd22e9d1b4e89a7452060975394e885e461da0b59063294a745005729d8fc685dfaa53b15f937f68ac0c3f1a0b1f0bbf85cdc2dfe0bff068f85d24a63a30ecac4ec20043d621713135c8ee7413d2379d05c987cb412da0dcd1881835c4150237bd0ba28ca942c52494d06988f50aa63b080105e285db415b223690f6785a841ac22d89129d9b544f1da299d057985bcc3de609f31a6c836cc2f66087305398d8646e120bcb0415824ac10d60d1b052d85a2c2d960dab05358216c13b60b4b1c2b85aac14aa346510ec8af24716e0b2533788c514bb5209d1066e82a04558a16e5048e5bfb63f1a0b1f0bbf90fb2afdb0bc504028328cded20b130f529b53297db0c010fca82154112a29b0a1f6d37b4fbdb41ed1876577b62f1a1ed6b6f6c5e3417cd4ded85e2897a469da0a870b4387a1cbdc20a3b0b1d824ec114a))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x54cd06d985ecc14e61e730f9682b2c11560c1b04798206c199616db05c982db450a20dc3065e8304ac59765032a0593c2c1912171f36c5834543f6a78cb23119a32af1970b3d147385c3ad1971eb104d882f14e3924dc906f89392cba96168906e890d2c2e1e4d8b0f8282e14164a17cf144e82aac3f86087322b450d2e1b6a768d0b485752e15620a0b06d982c2c17161f5b05588582c3c166cf50bd9821cc8c6216eb0b0d82bd43cda09c313095392e3d6217130fff82a2413120d890ff082ac4b6460a0b0b058782c12160d0b367a836cc2f6608730539879cc1b6a0d110b2587d2c17361f5b062585b2c1b360aab0ba585d6c13d2160305c9823f4164a33cb0f8287e8c155e16693ac58304c2dd21fc30f9483462db170811186b5362e97e6089ebac5c7ac4178a17130fff827841512098906c487f8415625b230f278282c2c161e0b367a87c0c118a0db30bd9821cc1b6a0b9b0fad85bac2c36089f0b0182e4c3cda33cb04e98333417c609f5052885d442f9e6cd30bf48238465a67b8d31c6828ec58020dc71b9853c2e3d620d7132f982c2c2e160c8b06d985ecc3ce60af30505822ac18360c9b0f2d823cc103616db05589042c167a7b2334f985c7c3f6a0b25231187c149c15410b8b898304c102609c319de5382e3ffe7b23210582cf42e3e0cbd0fda94c8c1422169106da9b02c113d420b86098204c3f465688b605d4c8c14224bf30b8f5502e3d6267f306b882c2c2e160db30bd982bac183609eb27f98c7c478e217a3068653fce15ea1e6d04e19dbc2cfe70bd1163b85cb414163861058652fce3d62171305069cbccd3e665f30ba285a2417120ab12d918bdc2cbe71eb106b882c2c6196170ab4f9c7ac43c8a094506b88f1c41616170b0645836cc2f661e73050582bac1836081b0b6d82ac4ad120af4b979c7ac41a2a71c926e49f9cc1ae25323058585c2c3c9e0db30bd987c0c15e60a0b04a5822ac3cb6080b044885ac415620b250518829442ea23dd9055c85fa4143217cf0fd1833a43fc61ea90b61995ccfc022c013aa485c9cc8120de8b2b9c2f141b8e0bc7051d858ec17f6203b050382f643e4a1f38bf39c26c42e260c8906f8982ccfc020dc705e387f1c1476163b069d85d1c2d8e09270553831ec194e088729d98282c3c166cf506d9821cc16160b8b0fad87bcc1556161b044882c9410c20885327887a142f9e66f10f3682e4c1ba20ccd04e99e34c155d53b384d882f143eda1f130b5882ac414a2175106e885f3c155e17f92659912cc10c2090904488599415e61ef3046282b141b6608730f278314c17960b4b06ad96df43dfa1ed30f5485b0c2d461fe30b4e8368c71cd4cb385e287c4c615a0a2d1da5512ce178a0889366983294160616ad0f71824cac1670bc5055287e9414ca0cb316008249c1a4e0a3b0b1d821ec1b8e1e073c99836cc15e60a0b0455822442d620b250430829443d0a088906668ce1af2670b0b05c58592c17961f5b26198586c3c36091b0439829cc3ce61e0b05a5827cc3d560ab1044882c943da20dd105578286418320ce90f5490f4c2cd14c33b81982d2c2e960873053987bcc1216089104309d74ae06779d30b488224410c275d30f05821cc15560b25327882864183266f1067487b441ba21ea90b3482abc87a71f7914158278c2ffa6e7104215d74e2d62622905288ff0c3cd979d3860087bcc10e61e0b06ad85ac415626229052885d443da20dd10f3685f3c155e0ccd047a9b34c3fc608e106d187e04e6461ea90f3496df43c9d6cd385e29e34c14ca2c0104449ba4c124d78d3860087db43e267e012b668371c178e0a3b0b1d85b1c124e1f8706538314c3dfa1ed324a885a8c3fca169d0fc08240cc6a709e305b4834f2faa70d9720e487cdadaa708010f58826c4178a176d27498a39c2e7a1f3d190d827241b92160114fe8252c1a960b4b0ba595f341b6617b30439829cc1b6a0b0b05c582f2c2ed61f5b06d587bcc2c36090b05ad835dc13ca33b10b5882ac4c452650326e4829442ea21e6d06b887adc199a08f506449edc415120dd10ff1837c41122179906db8368c170a0861055b85fa43e0608c528c98290c1b8e0bc7051d858ec4b263ed30fc387f9492a1519385e2829942d66088912c99ba4e1476087aa749c7ac4141e29a31ecd8ceacf6460d1538e493724fbc6681306b894c4c14161e0b367a836cc10e609b305c585dac3eb61ef305559edc467620b25378987f843d9e1f0334315bc4e1002176d04489ac4c2c820a413e688a10c6d556b13840082a043d0a6382a989c7ac4178a17130b5882ac4754662290ba882a241ba2168904d987eccf39a2acd0f3687cbc2cde0db304398f5a42d9a17f905798336c172652e304488274c14321619060c87b3c6d560ce91d3587a743d5217fd36589a0f413c60843069e89b0c1b8d6813840082f1416161f0b06d9821cc14161fb30b5882ac4a1e20b510ba882a043e5e17d105e0859bcbb0217f937ee94b8c3d9d7de38f5885db42e260db104a887b34e99a16b10f368282c2c161e0b0556820cc1b6617b304398224c2ed6085b05558cec4164a65030642831742c456ae3840082a041b525b7ca971c2f143eda1f033431836cc141616b105588294416a209510ba887b443e5e756305528369414ca2c01049382c9c1476093b06038371c104e1ffb04638210c7bc61f39065c82f641852175d067485a743d5209e339915d58e3d620bc505218371c178e0a3b0b1d85d1c124e0aa7063d87e1cc4c61fb33ce6821cc7ad21f0b06b8837442cde08c50bf48b0a4849a1fe51ba55898e10020c01337682a047ad21ec10be887e042cde1fe53ec68b0a46e95686384d8826cc16160b8b0bb58346c3eb67e8333768ea8c67623d690b058782c2f6608730b7582aac89460a4306e382f1c1476163b06238249c194e69a305f8837c43d5a1e11065a5a68e3d620d713db882c943e0a5ea33278879b2bd4708010b8987c4c199a16cd05c98274c18a61efd0f6985b0cd9460de105409f34472f65ca38f728daaad947) (ReplayFast.packedGroup 6 0x1eb106c8878dc2e6e16b1066c98bead80f201330565301e2d4246faba03c58fca80f0db530035901e11ce0d57134e9601e2d420cd92d0d5201e2d420cd906745401eb13a205cb003c285c2fae098f0b7f87e348ff54ffb8b8b878dcb1f60bfeb3fdc3364beb947fb8b509afeaf7f71fff05fc877fad7f70cd938ce52fee2e260b6d1930835b2c7f7226d06ca50fee177a0d83044185a0c3d7a3f2abafdc7db4abe20ca3049382c9c1476093b06038309c3ff608c7065c87ce417b20ae3048982574137a169cb37dc7e342e6d46fba6268306c2c360db304398346c1ab66f6cb17dc282c12160d0b1325836cc14e61e73068d85d2c2eb668a13c8d563ee3f1a719cb47dc20041a36171b0f8d836cc10e61e73057987c2c2ce6169128a88bff2cef71eb104428e15c145208730f74881743de61f0b3ff48b432faf71f1f046b85f7c2dbe673b046f82f14bcf60a450f9282a9482f6617b1f71952eac2f70de32d5d505ee166617332d3d579ee178a58bb0fef87accb8f60b330b9983094b4f70a25344c836d4cde9727b85e287fe4100a1eaf3fda820bab8f70bc52d5d85a94deb61ff90402836343d5e082f0fb6836d4f3764515059e98434124e0d27059385c9c1476163b049d834ec2df60dc70efd87b1c118e0afb2c2d96a942d3a1e9d0b7e8bfac3f063d1d0f81830a444e579bb840087ac412960b4b350c836cc10e62d0d04d982c2c3de60c8506b887a442d2246bb86f08598415015abbaa5d826342f1a0cdf288a8249c164e0a3b049d8309c118e7f191690552ee1b6a2013367a9da344e0558bb86f187cccee7668a1068d836cc15e60db51bd887a442cc22fc2bb9dd58ec1b6a3262b39dc2f143caa17b5329d834cc3d66713b0fef54cee3d625d890be285a141ae21fe1044882984d5c5553bba189d3c2ca77663b06f187ccce275593bb338835c2d277798930c49e522e2773ee326a4544ee10c20ae10670822441be21f81064487b041421563b85c68a39acc770bc50fef85fa49fb6623b0f929436c167a5224b11dc2f1490767e0106e3828ec3ef615fb0493944543ff208050f579616c105d483b859e9fc642dd226570fa38231c3d5278db06a753f6e9bb650db3f8c8231c12760b27288a56f6e3d62171305a28351417260d7105299ffac1afa2292b6edc3634d5194ddb85e287c942d4a1ff9040287abc105e33530bc68363419be5bcd3f8c9f8041b8e0a3b049397554c21956db84a58352c1696174b1ecd836cc2f6608730539826cc16161feb05f58586c12166f090b5882ac4a6e22d0cbc6dc58ec12761dfb067d837a4920950dba06d9f802c1b768a1344d5036e1b8e0a3b049394452deb70bc50bd287c942d4a469b2fcd83364dc364f9b26e49c724d1421fdf040287fe4105e1eaf19a99016cfc020dc705e3828ec2c761f7b0afd85d1c124e0aa70f7d87e1cb0b615fd3fcd82004180209b10f81910241ab21ea90674830a412520a990570833841be21f81064487b0412420a8124d88294c6f99585b86f4828a4651a654d06a787aa49209405bb38d8237aff37328d06a757e6e167a0cd927cdc2004178a176d32cd87f7cd136082f0bfc87abcf7e21ee90b749986c2f521fa90f2d824741b660b2918365966e178a08050ffc820bc3d5e3353228a5c66e110a275305149a224123a0ce90f2287ae48e6a0d9d2768835c28d371eb105e28346c2e361f1b2258836cc10e61e7304178282c3e1616730bfc82ac43d5e0dd12b94835c2b13709b527425a26e2eda171317c9912c410260c130be18370c123a17dd05d18b24c1725671b86da95934ed1a674d298d9d5347a3d731b8f309310aa6370801050d8586c4ee229a30bd9821cca99a0bf30f059fa328a371f5926a45e46ecc3616e8ac8dc5db42f3a64412d7a833a2a2370d1b0f8d836cc3ce6167328785b86e2d6a1fb50bda9ca34e499661b8bb68304cb9ea0812ad0dc20042eda1e6504b2835942eca1e1d057385d5c2cee0d6f0f4f8267c2f3e1f9f0f2f8257c3c020d010b7682fb4efd5601b8f7e89ef42f057feb8b42879847592556b05925dfae178a5f6b0baf87accc5d623310fad85b6c1b661e7305058322c2d620ab10528957ac2d6a3210aaf5c7ac4178a171f0fde9ebac1ae20a8906e882abc149a1ff90571953b41a260c2721a5828ec113e0c3b25f65ebaeca061e51054f85f3c2c9a42eb2bf658bae6b827ceaa175d66042e1d7ceb85e285c7c3f7a454d044f983ac174a0d150526953b43f2968eb8579822ac639670ad0448583aebdc240eb868a829343f295f6b85e28378c3e6662cb054f99eac18ca08a50f5282b642e1e1e4f27e585c7c3f6a454d044f82f94cad6756b859e9fd72aad70d990448595aefeba09b10f898260c150628810ba387d1c118e0a3b0b1d824ec2f0e08a70b5385eec164e686b3c3582fc42d0a7a2b06f88294c18a60dad04998368c10260b5b35448835c14e6174b0b745e1ae3d6235bd3cb85a1ae13620c890ff0835141be2369704168786c13aa0a730430827cc112167abbfe582cf46b82171f144082ef43d7a170f0ba387d1c118e0a3b0b1d824ec150e08a7052385eec170e0b27160087ac4136217130f8983754ee56797106d982c2c10561f5b06b8832241be2084d068a942ac2f260a5305c985d14a956089f06da8a08cd9ea3d10aa55d54243dfa6cb10be7971343e0616c332548793aa1571f133ed88dbcc18a62ced0b2a833541b29772b85f8826c4178a1f13144082ef42e8e1f470463828ec2c76093b04538291c2d4e17bb05c382c9c1be22c010506834543d5a522b3d158294c130a36f30629832d4138a78890f088368c3c9e6a8904095e8ae3e265c2b0be78e55caa123644a915c227c2caa1f3504f090d2ab85717130f28832142d620a0b0f058342c1b6608730f3987d6c1556175b131b82e4a805717a305c95ff2ec592171eafe5ca1f4df97084d1df853f2e3d6217130fff826d45ae62823367a9fdb4af9a68ad0b5882ac410e617f118f085fcc18160c2b0f1585a6c3ea20b0b0b858222c1916)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x164f1946832bc15c60d130613828ec2e8e2684a39bc7ac42e264e3706ea978dc1b6a4e47129d82bcc2de609f306d985ecc14e60b0b043587d6c1b560a6b0b558786c14aa0b932ca3835c42e8a48f0af1bc28fca9da2870a71bd0fb43e9e3e4919468261c175e0d3b05718789c1a257237860087db42f9208290b0785adc3f7a328d214b82edc131a3a0d06bc8c38c1a25683784ef87c7c12ee1fdf0b6f85f7c3ede1ee7046b8353c651a1eaf396b8337c852e098d3eeb82cf4fe32677b06da96f3411bd7dd794c68b7049b9a610d06138289c1b6a0a3b0b1d8237c2e8e47cca4ebc2f14d2ae1f6704ab831dc16de1fef048f82c7c3d661f6f0fde87ed4a1ae0cef316b85bbce5af178d1ecd9f25ac5af164d05f29935c15fa16430be3824ec3d0e6fcab26bc7db4df962cfd05438290c1476090333b05435e178a475738639f29cafce16ef0b269bda43ff2671b065751d5e178a098d0bc6836342dde6f690ffc832bc1a2a0db53cdd91454f2ae71972aabc7db42e8e16c728d25e55e3d3a3b5317f55a55e178a1f6d0f899315c3cfa097d0f7f87acc13be1fbd0fc185f1c12761e873e2b9095ce18e7ca72bf382afc2c9a2de8a12bc26345bd17c57a14b826342f1a2e7ca62bc2f143eda1f1337cb87d0c118617ff0f5985f7c3f7a0a4d05099015e3c4e0d3b04c38b7a2df2f09b105e287c4ccd2e174d0fa682334182e0bd70b7b82e7c19e2177f0f5985b7c3f7a1fb5214b82f14131a178d045f9bda43ff20d1530cb9c65e14760a870fca5865e180209bb06238351c3e6a0c8d0510824c2ad2f08e310c259a5e178a5c970f598583c3ebe1fdf21fd87ed4c52f7907214bccd4cf92f20ef220b5725e3eda5a17059e9145c3f7a0bbd0f5e8583c3ebe169d0ba38231c1476093b06e382c9cee2e173f043a95c5aee2f1e55382355c5e110a0a291c2b87ba410e62d0d0f7987c2c11961ecb05558336cb7b609e90f679f5443e060d7d06215145e178a1f1f0f73825dcfaf61fdf046b9fc64118e093b05939626c1b1a51150f9285a943ff257150f575685e18021f6d38e39159c2f9208290fd382e5c12ee47e738639b86c1baa0a4d200b5105e2eda088505148ed4cd11240e70f749c49c5fd54017b7f394b9ccb4e1f76b7f3c2ddc97ce1f772bf3c2b34fd4e674ca3f3c26342f1a1f770fda92f9edbce7de7049d85f1c40da5de6bef3c7a1c5bd15de7994685adadbcf09b105e282edc741a1ff916e08344c2c86206d0613835f42d6e0a3b06dd8581c2ef20d790f18829141be208850514911c417e20db32bd8820acc55152e7843a82f143e26088505149039c176e3a0d0ffc8b7041a261643061387bf41476160704939ed1c18a540e78f589fed48e6a1e4506b8879449ace0ce904a58352c1696174b06d985ecc10e60a730415858ac1556090b10615359e3d720bb9061c8ad0c3e6145678600826c4f8ce0d810bd087e84fcce6ded316487b9afccf44b119a9883bcacce76678b5a9271aaccf176d0442828a44ea66889067482474148a6441351687a642ccd7c678600826c4bd4e17810bc887e4418a20b71046b87c4cfb4e098d2ef690e9c3f6a5907068a9bf2c102a3fed059192e9c14761e4706e387fd415a61642a5d3c7db41a8e1747132082a32874f087521f65f69e8962335320d3821d48b4e1ed732d3c5d44cef145a785e2859345c5e1ff9052b914543d62719b0bb65069ea9760ad6bf53d4f1c2e255ea7860087db4a24e1f650472833943d02171d32538327c3e3e4ca73a1485a7c159a4c28be53c7ad4ecd15ca78442828a4964d4ca784c685e34a852169eb253c7c7c10ea0885051492c9c131a178d04ca85a7c150e16870f43828ec2c76093b0f5d8251c2f8e312d052182c8cc6994b278bb6912c466a620ef13a99a22460661ee906ce9646c3e9608cb06d9821cc14161fb31e8f915a2e24f0d9d30135449e1baa6bc72f1387ed4faf55e27bebd9089c131a30ecbb13c5c4c107e0db52313c94ec1ac24e4704428a98c5b12522785c982d14d1314227a2588cd4c41de5fc724e3836d4cf8e083f0442828a4157236ab06119a2243dd26027a2b49646c10e608caafe3c2f142c9a6f690ffc94574cf8f1eb10bb6826bce3364514b5e3c5ed4b20e40eb3ebd54f1e2ea233ab14d182b342d621e6d0505836cc16164d29041182e4c4c260b2d3ef15271e5fa666ecb8e3c583c3ebe16970fef87ed4f20e44b119a9883bca60e3d693f008371c14761f7b0afd85fa42eda0de90442828a476a6654d3444824743d520a453220924143d321eceb463c3004a27609b0b863c7d6c19b616db06d9821cc3ce60a0b0fd9971a2ee8f1f8d398355d1e15c60987177c8344af68f1f1316e08290c2e061e330b5b835e4176e16453fda5751e2e263a3d24839461c3c460d312a23979341725594786e68258443b2096cb8a3c20043d62221306b8825b41bc2378d060d5391e2e26089304e682a14b48e37b12a465691e2de635cb04e682a145486570cb123c2f141946080505895711e70de253ab623c7f8c1b3a0812ba23c7ed4f20d54478f5887cb412da0dcd06b882044a461484786da95932e08f604705df90c1ac08f74072023dee1c50063c63043385e5c191e178f2b268e1bceb397b87bcc39b61ccdf64b878b509281ae70f176d0b8985e8c10c60b930f6182472db0f0cd90b509661c7ad2236906da91e72f30f290333fd5661ea60e2b03066c93fecee0d51878bb6897f4d1f63a3d1a9182bcc2de61ef306d985ecc10e609b30ff982c2c17161f4b0bd5835ac3eb609730b65836ac14d6085b04ed8782c169649070f9882474b13a16e9043485db43f520ddd0fee828c4115a2dbcbb83c7ed4f20e0b3d129d8988470ad5b07b20385c3ad60f176d268485c4ae60f44b1306d54c1e19b25f5d228350c1e2fce167f0b478b7f416fe22631b4e9301cc8a14507b67a9b01af20f0d8d30ce5641e150e3f6d1a585241e10021eb10b899681c17261f2d04b6837341ae208110ba28870c15020b2928035681e139a0b7d12515281e1002) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x454d0b5a826d4adb6519f05e485f2410520bf70607826dc12ee0b770fde9967c3eee33ab14d190cbcecde7de33ef39daa412767e83054085f1c164e5889056c85adcbb9e17c536c15967e178a0ca331238289cf69a163b0f528dc4aa33f0bc50fff9927c1bbe17df0f8f989bc105e7d7b2e9782cf4114a1ea5139193a64184e0a27051d858ec2d8e092705538329cc34a7685066f5927e3eda1f132df787ef4ce3e089d0fa18230c167e091306138789c14760d3b061d8261c97d9671fbd8f961a4a16d7b1f860087db4aa3e1f65047287f3c132a0a8704c3828ec1a7609270f1388a72aa3f0bc50fb69287c145e0c2f21979607c1a260b1322f09b3b411c60ae30bb187d7415b209cf34178313c135217fd13f5833a2943f0bc53c0f820fc57fe0ad90ba78995cd83f2723367693a642fca0c27051d9555af03f582f2c0fc2f14184e16270f13828ec12760d3b0ba385b1c124e17c704c389c4c15b235e930d282d3ab7df1fff0aff8597c1a5e093f2ef7953b44e4629e8aef7c7ffc167a418f1c2b8995c3dd22d970b7485d1c10e61e290b14821bc14760cf30f7987c2c3f160aab0b0d8336c184e6aef0b5f8328ce1d16aef8bb68b36c7176091d3278964c43cd97cef85e287c4c15c6176305ec8314c2f0a5fc53c845e3be18021fff04c083604122e0b17064b87b9c12ce1fbd05e29271c8a9a16b504da8279cadb6347f056c8599c4cae5d6f05f382f94f9da0854aeb7dbf743d3a272328c79555aaadf098d3cb7829343dcd796fa8b7857e482de748f0526820baa2df17d92b379f9ba82df2fa320375f9be149a1fff06ef85f7c8cdd766f94d1999baacdf0a4d04ef599be865e70aea337dd0bca8de0b3d0fde857e470ae76513137ce15c10e61ef32c4d894ecba5e56db132b551beb85e16b506da826d42bf24d2f2b6d922bc4cae5faf2037c2934189a0cdeafd7c20042eda171319d58a68c865e6fdd3857823b43c527de332a6836a4135265f30540832241a8a1fe104d982ecc3f662acd06d985ecc10e61f050f4282bcc1416165b041d87c2c19b60b931c78822441ac61e6d0430830cc199a17fd21579093c149a08dea157c26c4178a09270f93828ec2e76087b06e387eec14860df104329d74a915f0a4d2e975c2be10021eb137c096e0415020a0b0b0587f441b6617b3058582e2c3eb6168b398d835c4f6e2172d06f099bc2865f16292e519c4f2ba5f0bc524a79f5ea9a5f1fff0b9983094144a2fa311988ab345a1a1f5b046d82b6c1b6617b30539837cc14160acb04cd943c42f960ccb0b589c53c13d268413220823f44d05622f8bb687ffc19ba0a02ae17d263440266cf52f165d0be149a0976aa17c7894d79d642f8fca821542e2a29b0ac17c9c8c9d31682f8fb685a74dce2174713d085e0a805f0bc50fff82fdc3d66160ea7e7c7ac42e264f513d28835b410667ed0ade7c21d4c1c16bcf861282894899d73cf861282894b1d963cfaee785f141a8a4dceaee7d7d3c2d0a61cea6e7c20043d6251cf04a58352c1b6617b3058585b2ceb120d70a8e7ded3c4cad61cfb767836cc12964acf132b5bb3e10021eb1058582f2c1ae21fe104488298418322724a567c20042eda0acb33c782ea41b5208e917f582a04133a0a61126582242899f233116868ab343eb608db1d1b836cc2f660acb0be59c53abe9f0b2516868ab341156265706d982f2ccc9d7b4f840087ac42eda594f054082f841b5208910674879843c52081906b88bfac2e160cdd0bd98c3aab29f1629053093aa2929f0ad906a75c53e1002176d37c782ea41b5208e917f582a04133a6d80ab27c30c42f11664f840082c94df1e68993a08836a413320a81053082242849f08010b8987c4c11220a61060c82a0417661fb30bd9821cc2f960cdb062c82e4c2ffa09d3062985c8cc0356f8f840096df419d20be1136459e3ed71e0ce905f0878a4d1d56b8f840085db4129608ab132b833a4164a1e290b1485a145fd60a81066e883aa8b1f09270593828ec12760c27046393a62a31f36c3274c5863e2d6a498ca0c7c7db4137a17bd0b4e5ba3e184a2331168687d6c19b60adb1da987ba41b66087305398bfac15960a2b06158332c6886353f04ec5d23e178a176d0b8987ffcf81e1e4304a18350c1686174304078787c1abe097f057f82bb413fe6a0f3d0782ffc3d660bdf05269a43c3d7e178d0ba885ac42c1617b30b15836ac2dd61e3904fa87bd412520acd04f25a43e178a1fb53b0782f941a7e0db5370787fe4e9d96e0f99ce85a645879760f85e29bf2cd9da0ba52c835e83e3f1a2f9310595a83e167a0bdf0fde82ffc3f1a2f9304095f03e3ffe7747373b857fc162e163705fb8307c2cbe0a7f047f877fc1bbe429704c685e342d7e7df70b5a85c4c3ffe0dd505da9189c127d7bf7857282054182a169d0fc0823743d822ac5129d5f7dee1ee69f72af88249c164e0a3b049d82a1c3c7608c7123b5a7de178a1fff0442828a481ce086f0ffc9f3b42e261fff06ea9bf2c17ca093f06da9391ca5ee2a632913894eaa5ef08010f5887d6c19b616db06d9821cc3ce60af30fd98322c2d2237b10f4891aec1ae170f78fb682cf4137a17bd0b4e85d1c3e8e08c70663828ec2c76093b069d8309c3c0e0b270403957c41bb2597705e287ffc110a0a292073821bc589a1ff905719c3c2b2ef0bc50fff914542dd2086f0f5487fe4ce326c68af3bc36cc2ed56e7785e29275c18ca08a50f5282e9415b260770b5a82e0c3f6a09df0f8f87f7c2dbe17df0fb787b9c12ee08d706a798434ec0a6e1b19468337c131a298d0f57581de18021f6d341b9c8dca76e69b70fb2823943ebe094f2e538ca34131a16af2ba382652a76f1eb1059e87ef43d9e2657194682214145238571686821cc1a8a1f0b2c9d5a6de3eda1f133b5b932dc12fa1eff06678ca34852e098d24d45dade3eda1f130fa18230c15861f1d0bff85b3c2c26328d0613829bc14760b7b0b039cc62996f6297214b826342f1a0d8d305b822fc2dde43a706ea9d89aa16f7ced16f4582de8e6e) (ReplayFast.packedGroup 6 0xf0c105e270f077b82088ec1e0c28543ec216d4dee0c7b7c2ede16df0f3ba47043ede171f0f7382b7c2dce1f5705efa5b042d420cd90afc9f5ece0a21e910b48820442fc278e906d98282c66662702c8e0c5ad43ede1ee7046b85b9c3eae171f0bef82b7c17be96c106da8336411be15f90b50998eb2d830bc505acaa3034d8317df646082cf4fe3208c7049d82c9c2ede0bdf0b6f87d5c2dce1edf046c8223c2f1a0adf4e60833e42e3e1e770b509966b3983171f0fb78235c3dce1e777460ae305ba82249d626087894a229c4c1a91685a449c5a98c0dc60c26d42d4298c18afc9f5ebd1830bc55460c5b653e81c8c185e2bbd05e1830b590b6c85c7c3cee1edf0bb782b7c2dce1f5705ef8223d3e8316a15e207bd0615beeb4105ef85c7c3ede1ee70f3b87b7c2ede16e70fab8223c2bf216a1066c826d4faf5eb4185ef85e343eae16e70f6fa8d042e3e1f6f0bb7bb5034683176f6ea085c7c111e1e771152775063f6676513ce67b506a59a0801044787b9c3cee0cd96ca083094144a1e2511988ab34d132a1413ebd76506f39a522d0b4887a45e2824f6d046f7c506159a37b10b3082db49de27146d0a0c5a442db617e10f3982a0419165150cf20eb9051c81ee419f068213b5c831fff0fda82e3b1c83b64104277d9063c4a73cedb20c7ffc7c1ac64105c77990653467683385771906178a1eb3065b87c3c1b1e1f8f0f4787e5c178a0b0f41208319d44820ba505269d3b344830a4d22769d6730483098d3ef67f106affe0bcede20c2f143ffed841063b82dbc3fde0c1f048f82c7c3d6615f92aaf87dbc179e1fbd040282934affdd841860082f143eda1fff5740834cc1b4a1fa50632900bd8b0215ff058b858dc2cbe0a7f047f877fc2bf2447f2af88377c1a5e09270593828ec12760a870613878ec118e418f7ec085ad5070216bf0b268328c122675fb0471833442d3a1f81040a8ed330703178d24e37f6063ffeed81049f8293497d9ed818fb687ffc8a9a098d0bc685afc1946091304718f884df95c58185e287c4c3d660cb30b5987d7c2efe16970f7f87cdc2ffe15f906298249c3fbe0a3b21fd82a1c3f6a79072a6e82834be5ad900d740c7ffdfc02160f0faf85dfc2d2e1dff0f7f87cdc2ffe15f92aaf87f7c3e5e99016a4083094144a2331156687d6c19b616db06d9821cc3ce60a0b1c2b8322cdbb60b3d46409863cc33a58ecc640c2f1415b2542f0f6775206178abf01045287a9415b21ecf5040821d591020b3d3c83aa206141a7cbce440ce15c4cae087304a587bcc1b6609b331e7682062e7e54dd0bc683634a639bf01c68082cf4177a1ebd144085d1c3e8e08c7051d858ec12760a870453877ec148e0cfb05c382c9c1bd2dd014580915342e7d8b0185e287954b13656db16cb8995c2dd2166f0f6787aa4118a4904ee80c97a56a0270472a8483454a1558d01ea809e41d6a030875202375406dc360a0d24e38f5a4bdc20d1504ca82f95b2034e9306df66406131a0a0d0426836fc5f466e1b708082cf48c464e92f080c5db457362cdb288d82473fc030bc57900833e4174a08055500be804149a1fff4d00834bc125e09b70fe785cbc3f7a30ecfd00c7ffc1bbe555f041766806110a795f3a476a8063ffe0a7f2aaf858bbe4030c0104d887db43e261fff26ff82d342e9a1f4d04668305c17ae16f705cf821fc14fe0d7f0678857e4aabe16df0b1787ef4149a4fff045f8328cc48e4c6906138289c19a20a3b0b1d830ec1a8e174704a387e0417ea08150b4e83254ad2d4fff8bc68be8ce7fd57ff96f482a1c130e0a3b069d85d1c3c4e4e98b9ffd271c2d6a0d1538cb8351cc32e0ae310c2537fe180209b10fff983fc170217810bc88214418a20c370b1b82cdc2d0215f92aaf8235c18ae1fbd3a7f977b43dae2fa31ecd82934178a49c722a685ad415ae45e1360f82b644cae0856ba7fc593419466f2931238289c2c760d7b04a382aa4102a080cb07fc7ffcaade595f271f857fc162e0bf70b2f823fc2bf2178d06c68377c2d7e6e7f059e85ef4831e38570ba38231c198e0873051d824ec1a760cdb04bd8301c184e0b27040388cc488fe0d2f06519737adcff28e13e768b884184e0a27051d858ec1b76174704938281c138e0ca72e3f829b493195c7f8fff911fcf0fe16b506da90bb4127d447f8bec9d23af0ff0c010fb687ffc1a5e0ca33b5f9befc85da6ced3dfb824fadf7f176d0fb687ffcd1f656bf057985bcc3de609f306d985ecc10e60a7304d982c2c17161f4b0bd5835ac3eb609730b65836ac14d6085b04ed82d2c3c365d47049f92afc17ca091d1fd882652ed7f0bb5385f55afe2d221e91040885f8414c21e611a8052afe15e61ef306d9821cc1366086b06b582d2c70ae0c55040085db47a3a16dd066e858a45ffa1e34b85fc7ac413620bc50fb685c4c3e261fff049f894eca5ee0d6106ea82bcc2de609f306d985ecc14e60b0b0435836ac14d61e1b052a8876412da0ccd04e68373417260d7104e98322418a60df10bc287b4c7526175d0efe538fe3eda1f132a1f9e77c3cfa097d0afc85e34aabe09df055f824bc3f7a62470b13824ec2f8e1fb50bc1550fe180209b10fb687c4c113a0c9d0fa18230c19860c970f09857e42f1a555f06138289c2fbe09bf0b97828ec2c761fbd061d836ec1a8e094732ef8334411a21f8106f8822542c620a8cb2efc2034182a4fa8bcefc7db4d9be1fbd0b5e836f42f1a0cdf04bb857e43e3e555f0b4e820bc2e8e08c706638328c1476093b069d825ec180e0c2705938201cb9bf7cef0f095b37ed1be15f90bc69557c12ee1f7704db9015cc48d68dfa1af85e3419be0bc50f8f87b9c2bf2555f04178b8848b1e0c27051394454c21a0a3b0b1d822943d4a0aa706539da1286bf15f90bc69d3b42d3e555f0fda961a2aabf17d904429b9dcf2bf0a2937475657e2bf27e5f061282894f4d26899129d934bafcbf1f6d0f8987ffc852e78ef212f879f412fa08ff04ef87ef4ecce1783292fc5f1c12767de6a12fc200418020bc50fb687ffc938e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd31104d982ecc3f660c730b39836cc2f6608730539879cc1516084b0565822ac15d60deb060d8326c3cb61edb04f587c2c19b60ceb0f8daec45fe220a755a4887eb58522091d04318204c2dba0d0ce148c7ac42eda48c904ce85e75774253513118835c43d0a0d4515666d2463d62176d0b89879b4165a172d05c98f7641ae21e610b04859443ca2b0912464836754ec1b0918bb685c4c123a1f29043185c642ca61fe2ff88c5db42e2686616b88879b532220b2d048e82e4c10c69260eb88c7ac43f5a1ecd0b66ab8441ae21fe16e886ec462eda0d15598882a3ca5860b3d2464bcc4730c2091cd988c2f950621d3119c37af444151e0be5068aa0c46109a85613fae6f447cc827442ee88c5db42e2608ed5dd08298c2f460b931e388236c1a8a17b30bc58792c2f96179b2b27988bcd31999118bb685c4d77420bc305ce826742f460af50f06879b418360a1b06d985ecc3eb609db05c987a143ea5ae118bb687ffc197adda10b6e87f8c1aea0d0cf308c77e50c22c611924e935230c231eb10bb685c4c13660bb30fd9859ccd8460db30bd9821cc3ce608ab060d87e6c3cb6081b066d87c6cd14248c906098204c123a7387358382e8ce3a20922ca08ee0442ce61e730f8d9a2842d42693adc08c9274d27661892ea49a2842e7a29db043987bcc3e161ecb0fe594ceb4023dc615bf087a3b0023bfe16190a71837fc30de35bf0a7f863f1ed7e14d308323b9fc3d7e105fcae3841b1db7e18efcae383afc30bf94df082d654fc387612c7d8e1bc13660bb376b087ecb37c3cde15c70a1d84111e0a8f144082f95a7c3a3e10ba364f861a2a084d06ca68f861476084d1c7660f8701c2cde10b648265c2cee0af756f0fce84196dcde1860087db583c21e650fb28239414ee0b6f06cf82e7db3c29a61064f767862f6a1f1f05ca82a1d1ec21e86c4f0c5d1c118e0a3b049d8371c164e2c013f0070787ddc21e570fdb835bc13deb8e105877bb87adc21e4d06eb833dc133eb8e10f4775b874dc20adf0b8fb33834dc3ece14970823dc2d1e6451060d8586c1b660873068d82d2c1ab616a116fe92bd325c30801617087c0569c1c2e1e070b73842eeeb8e1054777387a9c28760ce70ca1f45661ece186ab9601c2e1dcce18fab879dd71c2088eda70d2e1c2f2dd4e1840085db43d9209c9045b85a84989a4806dc70c33654ac2f5a104d987ecc2ce60db30439879cc18360cdb0f8d9a285c6c1c0e18426a6e8301c308010f5882c042e0209a106d0879c5b3420866c7b0c28ec127609270be38b0042f6a5888d3b0c26743ea5c761cd30828fb0ec379cd2966b6d8376c320632de776d8670de3aa314d19533463e20b6cc5b0c5c4c3ffe0d190f0c82d4c11f9e361ff508304b46c3176d0b89aee8417860b9d0fd18ae0415e9ed6186d985ecc10e608ab06f58306c10361f0b066db2a834ac31e5b15ee9a2b30ac363fb14407e5863e925406dcb0c7ffc17f215f96b30bd98562c20af74130831fb62c3c1610b9b82ffc152e175f7630705863ffeee6104ff8345c146e0a5f76307b986196e82a0d730c378cf7f5ce61c15085cdb1cc3249d6d907d9863ffee260db30e0a842ebdd6618fff85b243bee82a1050771986a7021eb0c330c5c4c1826081304e1900ab34c38a617c3085e5c3bf24b86c530c20043d6209a106d0a168324c309c30ff17898610ee081f41508347b04c382a105bf7f18705420bfede30e0a842dfddc61c15085dfb38c382a104277b1863ffee6a17a30b1a843bfdf461c5d0a0a843dfe1f5f06daa0c847dc6ee413a237e1863f1a1f4906daa0c8330c330930b897a1862d620ab1052887b4469ce080cd830dcc1c454a09b30fd9859cc1b6608730f398796c19b61f1b3450a1e835f4317130f858322c10e61e7349d097725cb4216db1f8971e86158e2880c3d0c204cd60e0c12ddd0db11c2ed9dba18fa4bf683374330ed0fda9497c7625cba1924e9bdb3174382a10bff7ce87c7421f3369d0efa842c1d93a18b8db5683c7430dd56f90877e4d192fda186da9211deb41dda18bb685c4c10c617a31353736863ffeb9a1068b7d68619b2249d2f76756861ab668a10409796862eda171b2121977230b4308670efcb6683734382a1054b7668619b20a91057987bcc13e60db30439829cc1a361f5b06ad977243c3668a17f50d2fec1025bea186f1bba843e9282a0f750c5b24174e0997043bbda862cee0af70afb8203dcd431f495350f7c84196dc6a18fffa0a841a2e0a370efb8297d2541eaa185f282ed4df95caa1ab2682db49f9e0b250b428bfa325431fff6f9082e3b4543175104fc85ac305430bc50f59a52843cca0ce705ab829dc12de0d9f042f8357dbe421f0eca50c7db43e26ef21043e879f412fa16170feb827dc17de1f9f0bdf82bfda1421fbd04ef74286acdec0a105acb0c841b1dc0a18fc185f1c12761e874f9077c8619b2c320cf90cb7a413bdef21d21087ef536421e4d0ff38375c19ee1eef04cf87efc12febb210b5087a3b76431e8f6d90c33657a419b21fc908790c3e2e09370ffb8587c12be1e7f067f823643f1ec3218b50af4830643768d2b269711b7a4317e95e207748610020de9155d8eb241502282b10dd92414119dd52185e2857f41b0a0a9913a699644d18df9218f8982934fbda0c0505b387d9c3cae09570fdb835bc13de17ef0f0f87e4dfc4216a105877f8873c8215f9066c82f15788216d94310aa88418ea277f3eb485bbc2f1af641223fbf1030c430bc50ffc82014195e0bcf41109f03b5443347327b48f1cc14760cef061d836d51842dc215e1085bbb04430c2505129fed378431fb52bb477086159a178d05b695934ed1a531ac610c2ccc2e660c25051282494d13266f4d210e9b058782098d51e087d5c11ae0bc567e0833e4100a0bdf0b8f85b9c111e1f6f066c879dc3dbe176f056f820bc2d426957061282894e4f5cfc18fb785f7c2dbe088f0f738337c17be171f0f3b87b7c2ede0adf0b73857e5978216a1288a72f06124e0b27051d824ec184e08c73f8c8b8834783) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc7f56b86502610eacb90f204c25d42f1ae7f10f9983094144a1e25049283495acc2cd717b30b4024132ef6a0e804c7ffd4012bc610fbf680263ffedff104ff828dc14beaff0eff8f3985f8c2b6617bf86bfc63ffef7f1063fa4a83efe382a141308ab351cc2084ef3f8c7ac42e26e3f10502858141ace16570bdb879bc1bde0a1f49f887d2417f2f591068764fc63e92f660f1f8c7ac42e261fff44f8825341a9a17e704eb823dc15ee1e9f05df831fc2cfe1f494130879b41836161b06d9821cc13660d1b05a58356d53e3168f16feb2e8313e31fff4b7885895bde209ff068b828dc3bee0a5f0fbfab9852541def196a58378dacc2cd7141508265c2cee15f70407ab7832de31f49040087ffd95e21f0104408265c2fae0a3767308378d69c1caf18bb685c4c3ffe92316a78828742c3a09930b8b8203c15da0ded04ffbf18441661e5b06d9826cc2f1e249d12b5753c61002176d0fffbf5c42d921ec904e4837241b4e1fb70f7b827dc3bee1eed0bf6b59841bc690f1845bb53842d6afb7105e2833641b6a09b510a5835ddd062094b06a582b641b6617b3055bb0dc42d960d9b0688a2d83f6e30bc5066c836d4136a0b110b88835ddd0620ad9055bb0dc41b660acb04cda2d8386e30bcb05cd91b23fae31fff7cb8b35c51ae20a5f56b8c7dfd2541cd7185d3b36831ae3957105d3859dc2beea6a0cab8ef1859b4282a15b30b7c84109df9718bb685c4c3ffe0de362988207410fa0c7d053e859f4142e1e17041b857dc2fde085f0fdf87dfdf2c2163f05e28263d24e20b590632822943d4a0ad9046787b7c10ea0801544082cf42d423d9b14d18b46ced0616e90609836a598620a80c938ec6c43dbe0c0105e287db4c00ee5d1043a826d419b216a178988f66c53462d1b44d88a1f513c2983105068345467620b95057285f943fca65030b4e87e0412061ec162d8878bd77620da50b598b004124e0d270593828ec2c76093b04bd8301c1b8e08270f6387fec72e609a331a9857f417b220aaddd8c2f14fc020dc705e3828ec2c760bfb0b63835ec140e63530bd782f659b6216c36618ba2c42e4a0ca50b9cab5441551cdb1840087f8cf9a20da30540834f43d520d695298716c63f861751515093344141a0d1519d882e5415ca09f4c4d8d0fec6976eeb0d8d8c2f143f4a1f250f6fb974410ea0cd90b50bc4c453462d1b7e587bac6167a2881060985ba43dd217470fa38231c3f86cc310f54830a4bda20a3b0b1d824ec3c5e7e8328788582c2df61dfb067d836cc2f661f730b65b5485ba41fcb185e2b1cc43f86cc310f1785fe42f5ee8b1059e82ef43d7a288130e68204c3e8e1f0306d1858ecd96216a73c447a2c610020c010fb69f804b20e89e106e3828ec2bf60a0d068a8cec4172a0ae50bf287f94ca06169d0fc08240c3d82393305408233c16a22f533f1171cc610020c010fb68304c3fc60b3d06d19f804b20e89e106e3828ec2bf616c705068345467620b953b6882b942fca1fe53e6885a743f0209030f60834f472660a810f54a94c641d608cee298ee8c42d6ad9313cc38219bb263fa31796882c3c196e1fff6f1882e3be263176b0475833ac1b66087305398282c3e160c731c378ea8bbc630d8f063382f158c620b59043283194114a1ea505d282b643e1ed230e318c36d5e7a20c8efd18c7ffd3461ba318fffba8c534635b07052f7a8c79462086743b0728c6f30ef2d0c518c2dbc193e17b57418748c74b228010c918c7db43ffe0c9d0f2187c5c3fee095f067f857fd1742f2d10fc7730c613661fb306d9821cc14161f0b0b58988a411ea1e6cc218c213419b262fb068aba1833063642f06007a0c61002176d79e8832043d9209c90bd38365c14ee0cf705fc879ddafa20b3d045b8a2042e8e0a3b054385a84d39a0be549f075f4650fa08b71afe9201c2d42094b0ba5836cc14e60b0b0485baa842eeec66136a97cf47a7a20bf92d8374f47aba20b9f06ea87c7c17f2ddd121648bdb56ba1ddd1859e87c3df5a20cd90b50a1844c5f6ad90dae8d5eb48591d5d185fca17458ca1e5d1859daed842e76c7a0c2e8e27459fc21ee704479b08c136a0cd9124e9f5eb13a39ad1059ebeb453fc2176d5b688e1bc3e2209b30fd9859cc91920db30439879cc3cb60cdb0f8dbcc436da32d1b118d8204c1826321b04e187f0cae11fad1b61183364493a563acd68e0f8595a2f2d1063372b47a5a21e8f7968db08d5f42cd50e968ca1f576c20c010bb687db5f2a29d5104daa2785f6a27e0106e3828ec2d8e0a0d068a82e5415ca17e50ff285a743f0208dd048198d4c3d82090f67a8826cc3f660c730b39836cc10e60a730f3982bac3cb60cdb067587c6c821633b151b0824739ea308011c3782a0464360b5105e185ac4f9a20a0b2f3b8cec3f6a30c0105e287db4154a16b316008349c2c761dfb0f6383454172a17e50ff285a746de61f811c9998d4dd2a19d5184da833654ca1ad518afe8b12b9aa322a5168d8ea8c14160db3068d87d6cd1429861118d8c86bf2a31f97361188a9419b27d52f4a8c7ac411b2a6510f078243c2c8abd1105888e1bc13660bb30fd98ab341b6617b3043985a1411560c1b0bc587c2c19b60d713278837442f11a651b611b18438ca309b10f89bee44169a174d0fa682334182e0bd70fb8822fc2dbe0be50f4782134178ae4515008826d419b28611124ea5144dc023d051e39857f41b4ab061140565146167a693af228c3005e0a228810ba382b1c1476173b054385e1c16760d9541e0899dbe0a30c0105e28acc4109a0a870b439b804dd920a3b0b1d830ec1a8e17470fc38251d07820bf50fc082254430a0c8d1bbf8288414ca0990fdc8e6e44111ecb91054766e461baa16a1228d6ae46136ab7e0e5c8c2f9539c2f391e9f08a2036723cd915ff0a36441baa31636dd0833650c22249d317d98b24167aad91aa9d903c39b233c635ff0636461b6a083efac8c3364503251e136308af741155a59186da826d533221f4f0f47877e528219991f3088783c3f1e3c63044782fe42eda) (ReplayFast.packedGroup 5 0x1f8f6d0487ccc2d428430c8e4c2f15b4120b59043283194114a1ea505d282b6417f28ec976648363b1d93a5096d048378c3e66fac953f085ad54b21c6c9ed0487e355bc1fac98fb687ffc3cca0a9d067382d5c14ee096f06cf8217c18be165f06af82d7c3e92da09466482d643e1e1df97664f68243e661f8d670463327b4120de30f9987e35fa128a30f264c7ac42e26c0c90502858141ace16570bdb879bc1bde0a1f586487d25a191b0c985fcb6823a193a5090687b68243e66f590e064c2f142eda17136d048378c3e66f5490ff682074183a0c7d053e859f41b260a170beb833b41926f9617ec485d243f1a0bf90b1f82d6418ca08a50f5282b6410ea098f0b509cbc4ead6e4096d0487ccc72762abb3178836cc75927970faa4c7ac42e26da0906f187ccd8292094d06a685f9c13ae08f70f4f859fc6d3a95890ba482fe416b21e6d0b478586c2d426af4e0a4c2f142edada090f99a7124143a161d0b8b878dd2b1217490fc682fe416b20ad9105985e3c159e1e5b06ad85d6d4ac216a106d9821cc3ce609b504d982c2c3fd61ef305558586c1a168b89055894dc42d619c498400b68259f1294495c24822042e920bf949c465127b412174905fc8219db4120de33cc36e126178ada0906f1a562416b208650632822943d4a0ba5056c82fe43e925b075284b68241bc61f33691885ad410ea8b08e7c4c20042edada0906f187b2413920dc906d387a5c3dda17ed174e85d2417f2da0906f187ccd21e18b89ed0487ccc164a1685376764e262f2ea5096d048378c3e664b86fec4c5db42e26da0906f187ccd2b12081d06c985fbdf2c294090b1f65627b412b9890fa482fe5b4120de32d836e6263d6217136d0487ccd9d12094d06a6859fc3e921f8d0f368306c2c360db30439826cc1a360b4b06adb68243e66a9f0e744c5db42e26e08904a18350c3c3e9c89069f87d2572c20db50bc7b68243e661f8d10598796c1ab6175b06d9821cc3ce609b305858586c1a1622a56d0487ccc43a59c89ed0487ccc17ca08750fa497f2c167a178f0efc833642fc61e5b05ad85d6c1b660a730f39826cc2e960d0b124e87ba42dd2da090fc697b43c113cb090f2a82f9410eacf096d0485d243f1a0bf90587a98239e13da090efc87d25f612da0906f187ccc42f216a155c89146bf613e4096d048378c3e66c65179c89e41b96131fb5718462c27b4120de30f99a69856fc20c8ef184c7d254a12ed090647bf427b4120de30f99836d534c1ed09ed04877e5b4121f336dd0b9025b4121f330677ace434a131f8d6d04714263e261e4d042987f9c1bae0cf70b7b87bbc133e0b9f0fdf821fc12fe0d7f0fa4b68243f1a0bf96f04a38242dbdde09ed0487ccc16b21e8f6704f6e84d7398e09ed048378c3e66a609051f836d58ec1a609f204b68243e661e55043ab1943b41317497b30b59859ae21fff7604b082413fe0a37052f831fc3efedf20e104f4e859cc282617e30ad98578c2df20f604fba843ffe9c6104ff828dc14be))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xe229060285d9c10ee1eef05f78207c2c3e0aef7d64b93242edde2298fffaf0a413fe0c7f0fbfa80a37853e4096284a50a410fa1e170afb85fbc19fe0cbf53e487b7b2853e40974148790c112e080f0f0f82bfc3d7ea7c905ef7a0a7c812a029040b82bdc13de17bf0f3f87cfd4f920aded014f68242e920bf90fffb90252712c7c90f5082e9c16ce1fe70b0b8345c3e2e0de70b73a9f27f592c0c8e3e4f97257792dbc951e46ef263ffefdc8ede4c7ffdc812fac971e482e3c3d1e0c6705878363d81920a8ef1e4c3365d991a3c98f7387ffd7b92fdc9e36482fdb7b93088f0fff8377db4121f33066caae442d421f6f04efa4724faf5e5c98fb687c4dc8121f4304618330c137efd09059f85f7c17ca) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1fff7204b78a42d9217a70bdb87edc19ee09f70efb87fdc2eeea7c90f3b778a63ffee409431482b9c2cee1e6f06b78267c3f3e0a5f04af82a7d4f92171ec314c7ffdc812) (ReplayFast.packedGroup 0 0x368243f1a))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 12 ||| neg 22 ||| neg 32 ||| pos 36 ||| neg 48 ||| pos 68 ||| pos 76 ||| pos 84 ||| neg 103 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 12 ||| neg 22 ||| neg 32 ||| pos 36 ||| neg 48 ||| pos 68 ||| pos 76 ||| pos 84 ||| neg 103 ||| neg 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 12 ||| neg 22 ||| neg 32 ||| pos 36 ||| neg 48 ||| pos 68 ||| pos 76 ||| pos 84 ||| neg 103 ||| neg 107)) (b8 : f 8 = true) (b12 : f 12 = true) (b22 : f 22 = true) (b32 : f 32 = true) (b36 : f 36 = false) (b48 : f 48 = true) (b68 : f 68 = false) (b76 : f 76 = false) (b84 : f 84 = false) (b103 : f 103 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 25, 45, 65, 72, 97, 136, 152, 168, 207, 215] := by
    by_contra hno
    have : (neg 8 ||| neg 12 ||| neg 22 ||| neg 32 ||| pos 36 ||| neg 48 ||| pos 68 ||| pos 76 ||| pos 84 ||| neg 103 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 25 ||| 2 ^ 45 ||| 2 ^ 65 ||| 2 ^ 72 ||| 2 ^ 97 ||| 2 ^ 136 ||| 2 ^ 152 ||| 2 ^ 168 ||| 2 ^ 207 ||| 2 ^ 215).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h25, h45, h65, h72, h97, h136, h152, h168, h207, h215]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek

end Packed32Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed32Bank.L1Proof : Packed32Bank.R3.H2 := by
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
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed32Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b12 b22 b32 b36 b48 b68 b76 b84 b103 b107


namespace Packed32Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x6de).1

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

end Packed32Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed32Bank.L2Proof : Packed32Bank.R2.H2 := by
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
  have b48 : CertH5.Sinz.extAssign p w 48 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (47, true, false) (by decide)).mp ⟨i, (coord (q i) 47 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed32Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b48


namespace Packed32Bank.L3Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xede).1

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

end Packed32Bank.L3Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed32Bank.L3Proof : Packed32Bank.R1.H2 := by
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
  have b32 : CertH5.Sinz.extAssign p w 32 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (31, true, false) (by decide)).mp ⟨i, (coord (q i) 31 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed32Bank.L3Data.block (CertH5.Sinz.extAssign p w) result b32


namespace Packed32Bank.L4Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x6de0d6682b300b360ccc04cd0c66c1198019a1f4c0f4d81d306d34169b8753035340a98329b04a600a6879360e4c064d0126811302134009bc1f18071a1d8c0d8d816302634031b0f46074681a343518051a1c8dc1918311a1f0c0f0d81c3074341a1b02860c86878341c180c1a0a0df01060206800307fd61bf403f50efac0be833ea1ef5077a037a86bd7057a02de823d07ff600f407750f5ec0ae832ea0175033a0d5e861d7801d012f43178117b0f9e039e86cf60b3c033d0e9e834f014f4327b824f01ed43768076b02da0cda826d60eb406b50d5a82ad032d4096bf0c5a0f9a83cd01cd61b340b350c9ac0c78347a0ffc07fd86ff02ff407fb877f037f40bf833fb04fe00fe87bf60efc06fd0d7e82bf00bf439fbc19f809fa18fc0135878d018d4346b051a011a870d41868086a1835c00683faa0fd407d586f500f543bab06ea02ea8675413a803aa0ed5f036a056a8735028f6023c08d5006ac11f801fa0f5503aa05aa8755706aa02aa8655025560e5406550d2ac14a804aa1c55062a022a861578215001543f28372b05ca0cca826561c3c0c3d0f4a83a507df41efb86a502a543928192b0c4a044a802561f140f15038a834506454122bf8045078543428042b060a020a8605608140fe505f201f2c3bc80bca19e5c13c8007a1ee40ee581b906b9439cb02720db2875941ac80aca0165e0e641a6505320632c08c830ca086587e903e940f4a1da40da502d2e19a409a500d20f52c0d48354a04a5862907c941e4a07241b250592f80c9074941a480a4b04920312868960a240ddd0112830901774304b8209000943788178b06e20ce281df601c41b7d0f6287b703b14358bc1588058a1cc40cc5813103b74318b046205be81b7406f81e8a0745c3688168a03441d45835101514028b056e0f228391405b8348a0a45f8711031140888308b0e6e0c6e81e161d7c08dd0dc2803702e14070b876107d740b08330b07ae03ae86d7601840b5d0f4283a102a14390bc1908010a0f04070586c102c140abb04820cae804143c081c0a0605c34083cba0d7c0205870103014080b0402000287fe41ff00ff21bf9f05fc01fc837e067e609f801f9077cc35f015f21cf9067c012e813e70c7c047c87de06de603781d7906bcc0af012f20179023c02be801e787ee03ee40f7037730edc06dc816e6039c197d04be806e03ae43573872e012e436701673019c0e9c864e6199c0c39021c805f03f640fb3fc37b017b203d81dd983b601b6435b3056c016c87360336604d818d9046ce03581d5906ac02acc32b012b21e5987160316408b218580859002cf0fcc044e82e600e66059809990f4cc1d3035320a990e4c0c4c80267018e0f8c83c601c661b180b19018cc1a300a320919008c0e8e83867c0a3834320a1802198706060643fd305f401f4877a412381bd205e9c33d003d20ee806e9813a063a411d30db404b4805a43cd01cd20669e1a681e7d020e0634c08d010d2006987ea03ea40f521ba80ba902d4e19a81ea907540354c3550155202a9872a032a4315200a81f290794fc0e5036520b281d29814a020741cfb0f140714870a40cf830521fc9c1f901fda1ec80ec986b20732434fb0c640464803243e900e921b49e0b4803490ea406a4c0a90329209498792039240c920a481ded02f6e19ec09ed00f60f76c049038920eed811206124109200481f8907c4f86e202e2407103b1306c402c48662609881aed00c482bb07a241d1381a202a240510391306440444802260f0807090d84833b078241c13c0c1034120a080a7d8702010241013000403f886fc407e01be205f1c33e03de20ef01af182bc00bc419e302780c78823c401e03ee20f71fc04f836e203701d71876f065c412e30f3807b6819c069c60a7002710638e0fb007b10dd805d8c07601b620ab1872c032c416da04b000b10798f0d980e98819b060c61fd01bd105e8c3ba00ba209d10f68076886b470568063683340134618d008d10068c3ea01ea21b51003607d687547c1aa032a201501e5182eb03944075b0ed606d68714418a008a21851c10a03f22079003918764036440b230cc804c8806443d201d220691e06ac1aad05560156c395809221891802406c44162203101d110688e191008ad00560f96c1e580222072d878406844142208101fe103f0fc37c017c203e01de183780678413c30770037086b8415c031c208e1c06c03ac20d601e61861801e8417430e3e0ed0816843340134201a1e00a00c7d02900c90c08f830fa087d801f02f041b8205c019c100e0e1a2c1ac10e600260c1458318208c18030008b43e820f4007410da0f82d000d0432803f7b061604a0805061e400e410320860b0690414838090000b438801883022007de8010607800b8101c08360016041303c03003d021bcc068181ef06a0405030640024086ef411000e021b01c177806021d000d01838006804140301000e0083004077810020001ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x106907e284ac23f6b0abb029283692376b18690ada85ad23b6b0deb027d456d6157619b58de085802236b047b07f583fea2d6b10b10c34813ec1bd60aba8a5ac28c413f20f710578815122e6b15d507c946cd614360486899ac3e641df11d35877c8104c16260a130789827cc0ad61e54891ac13ec13b61b308a1ac13b41e911835879e82fa2206b0a01074c8288409311bd587b682b9227ab0a1304f9477561d0215d585098104a33ab0a53078983cca3dab0da3059145b561c46182106e544b561df204c9023c83be415720489055486d560a660f33050983c4c1cd60bf30f2ac7c4409091655850d83bea34ab0adb028d8484238ab04010218814b417860fff0570829441f26045305098144c15a60fd302398382c1d160e6b077582f4c14660db3024582bac2ce2042d054683a343d720e230558812f426e112158200810c41df20fff06e5810ac14260a93020982b4c1fa60e5307288294416c204e1074082ac413820b4d073c82dc23ecb0fff05a682dc236cb0fff051682d3432c9156585ce8601232cb0fff071684b841459166587ff82a4431d216f10f9283c841ca20f9302298284c0a260f5307e9811cc1cd6112502a982f4c1b660dcd05a6815343bf216688f92c1004304a1125050983e4c1ca204a10af4444961fa60473070583a2c1cd60eeb0f8885212304b0fff06e681534169a1df90c2485b123b8b0fff027a835da338b0b7d08e2c35f4147a13408b62c10c40a5a0bc307ff82a4431d20a510b7883e4c08a60a13028983f4c08e60e0b074583bac17a60db305058122c15d6148506e681534169a1005071182ac41f620fdd0751837a413ca0ab502b6851a2290b043105e183ffc085a0e8d054687ae415620e2305b8812f40ac60f19072a811d4143a0ac90712460161b3a0eac8802c10c41df20bc304dc836e424c11df98200810c41df2052d05e18378413c20ab1056983b4c13a60dd305098144c1e260993020583c2c09d604ab0589814ac1ed60e81071182b241b720fdd086883a8c3c620a95074a8150c16860e1d075647ae61df20e7904bc8658225730401021883be417860f1102888762427b20a1307c9827cc3a6204a107408384c1626051307898272c13a604cd05588398c1372048489ecc100408620ef905e18104c15a60ecb074082ac4099a04a104dc8398c3a620485072982a4c1fe51d598588812443332150905098104c15a60ab3074082ac414d204a10544826e43a620ae902298144c1b651999820082f0c1ffe0dcd02a682e541b2a0995088c8388c3c42056b050983c4c1f260b130db8874c222330ef906dc83f741dca0f0b05458284c13260ab307d9829a413d11be9852a811541fda0e248af4c3a041c260b13028983c4c09a604330539815ac319118e982008372c08560a1305498104c1ca60a51072882d841e420e808b34c10c41df20bc30be483ffa28d30a8905e2461a6086a17308834c3ffc136e0af506bb46ea615760dbb06f58386c160e05070fe047aa6160e0d8704c38101c3e511ca987ff837541d6d18a987ff83754087d1f29859683f0c3452047d075e836f4175a0b23078182e341b451a29859683f0c147a053d05d682c8c159a1a308be4c63241b9a0b4d02a682ac41c4609b907d883f741bd21981054483b4229930f0905544632608620ef905e183ffc085a0a8d07468388c15620979025e83c6416e21381056482f4228930a350bc8461260802056b0c0483c4c0ac20b130740476260802043107ff83c440a22150905098104c15a60e810558812841d1a1d3102168394c1526042a8a84c100408620fff07c98372c0aa2042d025083a342a0118098200839ac0ad60a13078983e4c16260a5102a88144436e11ef1859282eb22de3040105698274c14260f1307c982c4c1ca21771879086dc609420e8089b8c3c641caa056305b882f04083a0e248b38c10c41df20bc307ff83734169a054d05588388c17720fb107ee878c41bd209e507518150409b20f888958c149413491cb185838101c390118b186f5839ea2163043508e885cc60a4a0fa48d98c7284266315110234474c61df20ae107cc81542226304e102a8478c617ba09fd0751468c608860abd0271470c617720ea28a18c10040a5a0f45029a47f46144a0b808be8c2aec137613d186f58286c160e04070a6844746157609bb06f58286c160e04070b204534616fa1d4106be443460a5a0fdd075183b941eca0dfd02b68278417891151829282e923ca30b2d0e50811a437221a91078e82e9415da0bac8fc8c3bd42f230fc5023246e4614021ca1023486a44174a04d502608288417011a91850082cb4164a0f2505d682d2417011f11877c82f0c1ffe0ae307718388a2a230a010596829240892161185d6838a41701121185008728408d20429072482e023fc30ab104c68388a37c309eb020d8146c1bd60a1b058d82fec090e09fb0b2044b860a9a19608e70c10d42c8114e18516810c41ca205510738836c41561136187ff83934149a1961821882f0c1ffe0e8d05468498615620e2306e98264c1ed51061877c828241ffd17a1825186e861f460e2289d0c2cb415b60bfb05be835f43d431ca10234813b41e3a0bac8e50c27e40ab20fa88c50c37ac17f510a1824683c342e430ab107a68388a26430431077c83ffc1fe2040905584788617860fff0745839ac1f2a054d07114608614260e6a8810c2a4c14d51fc1859684f041f851bc186f582c1a27830dc304e182e0c1f060b23058182eb22d830485073c82ac225830a1b020d47306147a0bac8a60c2f0c1ffe054b0735829d436830a4d071144d061d7a0bac8ea0c2cb41f860a3d029e86c023c830e4d05584590616fa0d7d075e82cb41f860bad021e836f41645178186de86e060a7a0b2289c0c3be408f204c9078c466061df20ab90244837a22d030b2d02ae8297417591c81859683f0c16fa0d7d071e82cf436030bad055e82c8a3a030b1b04fd454061d020ab10589878061e2609d28b00c27e41f860de305f182c8a28030b8104fd82c6c0a35) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb2d05838121c1bd60a1b05fd83bec39820b7c899dc3be417860df307d58626c09091e3b8744826a22c77052d05e183ffc094609fd0a69460ee0a5a0bc30299812cc14260a930515839ac14d60e23076182b0c13fa0d8307564736e13520e890200814b413520ea9054483b2415921b9a8aadc2c4c1e66052b04d483a243b351a5b8200814b413520ea9054483a241b9209c90dcdc60cc1d59139b8daa83be23b37052d0a1983ab2333716330ad58375c16ce149a8d4dc14b41b9615d307e54526e1e6e191a8c4dc118c1585109b821883be417860fff02b8835e42daa0fcc8c8dc10040862052d0cf5840ac1d521dcb020e826841b4218ab056145fae1df20bc3071182de41b7204848cf5c10040862052d05e185ccc1d5a09a90754828ac1c56052b02448284c0a260f1305d5838cc14e6056b056183b0c1bfa0e23023182e8c13061b8b06d082e841c020b1907e4456ae0a5a04ad05568119c1eae0f2d0b99826a409121b8a8c55c11ac1e261b528f95c14b417860fff056183b0c1ffa0dfd0756828ac0a560a1307898372c0ad61ba107e6440ae09661ecb0549837f414d60ec28ee5c14b41d521433020e86af23d970bc30299812cc14260a930735829ac1c460a83056145d2e133618a106cd82e6c14360b1b077d83a1c3495164b874385342349716810a684492e13d6051b06f582c6c17f609fb0b4082df237170401021883be40a5a0bc307ff85ccc13520ea9054486bcc142609f306e582eac2e860ac3076183ab41bfa0e2b029583cac0a260f1304c9810cc13a6056b07498388c1d02046307d182f041b82048507e682dc417620ab08d79c10040a5a0bc302098152c1d960a2b074083ab408420bc1027e82bf41dfa0a230ba1839d41f56046b028983c4c0aa60a0b052583f2c29660dc5021883ffc161a0e2d07e68694c1daa0e310266452ce1ffe0eb506da8123415a117338296814cc09660a130549828ac14d617430756458ce1ffa0e8907618448c135114338be98100230670f2b07408264c1d2517d384d483aa415120bc907404574e14260f13051583ccc08d60ead075481074158514d387e683ab42f060dca8fa9c14b417fe1c5c8da9c294c08a1135385e1839ac1dd6056307114454e17fe1e5c8f29c787437060bce8d29c2eac1f560a1302898362c0aa60a4b0e1182b44136913938500828c413f20b2d0d118600c17f60ffb02038281c1bd60feb050d8386c1e36099b029d835ec16f604fb058383a6c08b6043b059d83dec130e09bb025d82cd40a8a1151075281094144a0bad05c08798c36c6176304d8837c4296a0ef105ba812741641176387f0811c236c70fc304e883f8408321ca3076c87b523cc71da304e8828c413f20fc307ff827343b4609b1022683de413461f748ed1c3f0c1fc20f8d0e5182c8a3d470b2d07e1836f41d7a1fec8e51c4fb42e460feb05ed810ec2885172384fc83f0c1e760ffb02a283d8c14f911238810812ca3c470fd5075e839f234470f3d051a82df23847052d05e183bf40a69102387ff8294c1f9614e08de1c28c4136209910518827e4165a09eb04cd828ec09f609b10a8882eb409f209bd04cc45d0e0a5a0bc3027e82bf40985154386c8814a4133111438500827ac1bb60a3b05c0839a42069144382b483fa230870ef905cc8122436e917838509828aa37070ef9051c83f5a3b070fff05d5847f408d5118385e183ffc161a0e2d06e583f2c14260f130735811ac15860ec305418740e1bfa0e228a81c58042c811903827d827ec1bd60b1b0d2a4680e165a0fc304ee837741cf9180384f58106c0a360deb050d82c6c17f6048704fd8720223fb0a13078983f2c1c5a0a2d074682a3408620bc307ff82b4c1cd6172089bec10c40aa20e510270839c415611e7d8f5e83ffa2cfb0bc307ff828ac0a560a1307898372c0ad615bc8bdec284c1e260e6b07e5856f61c5a0a2d054686d023d7b0e2d09b0828b2357b0ac302098284c175514bd821882f0c1ffe0a2b02958284c1e260dcb04e9815ac227b0e2d051683a34151a1720891ec37541ffd1c3d8fce83be2287b0dd5052f460f615c21aac881ec3ffc1baa0dde8beec3ffc1baa0b4e89eec677436c91ddd820d85776366a16008ceec100408620dcb02158284c1526041305698394c0aa20e5105b08138409220b11055882bdc1f5e0e808f2ec14cc15561b7507ce826a238bb0ead07ce828ac14260aaa8fcec2ae41dd1179d86c48567415520dd905ac456760a5a0d89056c811b41351169d8200810c417860e230e9a839ac1ed60e8105098264c1f260dd3083683942323b052d08a6826a23c3b1a1d077c45876160e1ce08d0ec28e41aed121d877c82ff41d720ea28c0ec3be408b204ce8ff6c2c8c175a1655024344fb613f20bbd057c829f40a8a0a07070d812ea35db0deb027d85f4239db1069075b825dc146a14490bb6c2aec1bd604fb0583858042fa1196d859b82f5c096e047704bb86ed224db04430591471b60802055107608294220db0e11055847eb617fe0fd7055b82b7414ed1dad820083a041542041305098364a2d5b0a13056946ab60802052d02a883e4c08a60a5305098144c1e2604130585828ac09160dab0799811ac14ca154d09e683ab41b3a0ea905e483a04131215cc89e6c14b41cda1bd48ae6c10040a5a0bc307ff82e241c820ead06ce83aa4083a0f43028183c8c151a09e489a6c100416c2164c8aa6c14b423ea114d8dba85bd23c9b15d5087a4593609c2110d082682c441d02173508ba441360802043105e183ffc31d216f1072882ac41f260b4d0509810b408260fd30745839ac16ca0a8d07408295408aa0e2307e08298c3ec9110d8218814b41ffe0f21087a83e441c2618e90b788144c1562050b04c582d34085a0b650df4447d60aa219d504d445bd6173a0eac8d7ac100408621d59077c453d62cca0a910bba443d62ee204008fbac3d6413b11775890a8715236eb052d04d482fb41551157582b587c4232eb0f5107d8445d60802043102a88394416c204e102488540230eb) (ReplayFast.packedGroup 6 0x21218ee28b4027c432021077c4b886165a0e5d07ae82eb274430bc307ff838b42f420a2c9e10c5804160e048706f58286c15b60efb0d834808608b237c09fe0c3754307a37c189a68970421ea04130ad78284c2cca0f930d7a829424b8313dd0b3286bd422fd31c184cd8366c17360deb050d82c6c17f60efb0b254cb0613f20f39051b4f3061c220b6107404d30608620ef90a5b837e413720ab10788811440ac2204093a0c54dc246e177695a0c39841fc20be10228826c417020a71056083a4252830fff057a8666a4283121d080b8279414820ad09320c14b4138a046d075a4c90623061f2a9120c38a439413c41877a84ac258830fff06ea854bc1ca1384186fe8615a50830a43059483a7240830401074082b244d013781829682f0c08260b1307498284c1e26099305d5815ac1e561047076182b0c1ffa0dfd0b6b4da061ffa0eac9340c2aa40a320f6905b484d3c08a13c818200810c41df209b7021b86e7c33361237087b83cac1b3a0f1304c985ccc14a609d305d9867da5a0309f907ba841a41bae0db7079b8111c1e6a0bb7059b86ed41b320e4502ac8e0041fad3c01850082cb417021435086b4e0063c3a157f075b835dc1df209f907ff8278c16ce0b3707db839dc176e05370dda8296420c21ca9021b82b8429ea177f895c82944355a1e4d07c9455fe166e0bb70f5f445fe27de10f68f3fc104c09261d35050982a4c0a6604f308a983dcc2f3917bf8adf82802377f1a4b06be82ef421dd15bf87d281194094a1fd08f5fc6afc2d7f193f0dda46afe13f210690c3a82aec1d7609bb0e23837ac1fd60a1b074282e143ebd193f84fc83e142ebd1e3f8500828c4165a0a2502128374417020bad075e83a741c420a2107aa83f9417ca0de506d1811c4342e09b0896fc507c2bde105f0caf83c4c22bd1f5f827d87aa22ebf1869055d876d437511d5f84ff862ba2abf0b2507aa4657e13a614ce88afc3be414721fce8b2fc37ac143604fb02038671228bf0adb0e378276a20bf0bab0d67811aa2f3f0a03026146e7e208e199a89cfc2df4236a0f148acfc787c388e1e0705fd83fec080e198706f583fac143604fb05ad8276c394204690e8fc741c35220f49051282e923c3f1a2305fd8101c1bd60a1b091a4507e1456052b050983c4c1b9609d30e9b44fbe1e260a530728457be0a661acf0799447be08d219bb07d445bbe13a60fcb02b5848ba39df0b130f008789a31df0a2905d6443be1f8604fb077d837ac14360bfb024386e0416f9116f8518827c409e20b748d37c2b6c27a209da8e37c37ac14360b07020387f5a3f5f0ded075645ebe0a9a05628dd7c3be41fba0db90774456be08260b13050983c4c1b9609d302b587b1a395f11430c50829f2315f0ef907ff82b8c1dc60bf9020281414205d152f87c98394c14260a930569839ac309d122f8be383ffa385f0ee10cba450be17ba0e030751440be269e12fa8fe7c14b4208e191d0bc782b0c1d520b6d0e2b4473e1df20de104dc83ec2359f0a13078982b4c299f0fcb0e9b4633e0a5a09a90754869ec1b121a4e89a7c3be41f260e53050982a4c1cd60ff30f2a4693e1d260dc904c983cac1d59184f821587b1a209f0fff06ea8623a2f1f052b023587c3a271f099b06cd82e6c1bd60a1b058d82fec1df60e870a814723e083615dd0df04623e3b0614bd0f87c411c1d85170f820d857743005130f877a86ed23a1f0bc307ff8104c16260a130789827cc1e960dcb05d5815ac1d860ac304fe83ff41c461fe707d183f3233ef0e930a5b826e415620f110228813a40ac213870554443de0a5610470aad45dde08620ef9029682f0c2ab61a9b0bd38696c32360f130ee583bcc17e60acb02b583ab437ae0a2b0715812141426051305d584cec1d860e230bf5815c42c7514b782008651c362e0f610228814441c321f868e9bc5d1c1ffd15378aad83c4c13a61321091b84e5c39b5123785ce858cc3b2d143784d88388417e11037823d838523faf16fb07e145f5e17fa1ed68debc3be417860db904dc8388c1b1a16968f6bc100c2daf0e23054183ab225af04c107a44735e1f761757023d4635e1b060ac2886bc280414420ba88babc37ac1fd60ffb027d82c1c2c0211578596825f416fa051d05ae82eb238af041d07564515e2d5a0dca8c2bc10c417860fff05268393424c113978d4d85e9a3b2f11e70f1d4565e165a0fc3051e814f43fd91697821883ffc1456052b050983c4c1b9609d30fa383f32362f0431077c828ac0a560a130789827cc13a616c08d0bc3f0c14b60b0705f883b34164510178e1883be23fcf0431077c82f0c1c460d8d023182ec4090911e7821883be417860fff029982ccc1e6604b305098144c1e260a9307358132c17e60fcb053583b0c158609fd071183e8c08c60fcd024282ec41b1917a7821883be417860fff029983ccc09661733050983c4c15261ecb076582fcc14d604230761860ec264f0aa30251812141f9a057102664789e1ffe041305898284c1e260dcb02b5838b4298e0a2c8be3c38b4145a043105e183ffc149a0e4d0ff047b1e08620bc307ff87c4422791cc78789855d2298f043105e1842841ffd1f4787a682ac22e8f1023071646d1e1ffe04e1074683b922a8f0a1902b44651e1df20fff04f18411c090a13d505154711e35da0aba8a23c146c3a0212868823c55940a591f87874082a240ac20ae889c3c2b241d011d8789d0837ac2c39198785fd8101c1bd60a1b027d85c1a250f09eb020d837ac14360bfb0243853422e0f09db0d83c7284337604688e83c2804084a0b490dbd82e923c0f0d7d0edd82df2340f0a01059682fec080e0deb050d827ac09f609bb023283e94084a0a2505d682a94170116fb86be85e0416f912fb82a8815841ec2169c8c7dc280439420469072486dee0a420b8089bdc14b4091212d508a9829a41f5a1c3c8b3dc2ffc14ed1a7b820083aa4135209c904c483a0220f709eb028d837ac163609fb09d0476ee0a7a0a3d0f51466ee14020b2d0724815242c211abb84f683ab22577))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3e1899ecc3be41472043907ec8375c63b20f37073b8ed6263b309f905ff812e4138e041704fb811bc09de0eef04f782fbc1f1e0e2f0557815bc0ab230d9856e89d2241b32bd107cf4fd6617fe0e0907478af441b1d3b5985eb82ffc14ee23598523827e4513204a902ac82d9c12ee0f67023b812dc176e0b37055b8100408620add122c8dfa413420da1198c491661df22db10b3e88a8477320bd9021c83f6476d127999e108d64277330fff164c879f47a122e5106e582f2c1e260a13028982e2c16960eab056982c2c0916329905868862265330e35024a8299474912c998200810c413420da118184a2667e320fb505b38dfa27e330401021883be413420da11a9882d1a663309f902ac82b744a3230309a8cc3e6414a1251987ff8394c1526042b1c18838b27c3309f704f78af441fdd2619850082ffc1302387107d3488661f6a0adf072f815bc6fd124198b878df4415b619b515284806657a2047e9ff4caf4413fd2fe995e883dfa6fd30ef907ff8278c73d12be985eb82ffc50e20a769ef4caf4414fd2de984fc8af440ab20bce9cf4c390c4952167b05eb83d9c13f22ae902ac8c5c41fad2ae9877c8cda417b20a39021c83f64096e0a4705db87eb412ee0b37023b83f5c156e3b69851b89d241c6d336988308b9a462e204b705db82cdc3f5a09b704bb811dc261e0ab69734c14b41ffe0b0d06ea8c5c42a5e14bd0ec18f1c41c5a0dcb05e58284c0a260ad3058583a2c1b160e6b077582f4c09160a4b0a1884cd44c8221d107568db2414ca30d10ed682b8438d936a9824384b0478413aa98500827ac1bf60b81071483a7259530f2905d44d2a613f616809254c3ffc1eea0af506ea811dc1df20fff050482f5c096e0bff053b88ca6176e0b37052382adc20d209771ae48f8a43f5a196c9f14c3be4147204591f108b9c4086a130f0292843d42d020413057d83bec14260ae107f58286c1f26097b05dd829441cca0a11095c83d541f7a04369ae4c27e41b320559052c841841fae1e531938810da6d93052d05e18f1c4266a09ed06f683bb427ba04c314a48740a71930a0107d4811a46e9204290724850026e932391059649d2632062571056d8276c1bd60a1b04f582c1c080e3c210e704a5261df20fff1f28815341bf20e5507c8895427493052d05e183ffc5f1204c3076183a0c1b060e23075682a3417ba0a6d07b24be260862052d05e182ffc1ffe23210561811b408ba3f2106f683c8c14ea1b470f20486260a5a0bc307ff8f424661214bd0ec185bbc3cfa3c7107898372c16960a13056989c244642046d06fe8bbc41d592709826183a0c1b0621089984c3be474120ffe9e84c39ac1ed60a1304c98372c1ba613210f3e484261df20bc307ff8388c40123a09820483fe426420ad304e98284c1e260dcb05d5813ac0a562af09004c10040a5a14bd0ec185bbc3cfa3c71075683c4c17960fad053682d4c1c96051305da8122c15d621409778c388c1dda0ded0526883c255e30fff05868b3c470820bcc9678c14b4178604c30761827b41d062b909078c10c41ffe0fcd053a8372c179604b505098144c26a60bd3084d8e7424ae30b2d0e508b64408d13171877c83ffc14123fb09738c3be408b20ef907ff828247f8132719be082b842efd3c7187ff82c34648134719710847ba48e32bd1027f4e1c657a205669438caf441aed3071887a8457a40e32bd106ff4fec61baa2b2114d84dec61ffe0b0d06fe8bac257630bff1f588137a47630bff1c9882e9a5b630bc307ff82eac2f7a046a94d8c3be408b210f5096f4fac657a20ede9758c2f0c41620e2307ff83a0c149a0fcd06e583f2c14260f130515811ac208e0ac29058c39ac0ad60a13078982eac0a56233108238635a4663052d02958da042f1d3531851c894c652620ef89c98caf441ccd2931822c829441f260a5307298284c1e260a930515839ac08d6178f02158411c48633a2105614e0c6161a130f02934c0c6266a0a509018c2f5c57a13fd187e282f54788137d184fc8396426620fa895e8c27e41fc604b7023b82adc09ba0bb718e84e746239e0ab094e8c62c415b531d184bb8fd4243a30fff06ea8b1845882152f0f88881440aa132d184fc83cf41f7204190c1a8551c734138d1856d876d434dd30d1820083e046ea13f5184fa82cdc2d7d37518220813924ea31a070d114ed461df2045914c84cd461baa040e91a8c37ac1fd60bfb07838540a4aa304310528871b4092220110ed64f9462f5e0ffe9728c15ac48a13651859682b6c2cbe09da9528c2b6c13b60deb050d813ec3961345188e28455a48a31f110b774e14614420b549428c2c4c398e1cee9028c3ffc161a113105b0838b428ae31a095c8c388c285e0eac91c8c11a41f522d9182a4863ba6b23107b0cc38640c3b0d2991859b82ffc4d220a7704fc83f8c1aed269186bb827e45c220bd907c2814e4176e0ab704fa83be417fe0a7705eb83d9c148e04b704bb811dc65820e37026e82ae409123a110f3f810d475c20eb70a238711c2f7d2e1185db898426c23097b05aa4984660222a109d08c12245fc12a1185ff829dc17ae04b704bb811dc5022175f055b4a04609ba0ab69808c27d4156d20118e1782ac27fc30a350a234bf861df20bf90f8884e6c1cd6056b05b58610c13520a13078982a4c3ea609b3027982dcc1d66159d09bd82d6275c30ef905e184b544ec20533059984e6c14260513053c82acc1cd60db3053486ebc1c452761820083be40a5a18cf05548610c13921f53074083eb413c20de904d9836cc17660a13028983c4c0ae60df3057985e7409092c618200810c41cd6056b07b58284c1e26099307c982c4c1ba60e5108988154479820ab09ed0c2cb408ca0fa5021287bc273430a0115a0828c263430401021883ffc26fa0ab10216838443baa0dca9950c2b74261d22a185e183ffc1f260e53050982a4c1cd6042b0ade4828635760ec29f90c14b414561faf06c5838d429812b2187ff837542b5d2321829682f0c1d060d830711827f41d592921829685f5c1785) (ReplayFast.packedGroup 6 0xb8107a4838a4175137cd8500828c4165a0fc3079e84e7c1c2a0f4107f0810941d4a0b8104d882eb409060fd107148368c16420b230221845ba459b0a31059683f0c1c1a27d505fd837ac1cf630f51cba4fd3614620fc318268787c4a9a1b31120c82b6c1c1a0deb1c62894324a9b0a01051883f0c09f60afb077d837ac1fd60a1b056d825ec090e0fa902348580408920e0d05c083c9470a1304d9efa8fc3409f60efb06f58286c0936055b056d82aec17f6048707d4811a43a0e38f50500828c4144a0b8107a488904591a0b7d078a858041d6204109646c28c41f863e4507068565c78420b6306be4fc364a1a0deb02ad82b6c15760fa902348d1c43a0e0f4905128f5124a1b0a01051882cb41f860e7b190681094144a0bad05c08c0344481320d851882cb41f860e15028a828f4175a3ff51806c84d41c1a2c749ffac2804165a0fa902348df54153a049d05a08eaa27beb0b2d07dd811ec14f60deb07f58286c09f60edb075d83fec1eb60fa902348d1c43a0e0f4905d68289449eb337505d24e3d6174a18fb1ea24c3d6084a2f74907ac11a4768a2f75963a82eb26eeb3b7504fc49dd6176e34749dbac291416723dc499bac27e4165a0a9d058e87284148a0d7c9cbac27e4165a0e7b027d8b1d4175a0a3d070a811ec718a0feb052283fec4fa92c75859288d1268eb3b3518da82adc40ea313507a7481d613f20add0bb6884d452f229b5189a84e3c48f20445052282a141b0a0b3915fc4a6d6261e0e9698dac280414620fa10230829841e8e0b27021383f1415ba2735051e814f4165a22150f5182eb4164a0f55179ac39ec46a2097a939ac735c16293b35969a826741df20459129a898d25a6b176d149a82ada4a6b0fff04ea8ae52526b3fd104db4c4d61f8a2e34909ac2b6c336a38d0971acb3946c6b20950b40498d673aa10f513a04a8d6446a3171075b488d61ffe30350bee850f415ba130f091e8277a606b2b851a2a480d657a209d69feac2cb41b5a20709beac7a84165927d59a2882cb277ab0fff06ea827541fae0ef9051c8e7546aaa04369ceac10c41df2052d05e183ffc08260e13058983a4c6f020a13028983c4c132609f306e5826ac175609cb02b583cac208e1d0f076182b0c1d5a2321149082a0c264e05029aaac43d44e821237087b8411c1b3a173307898294c13a60bb307398d30264ab2c5518dc8ae54089d2c5594388d1561c862b9506e78d65250ab22151d128dd2240ab0ef904fc81564472a0ecf051c8e792572b0ef9051c8a392472b09f902ac8a6c41d9d359590ca827e41ece1b8302ac88f12432b2695164a4fa5613f20559056e8ec524d2b09f914728279c0ab23b15056e83c5a592b09f91c4a8156471c9389591e28e392512b168107e28825609f60deb077a87ed26e2b3a6505eb8ec5614020b2d150a82d14098a0ac505fb839bc093e0a9f1f0a8ed640a3d3e1587ea8287c174a0abb1912826ea542b0a4707b38c052442b04fb077d837ac14360bfb0243858043c0d301595f283f9c1dee0a6f05778a394678a044e95f2ceb941bea0d97028783c7c478a28e505674e79608260b1307498284c1e26099306e582eac7ac93ae592b283cdc1b6e34e49172c15941bae3b589672c5db43f2134e586eb82d9c71cb0fd71472c3be408b235b914d88104c16260e93050983c4c13260dcb1eb2c15ac1e56104716dc495966cca0db702008ae14090235251dac8125a6ccb0a17058f88f1274cb04010218827e40a020b01078083a8413420da1025882e1c1c8e0ec706e38129c0a62382502b2894c4168e3325059c82b1c1df20fc7051a85db46a320fff07c98114c14a60e5305098144c1e260a9307358132c08d6042b0516838b46e4a0f0d0fc88149a6e4b0bc30711836341f46179e9992cf494088e33c49e92cf1e40add2d259b54858026a4b0bff05a883f9c1b2e045702ab8135c13f20b17056e8dc12744b0adb0cda8517a644b0deb050d82c1c080e160107ea87f5a704b0401021882c0409622bc49fe2c3ffc09ea0f37075b83edc75712bc59dac8289a678b0b3711e2c2edc57093dc5850082cb413d6051b0925837ac16360f3d051e8156c15b60abb05fd827ec175a0d7d078e82c74175212d705d24e3161f76047b06f583fac1cf604fb076d83aec3ca13b458596828f415da0e1491a2c3af40aa93d4585008156c1f760e15028a83cf4147a0b4107a44f916140211ef0724863ec15f60b8107f5828846c213c45877c82cb408720fd90797836bc71921903076d82eb41fd60a3d0212840da570b0f3716c24ce1671a2174b0bb68afe25b0b388507ba83edc156e0add06eb83be41ffe248507218278c09ea0af5055b8848439da0e77051a88ca2490b1bb515d84e2161df20fff073b8bc1413c628709782c841457d13705851a85db452f22479022282914150a0d85059c8e3446382130f15fc4c41617b239b89082c390c1bae0fb71d028159446b13a0584fc8f9e462f20445052282a141b0a0b39055b83adc7fc20a350bb68e34463823979079a8afe614020b2d0f0382fec1ff61a0706f583fac1bb60a3b073d813ec1bf60b0706c383a6c08b60b5b021d8381c130e05250d1482e94144a042505c082eb409060e29075e878fc1752154302ba83d240ad2055507f283fa272f31f9104db4a5e63bba3fe098bcc3adc5cf23e79856e82ada5cf30ab7051a8d1e24cf30ef9021c83f640a5e279907574f1e6146a2c79856e8d1e62eda24798e478567c2c023c2105838121c1bd60a1b02ad82b6c1df6046907d486cc43a3d2db9921883b0a6b730bab0f268417a737334b905eb886e263732bd1020f486e62cf60fff1438813d41e6e3ab986db8375c088e0b67029b839dc6fd134b98200810c417fe3d39024082a0416620f3102738155c1eae2339199ccaf441dad2339891e8ed627a730ef904fc82ffc5fb20df5079382a9c172e0e0f058782bbc163e049f079f83afc177e2019051c810e41fb204cf0597826bc0ab230d9110c4bf661ffe0dd519ec8afa277b310f51da84af6617fe)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2be9051c84184166e0ef907ff8d4cc57d20e4304f189dd46c6a21209359c41845a6630b3165982dbc65420b4e9659c3be41ffe2be904f18375476b130b3877c83ffc57d209e318b883be41ffe353315f48278c16de2a349699cff1457d13533879a8f8cc17fe0a7705eb8af4420d13e33877c83ffc52a609e305fc810140a0a0b050782898647eb23c4315ec82f5c17fe27531be98bfa41cfd37d390e9859ec7faa333915e888064406a3fe9106c8a14408be3243087a8757a43a70bff056a8d34c15fe0eff02ab82d5c1bde099f06cf826fc56a534d39fea8cce457a23de9101a8ffa441b231b9022f8cd4a4ea70bff1238825fa56a7167b19a9caf4440321d351dec82f3c31523153076f4a54e0a6e3e5298a9c27e40ab23f829f29c10c417860bff15f1837d417ea0ff5020683c9c154e099705cb8383c161e0aef058f8127c167e0f3f075f836fc177e2713100c83be413f20fff050483f341b960bcb07e58284c0a260f130209828ac14960f33023589f8c49260b3905974924e1df2052d021c8280c09860eb50761829b46d052713877c83ffc14120fff100c83f341c860dcb07e58284c1e260413051583ccc08d62c13056a89f8c1faa0ddf18828fa541cbd2c1390098377c620a0e5f081e8fa544fc5201384fc89f8c0ab22c79072f49f8e099e181d18384af8e1df2254305ec828141c0a167b04bb83be413f20fc313b18148c094e0ea706cb83e5c1e1e0a9f025f82afc1f7e3de910b18390c14720bdf056781564678a0ad51cfe49d8e40623cc307db8858c5ac60ed71f314b58e1df20a391f3183e1c1c2e2143024b4858e0aca31049f31c2cdc48c626191e21813fc08be09d70f0e82f3c64860ad516214918e1df209f9029683ffc1472043907ec8868c095a0467053382b5c173e0b7f04e7815645b0a0ad506ea895f41fbd21a38223827e4165a3b2304d68369c1cae0ecf05d7812bc0ab20f5f056e810d434060bfb0203837ac143609eb04ed84842764709f9131182b5472460559052788b9447fa0b4e9c91cb88c168a0bc7028b8d994149d2e23917283f541d6d262384fc83ffc604633c302a382b9c17ee0b7702ac8ae14458633509811c27e41ffe0b4505e38145c149e055918c18ae12678709f91ce18156414b20e4f07a38f7f2738722c31cdc814bc7b062f0305a78297c152e0add1692841ec4cf122c382b28e7f279870a01077c827e4165a05090584837dc091e0a8f05c78d50c14720f7702ac83fdc146a0add1d12836a26a8739b905074950e1df20fff050482d9c6c85214384fc83b9c0ab235249b21c25dc1cee0dd718218afa264872de919e282f3a78870e4711d84b10e13f2055911e2862a458f22bb09821c390c1f6e39829fc1cb1e470fa0add022282914150a0d85059c8ce127b070a0106c08369c43fa0e269cc1c111c1e6e3e8298c1c375473fa0e1e9f41c2ffc59060a769b41c14b41b960fcb050983c4c1456046b10504b20e4606330305eb8c20c1d3e2f029841c11dc1d6e0fd51d814bc0e1cde051f07ea8e7f276070b37173e83ada660725fd07ff48c0e13f20fff06cc8156414b225fd1f0183ddc5bfa04f69f01c980c1c9e0f4716014980e6f02220316018f00c098d220387e78f00e4a6a35549601cfff45006042f16fe82d3a500737e907eb8dec4209d3ffd87ff815947bfa20550767828bc13aa35fc91fec28d40a9d3dfd9dea8c9525bfb25351afecde046aa925fd86ea88b9273fb0dd7079b8c7f6096e21fd851883be41f862e7d05ec810e41fb21e531dbe828341c1a050d075383e5c1e5e0daf02af82b74788a38c914e88b1d276fb0a010518895f41f4204610530899f4084d257d9f3e8379c17ce0f17056e8a1527cfb2c79055b4b9f64eea0f35103e499f6165a0add110a8bcd448fa0bad051e810944e69247d875e8557a70fb051b14bc82c6c6951207d855b88ef4133a1fad1bc083be408b210f514a048ef66e2a0a471ece82edc2eda29791f2e83d9c1fae0a01077c827e4165a0fff1bc08275408b210f514a086e7c442a138f1ed083674173a0a2b071582cac2e660a13028982a4c1f26044b05c983e2c7fba0be30b0082c1c1e0e0a8706f583fac1c360bfb071d83f6c0a4a0ba5021282894175a1ea305c08788c1e7a2b5c9feec100414020b2d0f0382fec1ff60deb07f58376c14760dfb05838361c08760fb50292850c4174a0ec5021282894175a0b81075e82b041d022841071b8ad745eba0a370501813441b692f5d84fc8d5741f72098516ae4ad761cd2339d06c8814a415312d5d879e84e4a6abb1a290aa18e974086e32d10264853227cbb09f9052282a141ece2a5c9d2ec72bc77392a5d850082cb4442a1e0705fd837ac1476052505d281094144a0bad05c083af42a863b9d899a83f5c673b3781087a8f2027b3b0f67051883f0c693a050d0bb6884d452f2221504fc8b27448f20445052282a141b0a31c115fc4b276643a09f89a4ec28c4165a0fc305c88a47413d60beb028d8a5e46eea0deb07f582c6c141a0e0d056d83eec12f609fb107a4a476146209f907e18a5b4141a176d109a88854443a321d859c86c1a443b0a0104fc82cb41f863ced079e89064148a0d8518e08ccb43446275106f583fec1bb60b0707f5810ec22a20425020a828941d4a0bad07f4810641702056904de86f0c75520f8d09364f3b613f20b2d19b6829142c020fa9023482c1c3a0e0deb05d68156c153a342d05d24cdb6665a0deb0583853441ff60feb05ad8b0b252db09f91fa681114148a0a8506c282ce41c7236511856813ec15f60efb06f583fac14360a9b07cd8156c15760bfb072d8136c1b3604870d1182df41afa0a3d05db8280414620fc3087786efc157a0b63125682894142a0b8107a48374478020ba90238850da495b3d4505d281294595130ad916685db46382332d06f582c1c725a11b50a684ccb60ab60bfb0d118692c685a24f5095d4e4b61e360d7b05bd82c1c166a14d107fd8681c1fd60b5b07038261c6f9a2c2d88a88d0b614020b2d021282894175a) (ReplayFast.packedGroup 3 0xbff1a998d82c138e041704fb813bc1dde09ef05f783dbc096e34f302b74d82e17fe0a771a9982edc60160edd04d38295c091e0d7f071f8cbcc16bd300b9a9988fcc1efa0a67056b8263c16fe053f197982b7a47e735331f7982a9c172e0b0f079f82efc147e32f3072f4fbce6a660a4704bb826dc1ece047711794cbce096e24f29179c12dc17ae30f3055b4d3ce0a6e24f387db836dc1cee30f386eb8111c16ce09f91339836640ab20a59083083cdc52e60ef907ff8afa413c63dfc94b9cafa41c860ab7021a88484512a3fc49339c3cdc1b6e0e771359815941f8a0a3519d98afa41c861fad109082cdc1df20fff15f48390c13c6106118fe4cece1df2))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| pos 12 ||| neg 22 ||| pos 36 ||| pos 68 ||| pos 76 ||| neg 103 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 12 ||| neg 22 ||| pos 36 ||| pos 68 ||| pos 76 ||| neg 103 ||| neg 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 12 ||| neg 22 ||| pos 36 ||| pos 68 ||| pos 76 ||| neg 103 ||| neg 107)) (b8 : f 8 = true) (b12 : f 12 = false) (b22 : f 22 = true) (b36 : f 36 = false) (b68 : f 68 = false) (b76 : f 76 = false) (b103 : f 103 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 24, 45, 72, 136, 152, 207, 215] := by
    by_contra hno
    have : (neg 8 ||| pos 12 ||| neg 22 ||| pos 36 ||| pos 68 ||| pos 76 ||| neg 103 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 24 ||| 2 ^ 45 ||| 2 ^ 72 ||| 2 ^ 136 ||| 2 ^ 152 ||| 2 ^ 207 ||| 2 ^ 215).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h24 : (2 ^ 24 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h24, h45, h72, h136, h152, h207, h215]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 24/2=12 by decide, show 24%2=0 by decide] at ek; simp [b12] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek

end Packed32Bank.L4Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed32Bank.L4Proof : Packed32Bank.R0.H2 := by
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
  have result := Packed32Bank.L4Data.last (CertH5.Sinz.extAssign p w) (Packed32Bank.L4Data.link m sz extraU0 extraU1)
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
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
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
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed32Bank.L4Data.block (CertH5.Sinz.extAssign p w) result b8 b12 b22 b36 b68 b76 b103 b107


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 :=
  (Packed32Bank.R0.main (Packed32Bank.R1.main (Packed32Bank.R2.main (Packed32Bank.R3.main Packed32Bank.L0Proof Packed32Bank.L1Proof) Packed32Bank.L2Proof) Packed32Bank.L3Proof) Packed32Bank.L4Proof)

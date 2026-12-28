import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (∀ z ∈ ([(31,true,true),(27,true,false),(47,true,true),(35,true,true),(21,true,true),(42,false,true),(7,true,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(31,true,false),(27,true,false),(47,true,true),(35,true,true),(21,true,true),(42,false,true),(7,true,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  (∀ z ∈ ([(31,false,true),(31,true,true),(27,true,false),(47,true,true),(35,true,true),(21,true,true),(42,false,true),(7,true,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(31,false,false),(31,true,true),(27,true,false),(47,true,true),(35,true,true),(21,true,true),(42,false,true),(7,true,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed32Bank.R0.H1 := by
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
  (∀ z ∈ ([(16,true,true),(31,false,true),(31,true,true),(27,true,false),(47,true,true),(35,true,true),(21,true,true),(42,false,true),(7,true,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(16,true,false),(31,false,true),(31,true,true),(27,true,false),(47,true,true),(35,true,true),(21,true,true),(42,false,true),(7,true,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed32Bank.R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (16 : Nat).testBit h.val) ∧ (s i == s 0) = true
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 2348851203) (leaf 4496334851)))) (.fork (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))) (.fork (leaf 2348900355) (.fork (leaf 2348965891) (leaf 4496449539))))) (.fork (.fork (.fork (leaf 4496580611) (.fork (leaf 9866092675) (leaf 9866109059))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 37934023614467) (leaf 37934560485379)))) (.fork (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (leaf 108311090339971) (.fork (leaf 90719172731011) (leaf 90719709601923)))))) (.fork (.fork (.fork (.fork (leaf 108312969388163) (.fork (leaf 78624276406403) (leaf 83022322917507))) (.fork (leaf 91818415939715) (.fork (leaf 83022725570691) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (.fork (leaf 117877573070759544562450567) (leaf 1122313))) (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 40134926082057))))) (.fork (.fork (.fork (leaf 92918464454791) (.fork (leaf 92919001325703) (leaf 92918464454789))) (.fork (leaf 92919001325701) (.fork (leaf 118482109776547054372307076) (leaf 1155085)))) (.fork (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 42334217707533))) (.fork (leaf 112709673787525) (.fork (leaf 112710479126669) (leaf 112711552835717))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112711552966797) (.fork (leaf 119690002524450360552145028) (leaf 1171471))) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 81605370723245044522893318)))) (.fork (.fork (leaf 87420906365063) (.fork (leaf 96217938911367) (leaf 113810124955783))) (.fork (leaf 113811198697607) (.fork (leaf 113811198828687) (leaf 120294539230241169366663302))))) (.fork (.fork (.fork (leaf 1187857) (.fork (leaf 9346855575561) (leaf 44531361898509))) (.fork (leaf 26939175854089) (.fork (leaf 44531361898505) (leaf 44531361882121)))) (.fork (.fork (leaf 82209907356971112272592904) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))) (.fork (leaf 82209907429036952849055752) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)))))) (.fork (.fork (.fork (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 83417800140907063963435012))) (.fork (leaf 83418980732527781374738436) (.fork (leaf 86321931657349) (leaf 99516339658901))))) (.fork (.fork (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (leaf 117110136316053) (.fork (leaf 122109330011298504329281668) (leaf 1237015)))) (.fork (.fork (leaf 84023517438318590189256710) (.fork (leaf 87421443301511) (leaf 118208171548823))) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 1253401)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760))) (.fork (leaf 84628054252200188107194376) (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548)))) (.fork (.fork (leaf 123318403422878472489566344) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))) (.fork (leaf 26) (.fork (leaf 154) (leaf 1812094987))))) (.fork (.fork (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 698225385127853240133640929290))) (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 12550627475)))) (.fork (.fork (leaf 14698111123) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845)))))) (.fork (.fork (.fork (.fork (leaf 51129237069837) (.fork (leaf 86322065875085) (leaf 121506572230805))) (.fork (leaf 124527476834463938610626700) (.fork (leaf 17044242358287) (leaf 52228882915351)))) (.fork (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))) (.fork (leaf 122606352326811) (.fork (leaf 122606218076311) (leaf 122608365592731))))) (.fork (.fork (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 53330676293663))) (.fork (leaf 53330676293661) (.fork (leaf 53330676293649) (leaf 106113677910169)))) (.fork (.fork (leaf 106113677910161) (.fork (leaf 106113677893785) (leaf 106113677893777))) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 1351717))) (.fork (leaf 29140078370853) (.fork (leaf 95119098552453) (leaf 125905692598437)))) (.fork (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181))) (.fork (leaf 126945623549545180858433668) (.fork (leaf 1368103) (leaf 30239724216359))))) (.fork (.fork (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127550160255335989672951942)))) (.fork (.fork (leaf 127550160291364786691915910) (.fork (leaf 127550160291368085226799238) (leaf 1384489))) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678565896)))))) (.fork (.fork (.fork (.fork (leaf 101716168319113) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261)))) (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))) (.fork (leaf 90673421238059478307602444) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))))) (.fork (.fork (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 91276186993368266130636814))) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307114532419996565646))) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 35737416622097))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737416605713) (.fork (leaf 35737416572945) (leaf 106114751783081))) (.fork (leaf 132504104607919) (.fork (leaf 132504104607917) (leaf 132504104607913)))) (.fork (.fork (leaf 132504104607889) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593222676) (leaf 131779851142528144019587220))))) (.fork (.fork (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917195880447467618452) (leaf 93696104730989123407757334))) (.fork (leaf 135802505322675) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251414)))) (.fork (.fork (leaf 106115288703129) (.fork (leaf 106115288604825) (leaf 136902151184553))) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 1548349)))))) (.fork (.fork (.fork (.fork (leaf 35738221977645) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053)))) (.fork (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 1564735))) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 35738356146207))))) (.fork (.fork (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 140200686117047))) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559217))) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559265))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 54430456635395) (leaf 54430590853123))))) (.fork (.fork (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 1613893))) (.fork (leaf 46734412161093) (.fork (leaf 97926681115943859833552900) (leaf 136617030250594996665729156)))) (.fork (.fork (leaf 136617030286623793684693124) (.fork (leaf 98531217821735768159698950) (leaf 127007486173319))) (.fork (leaf 1646665) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)))))) (.fork (.fork (.fork (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 1679437))) (.fork (leaf 51132458639373) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)))) (.fork (.fork (leaf 130306960629963) (.fork (leaf 130305886871693) (leaf 130306155323589))) (.fork (leaf 130306960662733) (.fork (leaf 139035177109791426989293708) (leaf 1695823))))) (.fork (.fork (.fork (leaf 52232104501263) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726))) (.fork (leaf 131405666967751) (.fork (leaf 131406606508239) (leaf 139639713752531290929283214)))) (.fork (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 53331750412361))) (.fork (leaf 53331750412305) (.fork (leaf 53331750395977) (leaf 53331750395921)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53331750363153) (.fork (leaf 132505178595533) (leaf 132505178579089))) (.fork (leaf 102158438020456222074355730) (.fork (leaf 51132995510293) (leaf 102762974726248130400632900)))) (.fork (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974708232082422267924) (leaf 134704470204565))) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))))) (.fork (.fork (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 52232641372183))) (.fork (leaf 103367511432038939215151174) (.fork (leaf 135804250415303) (leaf 135804250415255)))) (.fork (.fork (leaf 135804116164759) (.fork (leaf 135804116066455) (leaf 142056975131983386175389846))) (.fork (leaf 142057860602721072089546902) (.fork (leaf 1777753) (leaf 53332287332425)))))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (.fork (leaf 66526963769417) (leaf 53332287234073))) (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136903762043033)))) (.fork (.fork (leaf 136903762026649) (.fork (leaf 1794139) (leaf 1810525))) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 53332555767837))))) (.fork (.fork (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693))) (.fork (leaf 105181121517887267174711324) (.fork (leaf 139103053717709) (leaf 121510330736797)))) (.fork (.fork (leaf 139103053717661) (.fork (leaf 139103053652125) (leaf 143871470702081848601313436))) (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701903))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 105785658223678075989245982))) (.fork (leaf 140202699579599) (.fork (leaf 122609976598687) (leaf 140202699579551)))) (.fork (.fork (leaf 140202699514015) (.fork (leaf 1843297) (leaf 106390194929471084095537184))) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98))))) (.fork (.fork (.fork (leaf 226) (.fork (leaf 6778806339) (leaf 6778806307))) (.fork (leaf 6913024035) (.fork (leaf 7181459491) (leaf 7718330435)))) (.fork (.fork (leaf 7718330403) (.fork (leaf 1193447346517305449837751713954) (leaf 57731139264581))) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061)))))) (.fork (.fork (.fork (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 57731273482311))) (.fork (leaf 131407277777123) (.fork (leaf 135805726941411) (leaf 131407143526567)))) (.fork (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 1908841))) (.fork (leaf 66527500509225) (.fork (leaf 108807751488355205487820840) (leaf 136905372803303))))) (.fork (.fork (.fork (leaf 132506789404841) (.fork (leaf 136905372803301) (leaf 132506789388457))) (.fork (leaf 136905372803241) (.fork (leaf 67627280851043) (leaf 67627146567723)))) (.fork (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 1941613))) (.fork (leaf 110016824881924623630630988) (.fork (leaf 139104396091621) (leaf 132507057823949)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139104396091597) (leaf 139104396091565)) (.fork (leaf 132507057627309) (.fork (leaf 148707174039094307952623788) (leaf 1957999)))) (.fork (.fork (leaf 110621361578709332567834702) (.fork (leaf 140203907735783) (leaf 132507192058063))) (.fork (leaf 132507192058031) (.fork (leaf 140203907735759) (leaf 140203907735727))))) (.fork (.fork (.fork (leaf 132507191861423) (.fork (leaf 132507192107241) (leaf 149916247450678124873580720))) (.fork (leaf 149915694034844014924660912) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)))) (.fork (.fork (leaf 149916247450677025093320880) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (leaf 2007157) (.fork (leaf 68727597867093) (leaf 68727597867061)))))) (.fork (.fork (.fork (.fork (leaf 66528305913909) (.fork (leaf 139104933028069) (leaf 139104933028053))) (.fork (leaf 136905641205973) (.fork (leaf 136905641074869) (leaf 151125025727869210456785108)))) (.fork (.fork (leaf 151125025714356761367576756) (.fork (leaf 69827109511255) (leaf 69827109511223))) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 136905775440087))))) (.fork (.fork (.fork (leaf 136905775308983) (.fork (leaf 2039929) (leaf 66528440393833))) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624))) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8523849851) (.fork (leaf 935920755438411884356153589818) (leaf 16846315739))) (.fork (leaf 16846315707) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))) (.fork (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732019293))) (.fork (leaf 68727732019261) (.fork (leaf 139105067245805) (leaf 139105067245789))))) (.fork (.fork (.fork (leaf 139105067180253) (.fork (leaf 153543024963568506460930236) (leaf 2089087))) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455)))) (.fork (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 140204578889967))) (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578824383)))))) (.fork (.fork (.fork (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023611969))) (.fork (leaf 70926889394241) (.fork (leaf 70926620958785) (leaf 141304358904001)))) (.fork (.fork (leaf 141304224686273) (.fork (leaf 141303956250817) (leaf 4235779))) (.fork (leaf 4268551) (.fork (leaf 4301323) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4366867) (.fork (leaf 4210959) (leaf 4260111))) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))) (.fork (.fork (leaf 4309265) (.fork (leaf 4227349) (leaf 4243733))) (.fork (leaf 4210967) (.fork (leaf 4227353) (leaf 4260121)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4210971))) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043)))) (.fork (.fork (leaf 4210975) (.fork (leaf 4227369) (leaf 4260137))) (.fork (leaf 4276521) (.fork (leaf 4227373) (leaf 4243757))))) (.fork (.fork (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4227381))) (.fork (leaf 4243765) (.fork (leaf 4210999) (leaf 4227393)))) (.fork (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))) (.fork (leaf 4358465) (.fork (leaf 4227397) (leaf 4243781)))))) (.fork (.fork (.fork (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4227401))) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321)))) (.fork (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211023))) (.fork (leaf 4211027) (.fork (leaf 4227413) (leaf 4243797))))) (.fork (.fork (.fork (leaf 4211031) (.fork (leaf 4243805) (leaf 4211039))) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961)))) (.fork (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4276585))) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4211055))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))) (.fork (leaf 4325753) (.fork (leaf 4211067) (leaf 4243835)))) (.fork (.fork (leaf 4358523) (.fork (leaf 4407683) (leaf 4432411))) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))) (.fork (leaf 4407687) (.fork (leaf 4424073) (leaf 4505993)))) (.fork (.fork (leaf 4440461) (.fork (leaf 4456847) (leaf 4424081))) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4440469)))))) (.fork (.fork (.fork (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707)))) (.fork (.fork (leaf 4489627) (.fork (leaf 4538779) (leaf 4424093))) (.fork (leaf 4440477) (.fork (leaf 4407711) (leaf 4456863))))) (.fork (.fork (.fork (leaf 4424101) (.fork (leaf 4456871) (leaf 4424105))) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4407723)))) (.fork (.fork (leaf 4440491) (.fork (leaf 4489643) (leaf 4424109))) (.fork (leaf 4440493) (.fork (leaf 4407727) (leaf 4456879))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407731) (.fork (leaf 4522419) (leaf 4424117))) (.fork (leaf 4440501) (.fork (leaf 4555189) (leaf 4407735)))) (.fork (.fork (leaf 4456887) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4522433) (.fork (leaf 4440517) (leaf 4424141))))) (.fork (.fork (.fork (leaf 4440525) (.fork (leaf 4407759) (leaf 4456911))) (.fork (leaf 4440533) (.fork (leaf 4538837) (leaf 4407767)))) (.fork (.fork (leaf 4440541) (.fork (leaf 4407779) (leaf 4440547))) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))))) (.fork (.fork (.fork (.fork (leaf 4440557) (.fork (leaf 4424177) (leaf 4456945))) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4555249)))) (.fork (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4424185))) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489))))) (.fork (.fork (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))) (.fork (leaf 4489723) (.fork (leaf 4555259) (leaf 4424189)))) (.fork (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 4456959))) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 286731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138723) (.fork (leaf 11275427880) (leaf 1138747))) (.fork (leaf 548875) (.fork (leaf 14228217940) (leaf 1138795)))) (.fork (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 10200743955))) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1204259))))) (.fork (.fork (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 1531923))) (.fork (leaf 1204283) (.fork (leaf 548883) (leaf 13690830867)))) (.fork (.fork (leaf 13691412556) (.fork (leaf 14227767315) (leaf 14228283476))) (.fork (leaf 1794067) (.fork (leaf 876563) (leaf 1204331)))))) (.fork (.fork (.fork (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675))) (.fork (leaf 1990803) (.fork (leaf 10200834072) (leaf 92369177608216)))) (.fork (.fork (leaf 10201030680) (.fork (leaf 10201096216) (leaf 112160387203096))) (.fork (leaf 116558433779736) (.fork (leaf 10201292824) (leaf 14698086424))))) (.fork (.fork (.fork (leaf 10201423896) (.fork (leaf 10201489432) (leaf 16308699160))) (.fork (leaf 136349643374616) (.fork (leaf 11274616867) (leaf 11677319203)))) (.fork (.fork (leaf 12080021539) (.fork (leaf 12214255651) (leaf 483363))) (.fork (leaf 1531939) (.fork (leaf 1597475) (leaf 13690830883)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14227767331) (.fork (leaf 745507) (leaf 1794083))) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 16107044899)))) (.fork (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 16643981347))) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056))))) (.fork (.fork (.fork (leaf 116559507521576) (.fork (leaf 14698217512) (leaf 11275165736))) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 11677491246)))) (.fork (.fork (leaf 12080144436) (.fork (leaf 12080472116) (leaf 12214362166))) (.fork (leaf 548923) (.fork (leaf 13690830907) (leaf 14227767355)))))) (.fork (.fork (.fork (.fork (leaf 14228611156) (.fork (leaf 1794107) (leaf 1990715))) (.fork (leaf 13690830915) (.fork (leaf 14227767363) (leaf 745539)))) (.fork (.fork (leaf 876611) (.fork (leaf 942147) (leaf 16643981379))) (.fork (leaf 116561923440716) (.fork (leaf 14698512460) (leaf 14227824724))))) (.fork (.fork (.fork (leaf 14698578004) (.fork (leaf 14227955796) (leaf 131955623329876))) (.fork (leaf 16309190740) (.fork (leaf 136353669906516) (leaf 1794155)))) (.fork (.fork (leaf 1990875) (.fork (leaf 16643981427) (leaf 113))) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 738254851))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1275158531) (.fork (leaf 4496384003) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 13087318147)))) (.fork (.fork (leaf 9329238147) (.fork (leaf 13087334531) (leaf 9866141827))) (.fork (leaf 10939883651) (.fork (leaf 10939949187) (leaf 13087563907))))) (.fork (.fork (.fork (leaf 1089541) (.fork (leaf 11545744547843) (leaf 20341837570051))) (.fork (leaf 20342374440963) (.fork (leaf 37935634227203) (leaf 37935634358277)))) (.fork (.fork (leaf 78582687194285503361908741) (.fork (leaf 81923079708803) (leaf 108311895646339))) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 12645390409731)))))) (.fork (.fork (.fork (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851))) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)))) (.fork (.fork (leaf 109410601984131) (.fork (leaf 91818818592899) (leaf 109412615250051))) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247))))) (.fork (.fork (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 13745036271621))) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 40133852209157)))) (.fork (.fork (leaf 40134925950981) (.fork (leaf 22541666230281) (leaf 84122371432583))) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 84122371432581))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 92919001391241) (.fork (leaf 110512261243017) (leaf 118480929112868742923075716)))) (.fork (.fork (leaf 118482109704489460334379140) (.fork (leaf 1138699) (leaf 14844279480323))) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))))) (.fork (.fork (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))) (.fork (leaf 111610833232003) (.fork (leaf 15944059559941) (leaf 24740152582149)))) (.fork (.fork (leaf 42332338626565) (.fork (leaf 42333143932933) (leaf 42334217805837))) (.fork (leaf 86321394720901) (.fork (leaf 112710479093893) (leaf 119691183116071077963448452)))))) (.fork (.fork (.fork (.fork (leaf 119691183188128672001376388) (.fork (leaf 119691183188135269272494218) (leaf 17043571204103))) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 43433863553039)))) (.fork (.fork (leaf 113809185431687) (.fork (leaf 113810124972175) (leaf 82208726765350394861289480))) (.fork (leaf 114909770817673) (.fork (leaf 28039358603267) (leaf 15944596496389))))) (.fork (.fork (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46731190509573)))) (.fork (.fork (leaf 83418980840616371656237074) (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892))) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 122108149311589196837830788))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863))) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47830836371463)))) (.fork (.fork (leaf 84023517546408279848181778) (.fork (leaf 84023517546404981246148614) (leaf 100615985504407))) (.fork (leaf 100615582834823) (.fork (leaf 100615985488007) (leaf 84626873552489231146975240))))) (.fork (.fork (.fork (leaf 84122774184073) (.fork (leaf 123318403314792081432674440) (leaf 2080612379))) (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571)))) (.fork (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 3959676955))) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979)))))) (.fork (.fork (.fork (.fork (leaf 12550643867) (.fork (leaf 14698127515) (leaf 10671579275))) (.fork (leaf 12550660251) (.fork (leaf 12550627467) (leaf 14698111115)))) (.fork (.fork (leaf 14698373275) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))) (.fork (leaf 88521223397525) (.fork (leaf 121506840682651) (leaf 103914386186389))))) (.fork (.fork (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 1302559))) (.fork (leaf 34636696870927) (.fork (leaf 88521357615255) (leaf 88521357615247)))) (.fork (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 105014032031887))) (.fork (leaf 122606218076303) (.fork (leaf 53330676293657) (leaf 106113677861009)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125736550106432867944038544) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (leaf 55528088969221) (.fork (leaf 29140078338053) (leaf 55528894341157))))) (.fork (.fork (.fork (leaf 88255274414891845003001860) (.fork (leaf 99517413531813) (leaf 99517413499013))) (.fork (leaf 126943852662114104741478532) (.fork (leaf 126945623585576176900653188) (leaf 25841275035655)))) (.fork (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (leaf 56627600613383) (.fork (leaf 56628540203047) (leaf 56628003266567)))))) (.fork (.fork (.fork (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319))) (.fork (leaf 127548389367904913555996806) (.fork (leaf 57727112241189) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 92919941079177) (.fork (leaf 128104447402121) (leaf 128104984289417))) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896))))) (.fork (.fork (.fork (leaf 90068884532267569981440010) (.fork (leaf 33538124898341) (leaf 24741897609229))) (.fork (leaf 59926403964965) (.fork (leaf 33538124849165) (leaf 90673421238059478307651596)))) (.fork (.fork (leaf 103915460059301) (.fork (leaf 130304812884139) (leaf 130304812884133))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 1433647) (leaf 34637770743847))))))) (.fork (.fork (.fork (.fork (.fork (leaf 25841409253391) (.fork (leaf 61026049810471) (leaf 34637770743823))) (.fork (leaf 34637770711055) (.fork (leaf 61026049777679) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 105015105904807) (.fork (leaf 131403384971431) (leaf 105015105872015))) (.fork (leaf 131404458746023) (.fork (leaf 129968307051481475121987726) (leaf 35737416622125))))) (.fork (.fork (.fork (leaf 35737416605737) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))) (.fork (leaf 1482805) (.fork (leaf 33538661834789) (leaf 64324987297813)))) (.fork (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337364) (leaf 103915996995733))) (.fork (leaf 99517816152213) (.fork (leaf 131781917195880447467733156) (leaf 131781917177864399489368212)))))) (.fork (.fork (.fork (.fork (leaf 1499191) (.fork (leaf 65424633258007) (leaf 65425170161703))) (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))) (.fork (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 105015642841239))) (.fork (leaf 135802505322647) (.fork (leaf 135801968320663) (leaf 132386453901671256282251430))))) (.fork (.fork (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902))) (.fork (leaf 106115288719541) (.fork (leaf 106115288719529) (leaf 106115288719513)))) (.fork (.fork (leaf 136902151184567) (.fork (leaf 106115288703145) (leaf 136902151184565))) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 35738221977629)))) (.fork (.fork (leaf 68723839311925) (.fork (leaf 106115557138605) (leaf 134200063987519584241811612))) (.fork (leaf 69823350956087) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))))) (.fork (.fork (.fork (leaf 106115691372703) (.fork (leaf 134804600693310393056346270) (leaf 4362592317))) (.fork (leaf 8657575999) (.fork (leaf 4362575921) (leaf 8657575997)))) (.fork (.fork (leaf 4362477601) (.fork (leaf 12953559225) (leaf 12953526433))) (.fork (leaf 17248559281) (.fork (leaf 1597507) (leaf 124807791796355)))))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451))) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213)))) (.fork (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 117111747322053))) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173))))) (.fork (.fork (.fork (leaf 117111478853765) (.fork (leaf 125908377247941) (leaf 117111747289221))) (.fork (leaf 125908377182341) (.fork (leaf 1630279) (leaf 47834058006599)))) (.fork (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719))) (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 56630151012359))))))) (.fork (.fork (.fork (.fork (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823))) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135)))) (.fork (.fork (leaf 127008023109831) (.fork (leaf 48933166964805) (leaf 57729259987013))) (.fork (leaf 48933166964745) (.fork (leaf 57730333745221) (leaf 48933166948361))))) (.fork (.fork (.fork (leaf 57730333745161) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576))) (.fork (leaf 110514274869385) (.fork (leaf 137826103698209809360273604) (leaf 137826103662177163849269384)))) (.fork (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))) (.fork (leaf 99740291233316286277107722) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)))))) (.fork (.fork (.fork (.fork (leaf 51132458688581) (.fork (leaf 59929625469003) (leaf 100344827939109294114947140))) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 139035177109791426989342916)))) (.fork (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 52232104534087))) (.fork (leaf 61029271330891) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358))))) (.fork (.fork (.fork (leaf 100949364644900102929432590) (.fork (leaf 122609573945487) (leaf 131405666967695))) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713815581685712470158) (leaf 1712209)))) (.fork (.fork (leaf 132505178595529) (.fork (leaf 132505178595473) (leaf 132505178579145))) (.fork (leaf 140848787191137255437123730) (.fork (leaf 1744981) (leaf 64327403610181)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48933972254741) (.fork (leaf 64327403610133) (leaf 64327672045637))) (.fork (leaf 64327672045589) (.fork (leaf 64327135043605) (leaf 102762974726248130400632852)))) (.fork (.fork (leaf 121510330785941) (.fork (leaf 134704470319253) (leaf 121510599237829))) (.fork (leaf 121510330671253) (.fork (leaf 141453323896930263275028676) (leaf 65426915254295))))) (.fork (.fork (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638))) (.fork (leaf 118211661586583) (.fork (leaf 135804653068439) (leaf 142057860602721072089546950)))) (.fork (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 53332287348809))) (.fork (leaf 66526963769429) (.fork (leaf 66526963769369) (leaf 119311441764553)))))) (.fork (.fork (.fork (.fork (leaf 136903762043081) (.fork (leaf 119311441666201) (leaf 136903762026697))) (.fork (leaf 119311307448473) (.fork (leaf 136903761928345) (leaf 67626206978075)))) (.fork (.fork (leaf 67626341195803) (.fork (leaf 138003542139035) (leaf 138003676356763))) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 143871470702081848601378972))))) (.fork (.fork (.fork (leaf 1826911) (.fork (leaf 53332690001999) (leaf 70925010329693))) (.fork (leaf 70925010280529) (.fork (leaf 106390194929471084095537232) (leaf 106389051217826615441096736)))) (.fork (.fork (leaf 106390194929471084095471648) (.fork (leaf 6913040483) (leaf 7181475939))) (.fork (leaf 7718346851) (.fork (leaf 7181492323) (leaf 7718363235))))))) (.fork (.fork (.fork (.fork (.fork (leaf 6913024067) (.fork (leaf 7718396003) (leaf 7181459523))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235)))) (.fork (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603))) (.fork (leaf 15504007363) (.fork (leaf 16309379299) (leaf 16309313731))))) (.fork (.fork (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1876069))) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264549)))) (.fork (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237))) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)))))) (.fork (.fork (.fork (.fork (leaf 134705544192197) (.fork (leaf 146289027247455171178430628) (leaf 1892455))) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482279)))) (.fork (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743))) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))))) (.fork (.fork (.fork (leaf 131407143526599) (.fork (leaf 135805190037703) (leaf 146893563953245979992965286))) (.fork (leaf 66527500755017) (.fork (leaf 66527500754985) (leaf 57731273269289)))) (.fork (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 57731139051561))) (.fork (leaf 132506789404873) (.fork (leaf 136904835915945) (leaf 132506789388489)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136904835899561) (leaf 136905372803273)) (.fork (leaf 132506789159081) (.fork (leaf 1925227) (leaf 67627415068771)))) (.fork (.fork (leaf 67627146567755) (.fork (leaf 138004481728715) (leaf 138004481728683))) (.fork (leaf 68726792429613) (.fork (leaf 59930162339885) (leaf 68726792233005))))) (.fork (.fork (.fork (leaf 132507057823917) (.fork (leaf 69826438291535) (leaf 69826438291503))) (.fork (leaf 61029808201775) (.fork (leaf 69826438094895) (leaf 110621361578709332567834670)))) (.fork (.fork (leaf 132507192107217) (.fork (leaf 132507192074417) (leaf 132507057856721))) (.fork (leaf 132507057856689) (.fork (leaf 132506789224625) (leaf 149916247450678124873580752)))))) (.fork (.fork (.fork (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005018599635)))) (.fork (.fork (leaf 138005018599603) (.fork (leaf 68727597867109) (leaf 66528306045013))) (.fork (leaf 66528306044981) (.fork (leaf 68727329300565) (leaf 112434676557187077582389332))))) (.fork (.fork (.fork (leaf 112434676557187077582389300) (.fork (leaf 112434528969722038816768052) (leaf 112434676543674628493180980))) (.fork (leaf 139104933028021) (.fork (leaf 136905641205941) (leaf 139104664461525)))) (.fork (.fork (leaf 139104664330421) (.fork (leaf 151125025727869210456785076) (leaf 151124878140404171691163828))) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 66528440279127))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528440279095) (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519461942))) (.fork (leaf 113038991888536552793096246) (.fork (leaf 140204444672183) (leaf 136905775440055)))) (.fork (.fork (leaf 140204310323415) (.fork (leaf 113643749955258445950943320) (leaf 8389615731))) (.fork (leaf 8389615723) (.fork (leaf 8389615707) (leaf 8389615675))))) (.fork (.fork (.fork (leaf 8523833459) (.fork (leaf 8523833451) (leaf 8523833403))) (.fork (leaf 8255332459) (.fork (leaf 8255332443) (leaf 8255332411)))) (.fork (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 8255135803))) (.fork (leaf 17114833147) (.fork (leaf 16980599019) (leaf 16980599003)))))) (.fork (.fork (.fork (.fork (leaf 16980598971) (.fork (leaf 16846250203) (leaf 16846250171))) (.fork (leaf 16846119099) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)))) (.fork (.fork (leaf 141304224768245) (.fork (leaf 141304224768221) (leaf 139105067245757))) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 69827243729007))))) (.fork (.fork (.fork (leaf 115457138711701987074490430) (.fork (leaf 141304358985975) (leaf 141304358985951))) (.fork (leaf 140204578889951) (.fork (leaf 140204578693311) (leaf 141304358969537)))) (.fork (.fork (leaf 141304224751809) (.fork (leaf 154751987681179281534091488) (leaf 4210947))) (.fork (leaf 4243715) (.fork (leaf 4276483) (leaf 4342019)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243717) (.fork (leaf 4210951) (leaf 4276501))) (.fork (leaf 4342041) (.fork (leaf 4325659) (leaf 4243741)))) (.fork (.fork (leaf 4292893) (.fork (leaf 4325661) (leaf 4342045))) (.fork (leaf 4260127) (.fork (leaf 4227365) (leaf 4243749))))) (.fork (.fork (.fork (leaf 4276517) (.fork (leaf 4210983) (leaf 4260135))) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987)))) (.fork (.fork (leaf 4292907) (.fork (leaf 4292909) (leaf 4309293))) (.fork (leaf 4358445) (.fork (leaf 4210995) (leaf 4325683)))))) (.fork (.fork (.fork (.fork (leaf 4276533) (.fork (leaf 4260151) (leaf 4211007))) (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4292939)))) (.fork (.fork (leaf 4292941) (.fork (leaf 4309325) (leaf 4342093))) (.fork (leaf 4260175) (.fork (leaf 4276565) (leaf 4260183))))) (.fork (.fork (.fork (leaf 4227421) (.fork (leaf 4292957) (leaf 4260191))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4227429))) (.fork (leaf 4211047) (.fork (leaf 4260199) (leaf 4227433))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260201) (.fork (leaf 4309353) (leaf 4227445))) (.fork (leaf 4243829) (.fork (leaf 4276597) (leaf 4211063)))) (.fork (.fork (leaf 4358521) (.fork (leaf 4292987) (leaf 4243837))) (.fork (leaf 4292989) (.fork (leaf 4325757) (leaf 4358525))))) (.fork (.fork (.fork (leaf 4211071) (.fork (leaf 4440451) (leaf 4505987))) (.fork (leaf 4440453) (.fork (leaf 4424077) (leaf 4424085)))) (.fork (.fork (leaf 4440475) (.fork (leaf 4489629) (leaf 4424097))) (.fork (leaf 4489633) (.fork (leaf 4440485) (leaf 4407719)))))) (.fork (.fork (.fork (.fork (leaf 4456873) (.fork (leaf 4555177) (leaf 4473267))) (.fork (leaf 4473269) (.fork (leaf 4522423) (leaf 4555191)))) (.fork (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4407743))) (.fork (leaf 4456895) (.fork (leaf 4489665) (leaf 4424133))))) (.fork (.fork (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4489675)))) (.fork (.fork (leaf 4407763) (.fork (leaf 4522451) (leaf 4424149))) (.fork (leaf 4456919) (.fork (leaf 4538839) (leaf 4424157))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440549) (.fork (leaf 4407783) (leaf 4506087))) (.fork (leaf 4424173) (.fork (leaf 4506093) (leaf 4424193)))) (.fork (.fork (leaf 1204235) (.fork (leaf 10201686040) (leaf 1335307))) (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11677319179))))) (.fork (.fork (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260))) (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 483339)))) (.fork (.fork (leaf 1531915) (.fork (leaf 1532043) (leaf 1597451))) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13690830859)))))) (.fork (.fork (.fork (.fork (leaf 13691347020) (.fork (leaf 14227767307) (leaf 745483))) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187)))) (.fork (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1925259))) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091))))) (.fork (.fork (.fork (leaf 1990667) (.fork (leaf 16643981323) (leaf 16644137080))) (.fork (leaf 1335315) (.fork (leaf 1335443) (leaf 11677319187)))) (.fork (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635))) (.fork (leaf 483347) (.fork (leaf 1532051) (leaf 1597459))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 745491))) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 1925139)))) (.fork (.fork (leaf 1925267) (.fork (leaf 16107044883) (leaf 1204339))) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 10939990040))))) (.fork (.fork (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))) (.fork (leaf 12550602776) (.fork (leaf 13087473688) (leaf 15771828248)))) (.fork (.fork (leaf 131951596797976) (.fork (leaf 11275624488) (leaf 11678277678))) (.fork (leaf 12080930868) (.fork (leaf 12215148598) (leaf 1335355)))))) (.fork (.fork (.fork (.fork (leaf 1532067) (.fork (leaf 1335363) (leaf 13691543628))) (.fork (leaf 14228414548) (.fork (leaf 1335387) (leaf 1794211)))) (.fork (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107462768))) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16644333688))))) (.fork (.fork (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176))) (.fork (leaf 13087604776) (.fork (leaf 112161460944936) (leaf 11275034664)))) (.fork (.fork (leaf 15771959336) (.fork (leaf 131952670539816) (leaf 136350717116456))) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 11677425710)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550783022) (.fork (leaf 13087653934) (leaf 112161863598126))) (.fork (leaf 116559910174766) (.fork (leaf 11677687854) (leaf 14698266670)))) (.fork (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 131953073193006))) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 136351119769646))))) (.fork (.fork (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180))) (.fork (leaf 13087703092) (.fork (leaf 112162266251316) (leaf 116560312827956)))) (.fork (.fork (leaf 12080341044) (.fork (leaf 14698315828) (leaf 15772057652))) (.fork (leaf 131953475846196) (.fork (leaf 12080537652) (leaf 16308928564)))))) (.fork (.fork (.fork (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12550848566))) (.fork (leaf 112162400469046) (.fork (leaf 116560447045686) (leaf 12214558774)))) (.fork (.fork (leaf 14698332214) (.fork (leaf 12214689846) (leaf 15772074038))) (.fork (leaf 131953610063926) (.fork (leaf 12214755382) (leaf 136351656640566))))) (.fork (.fork (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))) (.fork (leaf 13691740236) (.fork (leaf 1531995) (leaf 876603)))) (.fork (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 16107044923))) (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1532019))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296))) (.fork (leaf 13691805772) (.fork (leaf 14228676692) (leaf 1794115)))) (.fork (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 1925187))) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931))))) (.fork (.fork (.fork (leaf 16107724912) (.fork (leaf 1990723) (leaf 1597555))) (.fork (leaf 1990851) (.fork (leaf 16644595832) (leaf 13690953804)))) (.fork (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 131955086458956))) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596)))))) (.fork (.fork (.fork (.fork (leaf 15772319828) (.fork (leaf 14228021332) (leaf 876635))) (.fork (leaf 1925211) (.fork (leaf 1925339) (leaf 16107044955)))) (.fork (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747))) (.fork (leaf 1794163) (.fork (leaf 16643981403) (leaf 16644792440))))) (.fork (.fork (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763))) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512)))) (.fork (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736))) (.fork (leaf 16644989048) (.fork (leaf 192) (leaf 64))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [5, 3, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 7] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 55 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), extraU0⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), (sz.lift (by decide) (m.bitC 13 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), (sz.lift (by decide) (m.bitC 61 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 15 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 15 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 3 (by decide))), (sz.lift (by decide) (m.bitC 26 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 3 (by decide))), (sz.lift (by decide) (m.bitC 63 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed32Bank.Shared0


namespace Packed32Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x3770177203b90edc06dc816e619b809b900dc87ae03ae40d7386ae02ae405721cb80cb9025cc3170117200b90f9c079cf039c0d9c82ce406703a720d39814e064e4127201381e39c1c700c721a39051c011c870e60c3804390c1c820e000e7c3fb01fb207d90dec05ec80f661dd80dd902ec86760276403b387b603b640db21ad80ad9016cc39b019b204d90c6c046cf006c0fac83d640eb036b20b5980d6075641ab205581959c12b002b21e59072c032c869660a5802590e2c831601167e18580859002c87e603e640f330dcc05cc80e643b301b320599c3330133201990f4c074c81a661a980a99014c872603267812606264113200981f19078cc0e3036320b19018c0e8ce0d1805190c8c8246004643c33070c030c8686414300433e1c180c19020c86060206400330ff407f481fa437d017d380fa077a41bd205e819e904f4c03d03dd20ee903740d74f05740174873a419d009d218e9823a003a43ed20f680769c36d016d203690eb406b4815a61968096900b4879a039a7f03340d34829a404d038d20c69811a061a410d200681fa907d4e07a81ba905d480ea076a41b5302d40cd4826a403503d53c1d500d521aa905540154872a60ca804a90c54822a002a70f94079481ca4365016520329874a034a40a5219280929f00940f14838a40c5034520a29808a070a41852042818290414e00281fc907e481f206f24179301e40ee4837240b903393c139003921ec90764036486b260ac802c90e648332013270c640464803243e901e92074986d202d2406921d480d49f815206524129201481e490724c0c9034920a4901240e248312702240c248212400903f120f8981e206e24171203881d89e0d8805890cc48262006243d130744034486a24151005138722032240912188808890044c3e101e1207090d840584f80c2074241a12050819090484c02103c120e0903040d04e0a0802090e04830201024101300040ff883fc40fe037e3c17e007e21df106f802f8867c609f001f10f7883bc01bc70d78057880bc439e019e204f1863c023c401e21f700f71fe07701b7105b880dc075c41ae302b80cb8825c402e03ce20e71c0ce034e20a7101380e38831c6047018710438801c07ec783ec01ec437620bb003b10ed8c1b600b6219b104d800d8e1eb00eb1035886ac02ac405630e580658812c431601163e00b01f31079881cc06cc4166301980e98834c40a6032620931c02603c620e3103180d18828c602301c310618810c060c7820c000c43fa20fd007d10de8c17a007a21dd106e802e8e19d009d100e887b403b440da30d68056880b4439a019a3f02680c688234401a03ea20f5181d406d4416a203501d5106a8e0550195104a88054079441ca303280d288294404a038a3c18a008a218510428002887e460f9007910dc882e400e470ec806c88164433201322019187a403a440d221a900a91f01480e4883244092031220891802407c441e2207101b11c162006221d110688028886446091001110f0883840184786840284404221c100c110208c3020102200110ff007f0e07e01be105f080f8077841bc302f00cf08278403c03dc3f83b801b8435c20ae002e10e70c19c009c218e10470007087d8707b003b086d8416c006c21d6183580158432c209600161e1e600e61033086980298404c30e3006308118430c010c3801807e841f4207a01ba105d0c07403b420da102d00cd0f8268006843d420ea006a10d50c154005421ca106500250e18a008a1005087c803c840e430d90059080c843a401a43c0a403242092100900f108388606201a2105108088070870610021086084104000421fc183f001f0437820bc003c1f8770037040b8219c009c100e0c3d801d8206c10d60056080b070e600660813043180118200c187d003d040e821b400b41e03401d4106a0815006504128300a00f20839040c80348382900090438820c4004410c20c108000821f8107c003c0f86e002e0407021d800d8102c0c3300130201810f400740e06801a81054080a007204190302400c408220401003e03c1e000e021b0105800180874060d0005010c808240004070f00070081804340014020201870003004080208000001ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xac70a1a82fec1ff60607028383efc0bf60ed707eb8169c16820fcd0f128117c1d8a1fe902bc82d641db205fd02a28118c0c720ae3056f83a8c14e617e08846c3d240966065d022e84c36179205b305b582f2c1df5110d8a9a83efc0a320f49073e83ffc3c4a045f07628486417f605c70cdc8131c158e0607028383f5c0b4e1fe902bc82f6408720539079c8196415be0bdf02fe819140a2a0603056c82b8c1dbe05a307b2815541e36049b054d8166c09960acb076582f2c14d60feb05f5811ec1eb605bb054282bd408fa0fbd05b48134417920bf902ae819740c4515358a1a815243372060902e38464417f60f370c78450d6168e0ec705fd83c1c176e05b70c7844f560c020fe9029a86b440b8e0bc707e382fec0c0e0f0705a382a9c0bae0f370203829dc31e20fbf0b7282d040c020f49073e8789408be1fe902bc82f6415420439029c83ce40cb20649056f82f7c0bfa0a7102f8819140a2a0603076f82b8c1eca05a302aa83c6c09360a9b02cd8132c15960ecb05e583aac1fd60b1b028d83d6c0b760a850312813d41f7a0b6907898174c32c20409025245b961e920e7d0778819241fe21e25022f87fa40af20bd9032c813641db20edf02fe815141eca0639074182ce415be0ae305ef8145408460555078d8126c1536059b026582b2c1d960bcb058d82aac17d6051b07ad816ec094a0bf9027a811f40b5205d302b8818923c4b0461057a8156c1eb604db026583b2c0b9604fb055d83dec08fa1f7907de45716156605bd08d844716268a05350d688171c178e0fc705fd8181c1e0e05d707ab829dc21011345828c872e4260a164505fd82d1c2a6116458300817ec176e0b41077882d24098e0ac707638181c0a0e0f0707eb8169c0b6e18f107df8521408be0b450cbc452161cfa0ec50ff4815e417c60ed90f4c44c1635720bfb02e382edc337204c707638181c1e0e0fd702db863c41f7e12d9057a8156c1eb604db026583b2c0b9604fb055d83dec08fa0fbd0fbc8117c1d8a10808fbcc12cc2492044307e9875e60ae60ff302d9465e609660461092482bd416b60f5b056583b2c0a760b2b055d814c408fa0fe102f0815cc16b919b9826481524169206090c4846ae6168e0b0902a4472e60c0204c902ab83d5c15ae0bfb030383c1c168e0bc7058381524169204f1077882ca40c120b408a1cc39f4154e05d709cc47f660c020557056b82fec1e0e0b47055382c1c169205790d6cc1084168112d989ac8155c1eae0bfb030382f1c35a212190d2044d661cfa17e902308117c1d8a1261090c82fec0b8e1699026382b1c0c0e050707eb8169c27330fe305f187fa40af206030f4cc3a0c0bf916998300813240a920b49030482a8414e20b290ff4840841d4e05a707df8181c0a0e0fd7075b8534417c51219830082d1c154e0549055087fa61d8a0e788bf4c39f40a6a1ad102e38118417f6045f05538175c0af20e790fe483f8a29d30fcd08e4463a60bae0fd705fd8181c0aae0bb7055b853422ad305fb020382c1c17f60607078383cdc08ee0ad70a68461a61f16044b02d9813ec0996055b057a476a60bf60407058382fec0c0e0f07079b811dc15ae19888a54c3d240966055b07ad8132c1d960a6b027d82aec2852047d07de83e74173a122985e4814f40b65142987a4810640c320bc88fe4c180c1e7205fc8de4c12cc0bb604fb05c686726087a05b288e4c5d24097d1ec98300813240bae0fd705fd8181c0bf605c7026384c222e93059d07f0811f4081a1181025d465260b6611498265813ea3c930ab3078582a2c1dd912498221813d4086604db02e583dea3f13044d032682bb237130b2d023e8762608760acb025d466261cfa19f1055947a260c0204c905db811dc14ee0bfb030383c1c168e040707e384c260a920b490f6882d0232130bfb05db444260c02055707ab82b5c17f60607078382d1c178e0b070d9845fc60b6e1ab1078382c242e0115f18e38839f233e30f33059983d4c09a604730549817f239e315710838863c61cfa0ab3079982ccc1d2605930c08811ca2ae30e7d05db811dc17f60607079b83d5c38e30f3305998164c3321107185598155c17f60f370c6844ec61cfa0f3305998164c322111b1875682eb415e605dc8d58c18041e6e05b705fd83c1c0bf605c7076386cc62ba20b408998c15541e2a0bc88a98c18040992054905a48142409e20ef1059482d04178e0607020347f46176e119105fd81424168e05488ae8c13240a920b490f68c2dc42da30509059446b4609920b19024c82ca229a310910559463461e660b330749856422ea30ab302ab83d5c17f6060702eb83cdc08ee0ae3079982ccc1d2617108a28c2acc0bae0fd705fd8181c0aae0bb7055b844422b230f5302394664609a605fc88c8c1324176e0a7705fd83c1c168e0fc708084624609e20b288848c2ccc362217118785811ca36230e7d079982ccc152619118541817f222230f330f08c68442c2304f30239468461cfa0f33059983ff430230b5302fe44046165204f105a445f861e9204b3021183c8c097e0fe1030682b6c1db604cb0565829ac09f6052b025d816cc08620f8b0548811f40cba0bc88cb0c12cc0c7604fb073682f740b65126185db83edc08ee0a7705fd83fec0c0e0f0705a382a9c0bae0b2707ab83f1c254218a107f144a8608461d4105f18628617160f4b076a83efc179a15208990c2b2c08760f2c8a90c13241612054907c4817b414e21021059481144097a0be88810c3d2409660f2907b8813c41dbe0abf0249812b41fb6043b026582b2c14d604fb025d82f241f7a047d029e84d06173a05b28ea0c49041cfa046302fe8180c0af21a4182308117a24830e7d07b18118c15be05fd032282c8c097e05cd07f0814c43d02060c88c0c2b2c1db51e81876d82b2c0a551a81873e82acc16460f230d00462061fba0bc88840c3f8c36020be28b80c3b1c0a911b018231839f4156605fd02918158c08e51e0182b183c8c08e51a0182fe83e8c08e51c01878382b5a28030ab302a582d2c08e5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xecb055d83ef23af70b6902c8455ee0b560b9b02ad83cec171205f5023e814b43175147b873e8178c1dc61401026185f2a377704c9078c82a64165115bb87bc8181233770f87022382fec0a0e0bb7058b852ea39771f3b0300452ee28020f348c5dc1004098204748f9dc3c840971173b8a00842023677060107b08434a3a77040102368160408020b810d1d458ee1e0a05908d1dc100414fa16db025a82ad415ea055b07ad8132c1d960abb023e83ef40cba045d090d45b6e08020a7d054083df4233514db87a48416c08fa0f3b055d83aec09960ecb02e5829ac08b60f5b079583bd40aea063d02c6842ac1791105b832e81174243604cb03158156c20360ff502fa4466e1e9204b30d758197408ba16eb090d8132c0c56055b079d8406c2ca60ff5057a815d40cb60acb073582bec2451121b87a4812cc14d604fb09144406e1e92053107e88191416d20bc90846839ac087a0acb0c4545bae2ee60fbc8d75c5dcc08f912eb823e84cb41f7914eb82ab83d5c17f60607030b82f1c35a20f348eb5c39f415660ffd027983e4a3cd7047d07de8197408ba12288e35c1874083a056e8c35c3cf40b15106b830081384329517ab855981994222113ab8fb9850023b570f37023b82b5c08ca12c28f55c16541f0916ab87958602c0b961b728e55c2af416c618e28c55c3d941df110ab85f083f423e570401053e82e643255132b85a282dba3a5705bb05e58166a32570401053e8166417720b6e8d15c1324174a05f1079a811241dca16d08fe5c11cc2f9705fd0c69811da27970ac1022482c84168119cb85b182e5415c60f35021b8141c162d1ccb87e682a3229970601055983c840a421e0b074282d8c16f20fe502394652e16c20b4088a5c3c8c21e51e4b853b83c1c1f8d1a4b85a48152409e216d08a25c17ec080e0bfb030382d1c178e116289c5c2a9c0b4e1d2305fd8141c093205fb02e382b1c21151c8b85ac82d02291704cb05354622e085605908845c18040992054905a48142416120b2905b882d0222170fe507fc4782e0c020521079083e1224170bfb02ab4702e099604fb0b914602e1e56176302e583aec1f791bf385af815640bbd1df3873e82acc0b260e930d0047bce15660f33059984ec41d260f0b07ab843ce08e61f738303811da2ee71ee30c3146dce1d76047c89b9c3adc2be11d7382eb83f5c17f6060702ab82adc2be11a738bd9851cc1e1e1f528a39c3c7c30e705f70ae9441ce172a0b848fd9c3b2c1dd517b3829a817dc2e6513b382d9845241e7515b387ec8145423670f6502ac82ee4356704eb07758132c1d9604fb054d85c8c0aa91733873e82acc3ea61e930d688171c178e0fc705fd8181c1e0e05d707ab829dc31e20bc307e182b8a37a705570fec82fec243115d38e5c84b8a33a70fff07bf82b0c0cbd16d387ff83e3c15860fce8e69c14e4167210a28c69c181c1ead10d382b082d023ea70e7d05598104c1cde1e9307994554e166a1fd10a004454e09460fe503024594e1f7a063d0cc94494e1566055707ab85d4417f60607079b811dc16660f3307a9858423327047d093e83ef23d270601079b816dc17f60f0702fd8171c1d8e1ad10d7145c4e0c0204c905d883ec40c91151382eb83f5c17f6060705db82adc31e1121382e383f1c17f60f07079b829dc331117e387a4812cc09ca0ae509864578e09ca05548cf1c2b2c17d511e3856e817ca3dc70f2b02e583aea35c719b90dd644b8e267a143508718180231c70f5302c54438e2a6a1bac8fb1c2a6c0aa91763831582cac09960ecb053583eac330511638d68866e42a61166385cb8195c2b8912638281817f238c70f4909d1812ca30c70fe102a2814c23f470401053e816d40c5913a385ce83e74261915a385fd8181c176e0fd7095145a8e08a20b408d51c15140c6112a387f186a0417c514a3854c818441e6110a382fe83b6416811723825983e2c089605b28e91c1324154e05a705fd8141c0b8e0ac70d6882ca40a1205488c11c18041cfa0f5905ac86f0e0bfa0f3905a04770e0c560f2b02658172c09f60ebb0941811f225870ab30799855a43c220ae28861c100414fa04b502078153c0b7e0bbf0a7e4650e24860fbd055d83b2c1eb60af48921c2bd43887055b07ad8136c09960ecb02e5829ac1576046b023e8660e1e920b8902c483aa40ad20bc88941c3d240966063d021e8420e1792055d02d945c0e09660f8b0225811540b6604fb077d8132c1796062b02d582dac17121efd02c44400e0bf60407058382fec0c0e0f0702eb811dc15ae10808f7ec3d240c6205310334812a4179114fd82598146430d21c7c8fbec3d0c0a8605fc8dbec3d2409660a6b027d82f240b660f9d058986e2234fb1d890596449f6087a108c8e3ec2bd40ab60f5b026583b2c14d60b2b055d811f42b7b0fbd0cdec15143e7911bd82ad83d6c2d7b04cb0765829ac397b0b2b055d811f4217b0fbd0f9ec3d240c62163d029844cf60bf6040705fd8181c1e6e04770c78458f616d205a905e4448f6238a17dd0a1ec3d5c3972103d830382f1c35a117dd89ea844340a3214cd07f8849b426ba044507628117c08c20af507ad83b2c16560fcd029883f84097d135d87a4813241f9a04bf0e8e83ef41e7604bb055d8132c15960ecb053583dac1556051b076d83d6c1e120af505ef811840a12045f059483ca417920571058a854b409d20e9d0268810323a3b1dad0265829ac09f6121d07df850d42a61121d830083d2409920e7d02598789408be1ec90a9881424168e0f47056382ca417f60ffb028383ca40bf60ed702d382f2416820579029e82d641db205b302fe829cc08c60ea30571449b60c0205c705e382fec0c0e0b47020386eb616920ef105a0476b60956061b02ad83cec15ea047d023083a740cba045f02b8854c42a5a0b4705fd8171a265b0fdd05ee842322a5b06010264854c40a120b4707a382b1c16520bfb07fd8141c09e205fb05cb8169c16820579032c8188409b20fad076f83d940a2606248a66c18041cfa054905a383d1c098e) (ReplayFast.packedGroup 6 0x51f10b04a58609121a7298b0c2eec0c85216182f7861da7cc30ebb0f674b9860b8e0bc707e382fec0c0e0f0702eb83d5c14ee173a9a30c101c275610029c30c3ffc160a0485024a82e8a7f4304b3073d82dec68423021026583b2c092a0f15059d813ec15760b3d1450816ca634305630c35486862a1e0ab29f50c7e3c36763ca105fd83e1c0bae164f0f2584a8a794305c705db8593c3f2e12a29c50c17040bb128a182ae82ef261430b47026382fec0c0e055705db83f5c6382173a9990c18041ee20b25029283e243ad604d9026e82d0408d204a10d0f4b88635a214eb084583b940ada0b6d07a683e2415e23ec09a10c2dec60420ecb030c87d8a60430f49073d82dec09960ecb053582a6c2852133099e0c125c27be0a969ee0c132417520f109ae0c2c1c20060f07056b8c7061cfa0b430a6f4fb060c0204c907ab82b5c0c0e0f0705e382c1c1682045105944d3060c0204c9073e82acc0bae0bd7021b82fec1ff6050702fd8121c0b8e0ba7074b8155c176e0567058b82d0416520f790a008890408c6056302fe811cc1eb2110a9120c180415663f8105ea82d541fca04730f7783af42aad3f818264839f41ff20f590c11817f416ea0f4d02f482ba41dd20f35053c8168253030601026483d8c690205d705fd817ec0b8e0b6705a082ca408a204390f554d2061dc60b430a3d4e2065a0219df0b6f8178c1fc60bfb07ab83d8c09860667030385d5c08ce114e9680c18041cfa0ab302eb82f5c17f60ffb02fd8171c174e0b67074b8155c176e0b7703138159c1e2e0a9702bb868fc297e187f07b184dfc0a0a0b5907ac8608c168205fd083383e1416860f5505ca8535c08e60a8d02f98735c155a0e7489bfc132415660b5505f283f94165204730f7783af40b1604ed07a6461fe0c020e7d055983de4313e11530202811cc16b20f5902b183af4168205fd05ba83d32297f0601099f83de4313e040502288722a267f06010264819440aa20b41059482d642c3d1a3f830082b5417aa0605028283de416b2182307b1863ea27bf0bfb07fd82f5c33bf055705db850042dbf0e7d02f183f8c090614df8261817f231bf055707ab82b5c17f60607078383e1c178e0b0708afc6cec2c9d1e5f853e812cc1d8605c30d4f4717e0b820f248a2fc3d2409660bdd07ee84c322f3f05c70ab782fec0a861f0e8acfc132416aa0ee502c583af416511a9f82ef86fcc305e1037023c4627e099205d705eb82fec1ff605c705d38159c16520f7905f2818122c3f0be502824687e161a0b4c890fc3cd4164a0aa507e24607e1cfa0ab3059183c8c3f951bef8559811cc08a60b530319467be2eae13d688f7c6b441f111eef85598149c176e0be9075e811ca29df0e7d0559817f427ae114b07ab46dbe094e04170e5d83a922adf05c705e382fec0c0e05d707ab839f4261e0f4302fe461be08020b810b5747ebe2fae059d07da84c8409751daf857a8156c099604fb0b91846f22d5f061f058f82a7c395f1f2b027583bac09960ecb0535813ec157610ce8e97c19940c65152f8beb87624285d112f823e83ef41e9204b305ee83f742105142f87da8793a305f05590c55440be1cfa0b03073a45f3e0bae0fd705fd8181c176e0ab708e7c3c7433111ecf87a4812cc2e461e6a8967c5c8c08fa1723094183ef2219f17230a33811f22e9f062b0e058565a269f0b070e0087e3a2a9f05550e95811f2229f0f7908a94793e0b3a0b2c8b27c180409921bbb0a5183cc416621437059447e3e0bf6040705fd8181c0bae047709514663e23ee143905fd82edc25460fd7030383a9c311f1fe908db815e23e1f05d7098745c3e0c021cd3073e44c3e17c615b707f14543e17c61e0107f14443e241e0ab28f07c2c7c153e1ab30f954483e0aae0f5705fd8181c0bae0f37023b82f8c1fc60f330599813cc2e2111f782fd82c1c17f60f07056b850e239ef0ab302de84adc17c60fe30f7983cdc096e0bfb07fd8155c176e0b97032b84a8c3be605ad07798177230ef12b705f187bcc1e6e0bfb02ab82edc210115b7879182c8c2ead11b78300839f409b20ad90de144ade28a215130c74847ea316f0b6302c2442de1e920f3b02dd8132c17960a6b02cd8578c1791113787a4812cc1ed20a9509d982ef2386f0f2302f9450de08220b9105a0440de33c60aea8febc173430c517d782ce83b3408f913d78cfd839f23baf0401053e82ad40b6a0fdf075f8658235af0fa90e6544b5e26561f2a8e6bc2c4408d114d7855982c441dba1957023945d5e1cfa0ab302b18118c3f951557875083d3232af19cb092b83fec1f4e05670add4495e1566051705eb83cd41d160ae28fcbc18dc1e0e06468dcbc3f3408c60ee28ecbc625c1d5d1597831583cac099605cb053583aec3b860fbc8e4bc3e843e2d149789c5815e2312f0fa105e687c5e3ef615168b8bc3d240a620fd10322875ea2a2f0a7d0c2386e9c15ea0f0308f38679c08fa0abb075d83b2c0b960fab079582e240b1205450f7e4679e2d56196688f3c29ac1cd604cb0565818ac0b560f3b032d83ef4080205890540829b40aea058d0d514659e1e9205450cde818c40a620fbd02d48649a28cf0b2b055d842f220cf04c9059483e442e8d1ba7853e82ff42d561ea7058f82a7c3a751ea78813815140c62053102f08649c08fa0fbd0f9e829ac099605ab05cd85a1c08e9192787a483cec157604cb0765829ac1f560bc9033481622204f040107a48140409820f41029883f440c8a0b8902d583eac09960ecb07e582aec1f7a0b690746816422e8f04c9073e817ec0b8e0b6702ab82ca4304605fd02ca8198c1f091c4787ce82e7424351847877a817d408020a7d058f82a7c16020a8105be83df42e0e1a868b43c14b417111a878b5582e240b12186302a2855ec29161efc8b83c3d240b560bab07d58132c15960ecb05358116c09f60f9b055d811f41f7a1dfb0941811d40aea0f9d0c40477ee25d614db07de467ee0bfa11fb82ab83d5c17f6060702eb811dc280205e28c7dc3e140ca20b408fbdc3d6c3886))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2c89033082dba55730465165c82e841dee2c88965cce2e41dee24b987d08b2227173040107a482ac40b620ec902278173c56723c3905a74ace60b3a0fb50fd783cb42e46114907ed494e6171e0b45149cc118430dd31399f1c81994165d3e399b1c8ed625c7333311eec4d8e64fb2058f02fb8147c0bde333105974f0e61f9a21e902bc83f3443d2110f140489d643fd13fd98264818a40a5225d893ecc17dc0b1e05ef028f82cbc7bb320990ff48cb640af125d9854785c4c41320b47076387fa40af20bfb07838155c0b6e2758996cc180451322759079b816dc17f60f0702fd8171c1d8e1ad105a48e5640a91275997f0839f276b33359023082dba66b30bed0200816041dde132b0c37495660c3a2c889cacc2a8435b129598332811941e5d21599d2c82ca27cb305f105c983c926cb30b9302f88816274b304c907e4811a416a2050d02a64b1661cfa0b2307918d02270b304b3023e875e41f79205983008112416920b091ecc82fec150e0ee70e2f82b827b33060102fd8139c16820bc113188179c17ce0ffb0783812dc1f2e053307b682eb265330665161848a66150e249916f44b266168e20b1124cc2fec0aae3030944cc3d5c207a1bd2904cc2a9c1d4e05a705fd8181c0a0e055705db83f5c1d6e14d10bd582b8a4a3304cb076582aec5fd131198200829f41d32059905cc8d624237a368905dc8eba432553c1982598d2241e7604cb1bf483acc67d20fdd0dbe4ffa609260e7097f4c1334451137e98259813ec3bae065302d94cfa6173a0b130d3e82ef25bd30a87074382fec0a0e055709b94c7a60ad61cbc90f4c2a9c40120ea69774c17bc7b5136e982bf82c7472c13ae99674829f479d20afd19a44f3a6631233489674cf6a451d134e989058175a49d30f1d1f584e3a667820a8c9474c100414fa0fff02cc82e641f320a9f058082a0416fa0f7d02cf8b22408ca0ac305978e9a44cd217d707da82aec68e205f49334cc5c4083d3a6987f78d8a40c62053107a48178473920bc907e682a446b82130f07b7841ac0bae0fd705fd8181c0aae0ea712084f6a608020f49053e8192c237a059905cc83e64153e0b01054082df41efa2c89059783e946f920bf51b14818c40a620491027c89f240bc239c918e082d0c09860bc905ab83d5c1f9a0a9107fd8181c1ede0f67023383d8c16f210730a774d8a60c56052b0795891c42e9e04cb05658172c08b60f9b075d815d408fa0fbd057a8711c08e937c98e9d83fba4f930fcd1ae084c3c0bae0fd705fd8181c0aae0ea717244e7261e9204b30535839ac16d62609026582b2c17960b6902f583cec0856041b077d811f47e9205b30bf182dcc1df13f498259810f41616060b0b1d4ed260a360acb02bd4cd26171606350a0082edc08ee0bfb030382a9c080e0f5718e08b9267492106b0f8b82cba7493241102bc8623c3fd2170f07b782bbc09de051507b28812260930b1d1d58481260aaa154f078d83a6c0b3604cb02e582f2c14d60f2b02dd856f26b1304451d4483b141dde16ae98c4c100414fa04b5055a876ba6d1304eb0b5e83baa75130fff024f4aa260af211b7073c48a2614d604fb09674b2260c3e30889a44c11f41f7a0b9d07ce8517a61130401053e8a424096a0ab507ef816fc15ea055b0265813ec2e4627f09a84c11f41f7a043d17044a4261dde25709884c10b422bd210982168637c63812e09831e8718a6c1338a103004982614d60b6b026582f2c1e760efb0b9183ef268131bef02fe49026154e15a307534a0261e6e0ab71004c2fec0c0e0bb707eb886824fe30401053e812d4156a0fdf0ca14f7c608020f49157882ac41d62048f05a783a241d9a0fab076582cac6ee218629578c187c1dee34f1021f812fc3b2d34f1877789dc461e20ecd1db84c3c60b9a16ab0c314fdc60b66050b0de44ddc61f42048e93b8c3e84165d3b71824782ebc42e133718200829f417320f99078283dba4ae30a7d0f8b813f42e053171824e8b2c242e3046f053782bdc1d5e26718c318e9c60c560f2b02658172c14d604fb1f304d1c61d9631609238c18ac1e5604cb02e5829ac09f60ebb08974dec617422c3093d8c1874165d3bb185f68107463620f4b0a0082bfc08ee155303038101c20d531b19e5882bfc7d63333110588c4c417aa38b09d58c2b5c287a0f070583841aa7963059f1658cccc452c134b1824e8a582496312530af84e2c615aa1ad10a758484a41630b47076382fec1e0e055705db816dc331133318835817ec080e0b0705fd8181c1e0e05d70ed54c4c62fe205490584844243d1219889318c18041d8205c10224814941e120fc49618c2fb40c3a05f710184e0c615a60f0902d24c0c63efa0e7c9018c187c7fa30e7d18888b4441e86054302fe8155c16ae0f57026b82b5c17f60ffb03038141c1e0e0b47021383b9c0c2e0f37073b8129c1ece0f7705e38119c08ee0ae705838107c165e1ad10a1e8b14452a20b6505aa868ac178a054507b78783c4d22051505774a5461e6a061519288151416de0401053e82e64236604ee9928c2e4c0be2121f02994b14609920ab313c883cd4172a0595023982ca415ba04f11d4849e460c020b550a6582d041d820449026482acc79220509078482de416520ab9020a862dc08e52691878486dba7523060109e5811a265230f5d0749870da792304c905598dc4416aa0b9502ca811cc16520e9302518478a6e2304c9055983cd417ca0fe50594872ac08e52d1194f083fbc3fae0b2b0fd984b5a62230ac30ed48c8441eae12530303816bc178e3be09908c484c5822341102d74b04635a233e09a08c9784165d24118300839f41cf20579031c810e421452fe1879982ccc0b0612629df0c6b4420d61bd299f0c41ac211617f105a386424239d25e1883586b4428e529e187e684c3c72c2110f0be7816ba6dc30af502fa83c0c0ae92ae185518180409920fcd0bcf84c3c6ec2388109a782c440a220b290b518d3026ec30fcd1c4082c440a22298099b0c10b431be3ea09eb0c12cc08fa0fbd05ce8672272c3) (ReplayFast.packedGroup 6 0xfa512264fbb6176e047705fd8181c154e040707ab893d245db210919b083b541faa0635059a8500433760477053b8181c1e0e040707e38c42256db0a9f058f8d5b46d5a064b17564d5b61f4a3ead1a268cc3408020f49053e8166417320f99054083fbc4dea3a711a868107c163a138b1d588512c6382054507f08aa24292e24f5073c810c409de170f07b78e72415220f65057782f240a2a065d0aa74fab617ea32ac9756c725c165d36ad9c7a82ffc38d624b902b74cab61f4a284d1a268151414fa2c4d077e8100414fa059905cc81164661a2ee9076982e84459a0f8318e08130c1686055705ab83d5c09ae0ad705fd83fec0c0e0507078382d1c084e0ee702eb814dc0b2e0f7705e382b9c160e1ad11f6688f3409de0f65197a8124c6dea041e91e6c3f34729a05e30cf78168c1ec605e519b88185429d53ecd87f58106c09960acb079d839ec15f63d4c9166c3f345a9a134f17ba84c3c0af20e7902eb82fec0aae24f50b8789a324e9b04b307ff817e415f20f7303114f53679ea043296a6c3f34261e34e90cc74e5361566181f027183cf46c9a048b17104d936099231a10acf83e541d2a0b2907e28cc82589b05ed12264d1360c96330c9226c107471ea31f49426c2e2c28020bb7023b82fec0c0e0aa7020383d5c20d631c10c47893d41cf2057905ec819642e1e05451b46817b47761368d99a489a3608020a7d07cc8116416fa04ef057783dbc0a2a0f6502aa8b7e4093604cb056583fac17d6394505824ac3671ea0fbe9986c3ffc1d32049f1c7a8167a6a1b0401053e816641f320ef70580811b40b3a047d079d812ec0b7604cb056582f2c14d60bdb055582fac0b361fa314fa8e7d467ea0f49159c854bc15523fe899fac3d240a8a0555089b82f2417c20af89cfac2c4c2a5d29f587d08c3c263eb0bed1dd882bfc756231c09b7ac2c7461e926f585d0874ea75eb0e7b128c82dea65eb04251da4810ca79eb385907e94b3d61d3205191c7a493d61e8a24109c7ac3d2c17de20f4987ac692c099120f5878f83dd47ae92f7585538482c4811277587ed810ec09960acb025d88a227aeb0601026482acc504a3e9502f68b754516a0bb107d8811c40c5205290297819040a820429056781874151e0665164c8c8d42e26044907a882f5445320ae10561892c43ae61cf7079b812dc17f60ffb022b83c5c172e05771e5a8ca4408e61e49057183c34091a0eac9e5ac39f42cc60a750fc48100c15c528b59f9a819944f6120b5830e82aba7e6b05ef074f8147c426a05f7149a83d7c173e0b5f032f818741e5e37b11e124a4d615862e3913d8484d6746a0ff7028782c3c08c22c309d1ac9f546faa2834991ac2edc08ee0bfb030383cdc1eae30310e784a0d60c3a0baf0237812bc08c23fd09beac187414dd27d5853e83bf408c20eef053e813f465312dd58222814d409aa05d5021a82b141d8a04c502e2829f41dfa3555030f818740a3e0eef02c783a7c16de0461058f817bc165e05f7020f873c459320f371b2c82fec09ce0fe705e28f6526aab0f8307a18163c0c3a051f030f83a7c0bee303102ab82d5c09ae0bfb07fd8141c1e4e0ee7020b82b9c0bde3995059783bbc083e1cb91b048f964178a0b6f0f2f8f6561ede04ef1c18856cc15dd399585d0811840cbe143d07974fa56624a27e505d0882540a6a043507628137c0abe0f9f05fb83e3c0cbe0fa11a1283cba412b0ab3118a82ecc09fe04df0561811941f4233a4918ac17bc0a3e221505618c0c433a616d305fb83d5c0c0e0bc707d08a5641e5e049d0d68872e2442b2c1507d08a562582b281507c78197c69622770940ac9dc4091237e51a588183c49d137e5949282b3a4fcb040107a48fd9409620ab1075883b240b9204f7022783b3c0b9e042f03178133c171e0ac3023283b1462e2048f0544816ac099604fb0b918147472c20fcd1ef84fd96153e0ef71f32815941fee064f059f83cfc0c7e0b9f0561811941d8a0bcd18b889564095d3e6587a882f344ab2358914ac8ec946f4a05af032f82dfc1cfe0acf0307814fc09fe19d31ac2899c408fd37a585b782b0c674a061f1d524ce961cfa0ab302098184c1f660f0f0297839bc0c66049d079b87a4c17f605fb08354ea96654a05f71b924ca960c0204c905d8811c40c520bcf021482a3c093a1cf7133883f341e9d372582f7899a4165d3b25854e83bfc0bfe055f07d782b0c6dd20fcd1338829fa524b049d1fec4c4960b720b1f077783bdc1d1e061f054f81184179a0b450e574f09652c2143d18184d096093a18730e5c8c0c2504b0e9f1a6283e0c15860eef053e83bf408020b81020081604163e054505b782fb40c3e0401053e816641732046107dc813ac1dd604cb0765813ec2e460bcd18f44d3165a8a0445076283d2417da0eef1da282b24171e0bcd149c4ed160802058105e682dbc08c216ae96a2c8ee40bda051f14a24e51609a20af894a2c2f340bde058f02fb8d1141dee0f49192283b244a713245877782dbc08c2132b0b574d11608ca24e9177c4e1160b3a0fb5020682b6c1db604cb0565813ec097617230beb4ce16080223f9053e4f6160ab61c0b0a544d6160c020e7d055983f3443d22809098788c140bae0bd7027082fec1ff61fe902bc8155c176e0a97059b813640c420fc1076c817f458b205830df78732c15e61d2e9182c180409920fcd10f48a0245cc2130f15708c284269e05d705eb841ac16820bfb07fd87fa40af20aa102ab82edc0b0e0547078b82a5c166e11b70817847bc58b20bf11ee086b5a47f304b5055a82bd25bf304b307ff817ac0c360fbb0c55810941ce60622977cc187c153e27710597810041e920a7d025982acc67720f81055883ac40b620ac907648173c09020a89159c816ac1f56046b05a78132c1d9605cb07e58116c09f60b2b055d8136c2e463d61023e83ef42e2e0e9d05ce83b841f9a130f02d98175c17e60bdd05fd82edc08e60f231c7482ed46dc133b9877b8c2224773061f05e6829f41dfa0401189c83fb40a3e0b81155c810040b02)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xa7d07ff811041d32059905cc83e641dee05f702c7817bc17de051f058f83c7c093e0b7d07be8d6f416de0ec51d1e4d6f60b723ebd02308c4f4088a368905dc4faf67e7a0b4502e682b3425ae313d027582bac098a04cb056583dbc727a0beb023d82b444e993f3d85a281734159a05d105e88c4f4098a0f6f1c9e8132c0bd60fbb13a64e4f61fd60a7b1c304c4f60802044102fb8163c17de051f1d1ec2f34587a0b6f09958118462312c3d828f8100414fa25ed025a82ad41d6a05b502df82efc1e020e8102be8ac345bda048907d28192c083a3cdd136e83e0c638204f51ec28c124157d26dd960e812fc45da2cdd11f682afa79bb0ba108614b37629523c1919c282e8478ba3af513ba8d4241e7604cb02ed813ec5cba255d025983acc67d2063d0dbe49576096605b3021e83e341d220ed1085b4b97609663a5d05898fdc274bb04b305e982cb4081613409e2ec12cc29d2346118508b98435a20545114e8b5345eea130f076f815e41cf205d7024983d9417f60557127a85c3c15be0bdf1fd08145417a605550aa78154c1e360b9d0ca448a760c0204c9073e83f5428020b4b05db83edc08ee3eed093082fec1ff6060705a08109c154e05d705c38129c0b2e0f5702bc839e41f820421076c85c3c1d7211ef0bab86e5c1706050910ac4b0761e923bed0beb854bc567238450249812ec09520e71056582aaa77db0abf0e9d82e8447db0b1d0aa9848f25bdb20b5125c82aba4bdb2b6d02f6810746d5a) (ReplayFast.packedGroup 1 0x1abe8107472f9357d9d448b3d40b3d397d90be8192c0caa330c90bec3bbc0c3e0519074783a7c0802))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 17 ||| neg 22 ||| pos 28 ||| neg 32 ||| neg 36 ||| neg 48 ||| neg 96 ||| neg 103 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 17 ||| neg 22 ||| pos 28 ||| neg 32 ||| neg 36 ||| neg 48 ||| neg 96 ||| neg 103 ||| neg 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 17 ||| neg 22 ||| pos 28 ||| neg 32 ||| neg 36 ||| neg 48 ||| neg 96 ||| neg 103 ||| neg 107)) (b8 : f 8 = true) (b17 : f 17 = true) (b22 : f 22 = true) (b28 : f 28 = false) (b32 : f 32 = true) (b36 : f 36 = true) (b48 : f 48 = true) (b96 : f 96 = true) (b103 : f 103 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 35, 45, 56, 65, 73, 97, 193, 207, 215] := by
    by_contra hno
    have : (neg 8 ||| neg 17 ||| neg 22 ||| pos 28 ||| neg 32 ||| neg 36 ||| neg 48 ||| neg 96 ||| neg 103 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 35 ||| 2 ^ 45 ||| 2 ^ 56 ||| 2 ^ 65 ||| 2 ^ 73 ||| 2 ^ 97 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 215).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h35 : (2 ^ 35 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h56 : (2 ^ 56 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h73 : (2 ^ 73 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h35, h45, h56, h65, h73, h97, h193, h207, h215]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 35/2=17 by decide, show 35%2=1 by decide] at ek; simp [b17] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 56/2=28 by decide, show 56%2=0 by decide] at ek; simp [b28] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b17 : CertH5.Sinz.extAssign p w 17 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (17 : Nat) = CertH5.slot 16 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (16, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 16 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b28 : CertH5.Sinz.extAssign p w 28 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (28 : Nat) = CertH5.slot 27 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (27, true, false) (by decide)).mp ⟨i, (coord (q i) 27 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  exact Packed32Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b17 b22 b28 b32 b36 b48 b96 b103 b107


namespace Packed32Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xddc03fe82ee437f817fa03fd877f037f40bfa19fc09fd00fee1efc0efd01dc81bf06bf415fb017e0e7e833f43b7009fa18fde0db805b9047e866e003f4137300dc0f5c87df41ef80efa1b7dc16f806fa0eb90ebe035c835f61ab8057d0cbe825f02ae7c02f83cfa0e7d033e0d3e80ae60a7c027d0e3e872e031f41973811f012e430fa087c007d0fdec31701f7a07bd0dde05de80ef7876f036f4117200b81f3902dec1e70337a09bd00de039c87af7075e035e86af41578057a1cbd832f012f4367218bc08bdf802f07cf41e7a073c1b3d059cc1678067a1d3d069e029e80ce70c9e049e804f43c781c7a063d868f028f4047a1c3c0c3d021ef0c1e041e874e400783fba0fdd81f706f741a7205380bdd01eee193809390eee804e037740bbb0f1c071c818e433b813bbe01dc1edd076e81b706b7415bb016e0e6e8337409b831ba08ddc01b83eba0f5d03ae0dae82d7605d819d904ec80d707577807607b641db206d81ad906aec15b00aba02d90cae04ae805770e6c0f2e839740cb809b21a5d86360236401b20a5c025dfc3eb038ba0f59062e022e81d66185c1b5905ac80d60756410bb801707e741ab20f9c05590cacc0f38373a0b9d01ce0ece825678056036740b3a06581a590ccec133814b2025900ce0f4e83a77034e0d4e871641538053a1c9d832701274313a0c58089df004e0f8e83c740e38363a045982c706164063a1d1c0d1d028ee191c091d008e8787021641c3b030e0d0e828741f300f33c0438383a1b9905cc01cc876660d9805990ccc8266006643d3383a601a6435320a9802990e4cc193009321899044c060efc0130083a181d040e000e87c660f1807190d8c82c600c643fdb83fb01fb43a320d1805190df6c17d807da1919048c008c87867877b037b40bda19ec09ed00f6c1c303dda061907760d0c8286703760d7682bb405d839da0ced808607064183204ec0419f0c0c040c863b400303fd20fe981fa06fa417d203e81de90476e0de805e90076867a027a43edb07b600f481db436d83dd3c1dd016da06e90d74057480ba6036c1ce90674813a063a411d3803a07da43ada0f6807690db4c16d006d20d6d0eb406b4ff02b402b6865a412d002d2196d879a039a40cd2096c1a690534e016c1e6d0736819b069b404d305360e34831a404d808d21869e086800690e36831b011b430db0fd407d481ea410d83752006dc3f581f5a07ad0dd605d680eb61dac0dad02d682ea00ea7c3b501b5205a90cd60cd4826b609a801ad0f56806a03ab43d5383aa01aa40d5a1aa81aad0556c0558155202a90e560656f02560e54832a40950315208a9802a07ca41e5207281b290594e03281d290c56822b034a4015b02940c9487cb41e581253f0094039686cb416583c520e2980cb074b41a5a052c06290d14e0a28192d0496804b078b41c5b03160114868b41458045a1c2de1c280c2d0614810a060a4085b0414001487f241f900f92182dc3790179203c90ee406e48172619c809c90416800b00727c3f983d920ec907e6036481f361ac81bcd05e682b200b24079b873207734199204c818c90464c01901b9a1f4907a403a4f02e60da4867341398039a0b4980d2075241a9205481ecd0ca4e09480ecd0366805206b343c930724056680b343998199bf86920292404921c480c490266c3198119a04490c24006687d3707a603a6821243698169a034d8753035340a9a194c094d00a6f0f26072681934349800921f8983e201e2437120b8803890ec4e0d8805890526866202624049b00c40e2687a2418981d13e0688044d0c268213001343f1b0d44054483e340f1805121b8dc17183912038d0ec60644836360488058d0c448222066378263006343d1a0e8c00890346c35183e120f090546038480a370e460d8482c241918091a188d82230023406121d080d09f8142064243e1a0f0c070d0d86c1618061a090900840f048382703040d04828243a1804120d0d814306434121a1c080c090204f04040004804343fe01fe207f18783038340c1a1bf01a0d0506e0bf003f10ef88083070341be306060206817c41018001be19f01ff504f883fd007c40feb0f78077881bc437e817ea03f5c3be81bea05f50d780cfa82bc602f009f50e78807d033c7813c07bd41dea06f41af5057ac05e839ea18f1067a027a863d7047a0478803c401e83ee20f7181dc07dd41eea07741b75ff05ba01ba875d436e01aea0575865d02dc412ea01741e75073ae06741a75053a809d071d418eb023a0eb8861d410e800ea1fb5e0fb4097103da86ed02ed402e30f380738819c4076834e21db5c1b680b6a19b505380138871c60c7004710c38821c001c7c3f601f6207b104da00da86ec61eb40bb101d8876c036c40b63866c026c403621eb00eb10358c35601d6a06b50d5a055af015a0e5a82ac41968056204b5862d072c4116a00b40cb10258e1f340f350c58822c002c40e6b0f980d9a83cc41668066bf03980d98874d416601a6a0331814d074c41a62193409350298e013419310f1a824c004c43c6307180318838d434600c6a1a35e0a3402350518870d008c43863061a021a830c43068106a0035c3fa81faa07d502180c1886f560bd403d50418800c07f47c1fa00fa21bd10eea06ea82f4603d01dd102ea8675027541ba38174007543daa0ed419d104e8c03a00daa1ad50f680768f056a016a873540da035a20ad180b40335409aa1cd00cd10c6ae04d008d5006a863407d541eab03aa0daa82d5406a83aabf83550155411a200d0195504aac3ea01ea201550f2a072a819570d2a052a81d4436a004aa1c5583150115430aa0854005505a8f0fca07ca81e543728172a039587650365406a21d5005950ccae099401950f4a83a501a54352b06a8054a80a543928192be049405510ca8862502254012b0f8a04a8805443ca01ca20f15c0ca034a207150528012886c561c500c510228861402c578214001443f220f9007910dc8c1720072203150e8a068a814570c8a048a876441b200b2219918045078541c2a09900191f87a4018541d2206901a910d0ac152005221c9106480248828570c48044880854382801221f11830501054302a081400150ff2f07f203f283c440e2036220b1186f900c4417ca03e41de506f2e05e419e504f28079074443dcb0688077281b940a2035cbe19100ae5017287390339409cb0c7204728039412203eca0111c1ec83c2207650db2070882d96061003650eb283590159786840284432ca096402110e08c18200822181104080008805970ff00f3283f840fc037c20e6582f800f840cca1a640a65fe02641de10e3283780178433c3063202328619410c800ca1fa5c1f4813c201e10f70077081e961ba40ba501d281b80769435c3c15c005c20da502d20cd2826961ce00ce1027080690638411c387a903a940d4a1aa400e10552c05483ec21ca507b003b0f832906d8416c203601d610252c1ac00ac2196104b000b0862970452005287c941e480e4a1b2582c900c943a4a1e600e61e0d240661029286490698414c301300e30831841248024a1e25c1c480c4a1a250512011287096046018610612810906097e082400250fe286e802e8407430ed006d083f140b40334209a1c03403d4207c50de2075082f1603c406a10ee2837106a841543c05400b8a1ca106500ce28128609c401c50c5087b1022841d8b81b106b14158a00a01f210390c3640164202c50e620662f80c807484098a18c408c50062c1a400a4219210fa207a281d1704900090878843688168a03458751035140a8a19440e21e06201a210510808807084128b061000a281084304010420021c3c883f820e4507e003e0819161bc01a4505e0829100917f01e00e22831140888308a08458011077041b821f840f8503c2e05c019c104e0807007b041d830dc205c280e140d8035821d85e0d8405850cc28261006143d0b0560016087304198009820e85c3180118200c10fa007a081a1607401b4105a080d006a17c0a80128201410f200720819061a400a41054280a100904388387210310408820c8404850c42c3080110a00850f820420f00200fc083c141f000f02070586c102c1437020b8003810182e1d040d050ec0814106414120b00820f02838140c08340bf050206c0808143808180a04058201000140b0219801ff907fce07f8098100c086fe07a041d03034005fc80fe43bf01bf205f9e19f809f900fc87be03be40df30d40054086be4050039020af9c190005f204810c400440873e60cf804f90c7c823e003e7c3ef01ef2077900400dbc87c060f000b79038086c002c04060380de075e41af21d0005790680c32f012f2017902800f3cf073c033c869e414f032020279871e0240418f2047818790f00e087800790d00808007ee4380307dc03dc8100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ed90b7e4cda644d20a2d0baf4f5a63d661d5b053d8253472d31fdd05b94a5a678d2175e98b4c300410920c170b0b853ec3df608fb0b438521c6e5122698b748f1a612ba0a910b5e881a42919386984ae85af4111a2069989085f6a7f53159b17d4c2dcc6f531ecb053d49ea61366178b062587fb267530ac30b7a822cc5b53179b1ad4c5f2c28f525a98fa6823342fd929a984d685af4435308db0ae585f6a5d5317150faa4daa63b3626a98ae58236a75530bcb0fed4aaa6137a358904d948aa6180208490e4b85a5c3d2e14fb0f7d82fec3e0e16fb0ac38dca61712178919288310256530a1d171889f246f922a2916c44d4a629f61c969294c300439ce16e704f3853ec3df60bfb0f838261c3bf639d09514c26cc69a230290e8e8ce443c7d34298a84879d41712204105064c0a6292e3bd105fd854245f0137c98f50887224f931d551e2885a1c130e15870a7d87bec17f60c17058b85b9c3d2e293090e4c300413663d890a9082c842e421d210e8e878742dd21e3f046f8acc44e9228c98e7385b9c29f61efb058b85a5c672127498424826cc47120b170b8b8525c29f60afb05fd85a1c3f0e0b670ef38725c2b2e0a870ac4875c42c5227890af98294c5f123f890f1e8e1263ed217ed0aca85eb43e153f898e518dc825f1309bd18488ae224f130b15049e87da2571317e305ca89e82471321f104de4f6267d122d898f0e8237a6b1316b30559820cc146615f3062985bf27d1332f1058285a14130a0c5505d7878bc2dd2288912448d8c269130b350b7e492267be236f117f84a22618020849058b85c5c292e14fb057d82fec11f616870ee382e1c104e0a87062082304398217710ac4874243c120a1f0fc2858a418b2174504d4823bc39ba1e190baf820e4152214eb0f188ffc617961d2a97f8c26f4136616b305598294c3ca623f19208857ca7be309bd0e4b85a5c29f61efb058b85b9c43e316b305598794c5e2136f184d98739c29f60b1719c84cbc6180209b312b88739c2dce09e70a7d87bec17f60967058b85a5c3bf60c41056085dc43a3a1e3f16c882acc7162289092b8c300466620c41057087304158217710f17872143a3a16e90f1f8acc460e21c970a7d82c5c48a228310bf14c1c6137a09b31420828b42ebe20b10e518de0448a20b170b8b87c5c292e14fb057d87bec17f6168704a38779c2ace1fe70e5382a1c7aa215890b7e855d4716220d10af94e2c613660a530e85855b2416309bd04d985f8c40a208e30bb18a8c256633f9104d94ccc611f616fb0a7d87bec182e0b170b4b8a4c63a3a1e3f1228881442fc52e318e658d8c63a3a1e3e9318c7d842dc20c409518c5c5c2be616fd057d8754c2bce1f029218c53ec2d0e3c509418c26f42d660ab30f29898425fa3166d04b68242c13b93bd1860082c5c292e14fb05fd823ec2d0e0a871ce8c9944188129d184ca8c7463fca0ac890e8c300410920b890bc4878243ae217711968c58a4188209871668c7bec2df534d18e4b89c4429f61e090f8382e2241a3084904de878243a1216890b148f5442dfa09331ca84f546137a1e030ab6879747c41395184de85bf428c615430572827643a2a1f549328c2124171217891928c25c444a31e090b144f14610921ee90af4858a248a309bd0b5982acc3c062f109028ce44413653f91860b8585c29f61efb0e4b87c5c672316b305598294c51212d9184d98739c2dce14fb0f7d8305c162e16970bf185acc15660a5318884aa4613660c170b0b853ec3df61ce70e4b87c5c742128918419857ca612315a30b7e8fc46146615429788c28cc2df937118ed185bf24e2308490e4b87a5c29f60bfb0f838561c702135118eb8858a24a230b5d0e5e4e446156621111888c5e2c2be5211184de85acc15660c531308c210c2df93a118b598a846442232118f05857ca442309bd0b5982acc3c0624118fe985bf2702316290eb885e2260231f890f598728c2f46175f05488723414b6165b0f658572c2b560a7b0a9585f6c16e60a310aa582d442d7a36e18bae82b224dc3168704c3853ec3df60c170b738de04142534e18f598736c14f608ed1870c2f7416e520e18aa185bf27ec31c97054b85a5c3d2e14fb057d87bec17f61f070ea38305c108e16e70ac38f9844cc20a129f30c728c49420c131330c252c39961f950f1f830b468c13c618ae58236c2b59346184248542417121e89050e87ac4774216290f6889e863c7a1f689dd0c7e243d661e290ab8875c411de08df0ac982eb43eb608db0f658572c2b560a7b0bed82b24157a16bd061e8f2862aba0b729650c7b2c17b534a185d185bf24943372104de85d8c2dfa15030a5c8bc8612c21e2e9b90c26f439c6176305d785bf43e0a1da30baf820b415221e31131087232624315cb0b2d484863d96092a9f10c2a44111a36218f18898862cb63a218ae5854aa544317630b7e4c886137a09b30ed185e8c61013421860082124392e1e970a7d82fec120e15870a98874c43e42354095e0c3004122e314105fd87c843a0e153092e0c300410920c170b0b8245c29f61efb05fd823ec2d0e14870e8389d0245830c0104248725c2d2e1e970a7d87bec17f609070f8385bec2b0e27418a98874c4188216c104c887a243cd216289aa0c53443d1214a90b144a506179a1d4c98a0c2124182e1617048b853ec3df60bfb0b438521c3a0e1e890a98874c4295214d10b144a10614263781060948106390e15fb05d34be06150e0b889bc0c5d8c137a09b30b7e8568c470308e30af94f60611c62d818bd1857ca6b031e330559496063bca0c590bfc4a606137a09b30fb18538c2dfa15a30af949a062aca1e190e3c4aa06137a17c304e185bf2790309bd04d98284c18260ba30fd18c2062dfa208185b1857ca7e0308010fc4878bc165e29009d80c3004137a0a990b4c8e0027a030bfb04f34b40610021f89054f85e7c520314810564884063b963e0185e582eaa5c0309b30fa58532c2be53a018600826f4297208b9054c85a6429b21cd91c00c5bf41882300184f382fec3bf5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x179b0f6582f2c2f9615ab0fed87aac2d7a270d8fc482a243912152905d482b227a1b1f890f59820f43fba390d856487d7416e5310d847d85bec3bf614fb0f7d82fec182e169704f38b80446e93c0d8f598552c3a96169505b98a03614f6097b0f65820ac12561cab0fd58efd6151221f50e444cfd611f616fb0efd853ec3df60bfb060b85a5c13ce284090fac7e242c621e310ed4824a415913af58f5985ba46fd22674917ac2f0c3d8616fc967ac279c2df934f58fc487acc2b560a7b056482dcc3aba0a9314d44ddd6435209ac93bac5bec18813b7585a88add629220ac899bac7f745bc923758b168a1027aeb1eb316da87d7412560b2b0f6585f2c14f6149b05b98d9d613160994933ac7bd42b360b9b0f6582f2c2b561d2b0fed85af470eb0abd143ac52145b6930758acd82e6c7f6b1ecb05e5856ac4f6b1d2b0fed8aed62d7a33b596da82af2476b1dfb1e808e6d25b6b1f890b188dad43c6139b5847d85bec29f61efb058b85a5c5fe136b58fd4874a415913ab594828d2d4656b16e7195c8f2d63df609871e284d2d6414a36e50b748cc542de232551c9a82c14130a1e2f04b087bd417360bcb0e95828b43c620a910baf4e4d63f120849051685d7c53aa0abd05ed85f6c3fb61ecb0ae582f2c2b56166b0f958786c2cb60b9b0e8487bd4143e09610f04878bc2c521e290564871c417ca31950a34879742fa2148c94eac81543d9615ab053d8cb543c7e2ca510e84eb5629f62ad5858b82aca65ab0c010fc482124137a1eb31a42878bc62d221d10f0487c1c110e1c870b14853ec15f615fb0f14823ec3fce1f4705648310429720c3d054c8566416e616fd0ef985d8c28c617e2992ac30042d0e09870a7d87bec3e0e16fb142ac5e242ee20c40902ac5cac2c36159b05ed87bd42d7a09610f2e85d743c5e1c7110e88c6543e0e29958a7d85a1a632b0c010424887443c121f0704438721c2c5214fb057d857ec3ae208fb0ab387d1c188214b90b0c877043d32156d04778559429261544998ac3004137a0b890f838221c290e1c871652853ec15f61efb0afd878fc11f61fe70b0b87d1c18820a2d1a42878bc130a28990a5c82a642b3216fd0a4285d8c39b217e305d78518c3be630109ef2c26143c5d2de58fc487acc2eba0b5d14f2c2b2416e61fab0415825ea5dcb09910b144db965d4a1e3f0b7487e24137a1fff1a42878bc130a3c990a7d85a1c7d7214870e4387bec2bf616170fa38a264297208590a6c82b643db2161905d78287c2dfa1f050ef28540c133217e304778718c2aca09950b8d87c6c11361c9b0f658572c1796082b0ad587fac2bd616bb05cd830ec2ff21ef50b5e82af43f5217d10564871e43eba175d04d14fa9616ba0b729752cb29417123eb9050485a1c4e2214fb058b8bfc2594b1f070543853ec17f61c970a4b8bfc2414b0c0104748755478a2168704c38561c29f61efb05fd87c1c3a8e0c17058b85bec3d2e2ff10f1f89514584a0c409312c3004137a2899055087b6469120c0c9612c30043f1209bd1a42878bc513214b9042c8528429b20ad90f6c858643b120baf050f85bf43d621f710f82877942a0608ef0bf18559438c609950b8d87c6c11361c9b0f658572c1796082b0a5587fac2a361e1b05cd830ec2ff215450b7a82af43f5216930e998d3843fe21fc492a2c7e24137a17710ec485bc4690a1e2f144c852e410b216190f4c8566411de16fd0a428559439b20a430b6c82ebc2fc60a1f0ef28728c132a171b0f8d8226c39361ecb0ae582f2c1056151b0f95857ac3c360b9b061d87f1438f216f50b5e874a43a662c858e3885512690b09610f7a8566c1736179b0f6582f2c2f960a7b0fed851ec2d7a3279055e48c16125a1735060687bb44a0b09b30e9e8bf42520b2c050eaa8f1442d0e09870ac3853ec3df60bfb060b85b9c3d2e28409602c5ba465722cf91002853ec3e0e21d09002c300411f61c97062085dc42f1214870e4382a1c3df615fb05fd8585c3e8e149717f8878fc4df21e2f0e428fee24df309bd04c28a26429720c130acc8ae6259f33ab90a7d85a1c392e3eb90a4382a1c3df60bfb0b0b8525c5fe21e3f1eac87bd42b360b9b0bcd87b2c179617cb053d87f6c28f616bd055e8c9e43c5e2a7984c28a10264f31eb319d482b0c3e6634798bf9891e639160b729c3cc26f4141a160d04ba8d2227f731eb304b08cea43dea1d9b05cd8572c17961edb0e9587f6c3c6216bd054885244437317f3046e4fae610920b890bc4828246a213ab98f8385424171132b986008212439ce16e704f3853ec3df60bfb0f838261c3bf60b890bc4875c42ee2162905048310246732ee90f7a87a8466d23139111c85ba47ab131398eaa8f1442d0e098704b0853ec3df61e2f0b738d36244730c0104de825843c5e0985146c8d36429f608fb0b438725c1882345906008212413660b890bc48270412e20b710a5c858a4168e174704b482bec3df60b270e538585c3eaa0a131e408b366161609e49a6cc26f43a8e0c171fcc4a36618021ce704f3853ec17f61f070ea3877ec2f1214b911acc270418813d599f2c8739c2dce14fb0f7d8261c78a23c9917904f966137a309904b0878bc130a3f611e4c853ec2d0e33991a2cc521c390e1efb0afd8585c3e8e3f9985098304c513214b90a818ae66148616fc99ccc300410920b890bc48282429421eb10b148a264774217470fa3878fc3df615fb0b0b8225c40a20c129e4cc30043e0e1d4705c48528451330985045c4c266137a1d551e2885a1c12c214fb0f178751c182e14b9045c8eda41425351985168a5a24a330a0d0b068304c14260c43048185bf25c3314fb060b4d866182e16170a7d87bec39ce1c970f8b88142583308fb0b7d877ec29f61efb05fd82c5c2d2e09e710284dfa62a961d4b05b9829ec3d96159b0f7a4f7a611f616fb0efd853ec3df60bfb058b85a5c13ce2aa89774c7e243d66159b05cd87b2c179615ab053d87f6c5ed216bd055e8a3a63aba155d1074c2b24187a0b7297b4c7e2429d21ce905644eda62a06) (ReplayFast.packedGroup 6 0x382304908572c10121f1b1131c779413293c6385e5851aa58c70801048c871e417d617eb0be5820ac38d6155b0b94875042d193ba38fc487acc42461fe50f8a87794102a2c7d056482f4c16e61cbd0f518c28c2d1a0a8d052685934654708010f5e853d43faa08350f3e8520416b217829851c20043d7a1e5b04ad8556c179617cb0415875ac38d60b7b0bf585ca418161c79060182914484521238fc487acc79860ac90bae85d94397a1fdd05b987a8c478635c31c114908e2a8214989c11c7cac10d615eb0b2d855ec2e521c790b468302c2e820a450b3848f0e7386172904358d70e2b961f1b04ca4e70e3d7a09b10ad8826543e3615cb0ab5857ac2af61c7906058300c29313cc38f5e87acc107a2b430e5e82d7416e609630ac585fe42e9a274384e282e0c2fa52b43841e851a2668717551a688b8027a870c590ef2857126a871fa30b7282de27287166114a1c72245d1a163090a1c2af4107a28429721c26cc39ce16e716c8853ec3df60b170b4b82acc2d66083319084e10e2986367c9421c5af466ea0abc9021c742416493f838f598960c7d4a1ebd12c18f0b4397a0bdb0f658756c1476368292c1c7af42cf61e7b0ae582f2c16b61e3b1b41cc6742e992683840087e2416a215510a4085b2c3b961ecb05e5824ac17561e310e4882b227e0709bd05598f40c2d6527038ae5821ac2e512b039a5085f8a66072831060948c0e2c5a0c129e81c794c5a0716330b7e4d40e18020b170a4b853ec17f608fb0b4382a1c78a2299c9301c300410921cb1055887622440709b30bf187e8c2be61fd30f254e00e182e16170a7d87bec392e1f1717f84dff62d0e15870a7d82fec162e1e9715544f7f63d2e2ff096fec26f42c1a0a0d059a8adb253fb1687192a887f629f63ab89f7ec5dc4460a1d889b7ecec7447123c5114ca82c5a65fb171d0ac748bf614260c130ed18a88269fb084904d98317414ba0bec987ec3004126a355d0ad382bec2c0e14670ab385e342cda16c104284b5f62bf608969abec7dbc4afb15530fb885acc118a217d8b8b8f9f615f60826973ec262c2ff1367d8ba1879f24cfb0af904ca4e9f63f121eb30bb287d9453c93c7d85a987c2a58fb1fe5040a8b79248fb176504ca4e1f67eda17b9183ec54ac40fb15cb0af54fef63972147897dec2bec2b2e1f0a93dec7af43d6609230a9182c8c15220a310495854ac3d9615cb0ff5857ac17f21f150a3c4daf610020bdb041d87b2c2f9616cb0595828c42c6208910ad085202517b1f890f5985e943f4a0994979ec26546e7b1f65046e49cf6100216cb0b358216c3ab614810a34878342c42154c9c9ec54643cf9293d8600821242c5a343d1a148269c174e14fb0afd823ec2d0e1c871b944b0f6295a0c0a9a1ec58b451d9243d8496826f42c1a0a0d0a9a8adb27fbb082d055f4bf76137a09b312ee82f8c2ec608e30b7e857cc3aa635dd8a6e87c2a4bbb09bd04d98768c2f4616fd0af9858f462d936dd856e87c2a4dbb0bcb0b554eb7614a209a8956ec7a4445b932dd842c85fe245bb1ebd0f5985d942eba09950b94820542b620b730f518302c38f20c030fc94ed762eca14910a3c4cd763d7a1eb30a918748c1699355d84968b4b24abb08010f3d89e7462bb0bcb0f888772c29012e5d8fc487af43ffe0861048c87c4460ba08dd0bb2854a438f21f410bfe8268a60bb1eb3040587fcc38f12f9d859585f2c1075279d8400829ec3cf61ecb05e5824ac3b960a310f18855447939299d9f5c8a152633b1e630f3e48676100215ab05d587b2c1796092b0ee5858c4453b15a11e4ec218429012c9d8f5e87acc397a0b5d05b98258c102a17f912c08562c3b0617d29d8ece6d4594a3d1d060048c7610661e4a9e8ecba9450a92d1d844d826526a3b092b0e9587b2c179615ab0b5589c327c3b263106004b876182609cd130ecd3b4182d3a1d8fc487acc2aba1d5d1bf682b245dda15ab0e4587b2c395617bb054485ab42e6537ed8fc487acc17520c3d0e4482dcc7bdb37a90e554b7b678a235ed9f5c887424bdb09bd11b6899b253db162d17564c7b62ace14e712824fbb6160616fc9776c7e2478da1eb29376c26f4159a1ecd04a18c8842dfa15350fc64d3b629f61c669276c58b44f5a28ed8a3a8283261db289915e6852e27edb0a910a42878c26edb08010a408754469592b6d8b3a85bf266db1c910f1848db63b4e17a70f7d82fec2c2e08c71fcc4a5b67d5a161698b6c24cc16c61e4a9f36c20043d7a16d50e96499b63e3a160d060087c747f59226d8e9a8310278db155d0eae8a79268db09a70ed38e1b629f61efb0e4b8585c49593fad9c3c8beb62e6a0c409bd6c7b44188127ad84d38769c29f61efb0e4b8585c50812dad85f8852026b5b1efb0ed3496b62c621e310aa8852443e223f009f56c7bec2e8d2ead9a6c853ec38ce1c9714208585c3df617470ed38c2b2695b14850b18492b61426322106094a2b6170e09a89856c26f4513214b91a968d8b41486080d0b8185bf2665b1de90ec8874c27a5b1f1d1696c24d42c19352d86008a2642972362d0406827343b8208a106204d8b6180209bd0e3a829d4645b16fd0acc83102785b1eb30aa58752c16e5242d84248751c3e8e14fb0afd85a1c390e3c510b148782417112bcd8600826f42d320a9916e6c5bf43db20c4092e6c24ac16561ecb0be5829ec10763d0d0b5e4db3618021ee1047083102559b084904d9874f438ca0a6504e482f242fd21f549466c26cc2d662c19150885f8a5e9b1e9d11da4dd3610021e310b1885904669b1fc10a4048d3612561cab1dfa4b5363d7a1fff05cd852ec3bea1ef50efe85b0a7c9b1ebd0f5987ef410fa0b729d26c24ac39563e8c9926c20043d7a14d504eb82ddc13be083f1d7a4a136781a3b8c9826c566c2f361ecb0be5856ac3d56270c9dc6cb634157a1fdb05e582e6c3de92d8d964687bd26b1b1e190f224963618020c410ef08c63611f614fb04034fa36390a3bf49746cffc42d55368d86008310411f614fb04038305c54f21de09646c566c1736))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x207b1803857ec3e8e081718768518a600f089711c44801e137a1d47058b8bdec2972289905598790c760123fb92dd8b9ea7bf70b2b13d985f2c3a9639fb8a4d8265253f716cb0ee587b2c1796171b1b7dc79ec656526fb850b8585c15f61efb0f2385d1c3e2e14b90b598e3ee3ca61f98947dc739c29f61f070a84876225ef717e7060b82c5c2fc616b30f298518a46f735ad0b0b4f5ee180215050450878124af708fb0efd853ec17f60b1704f388e225cf70a2d06094d9ee14061c8c933dc20043c32268104f5857ac3d9615cb0b65823ac290215a10f2c820e240f709bd0f29852d43b46150305d185acc2e2e0afb0bfd8581c2ca20bc092ddc305c2c2e14fb0f7d8739c7d771f1711c44baee3a121d889b5dcadac557616b715a94aaee137a09b31aed8788c2e461f230e9b85cdc2fee085f0aef851fc15fe35030b5985ba42aa615ef1f1d85f8c17c60b050b42826142cde08af0ab28c8ea7c770c170b0b853ec3df616870a438b7b264771dcd101d8d54a78771f6b047587b2c2b960c1b0f0d8c0ee170a1e44901dc20043bca24730ad0821844aba14811e1685b2c7bb7099516edc7b2c2e3535db860082124136635d30ff087844122215110e888215c2dae1dd70f1b82cdc156e0a8104c0887ac29ae31eb16528e00c2f121f710fab897ac5fe20b170b8b87c5c112e14fb057d87bec2bf6094704e38719c3c8e1ec70af38565c394e1f47108d85dcc3be60a53114d89a6c2aae1c850b748f7ac100209b30bf18304c39460b0b0bd1877343fae15650f0c82a4450e61c790ad08218413d62e9b8a408da6e3d9616ca934dc26cc130a17e30585882aa453709bd1615826f42aae1c850b748a8842b462b1b0f428315417321f0b0a3687c0a56373543050982e643b9a15650f8189ecc3e6a1fd704b08fdb2423709b30af98238c137a09b31ff582614297228990bf18540c2dfa1f9904a1879e43eaa164b0ae64ffae2aae1c850b748f7ac47d609d90e8a8541247d7090516f54f7ae2d0a2deb85ab8258448e525eb8e4b853ec162e238898f5ca324136521eb84d9883ac59d61ce70a7d82c5c2d660ab30529830cc2be52ceb965287424171124eb8b18820e451d71d2b1875c2f2c29d520eb8e4b85a5c29f61efb058b85b9c7e052b6b860082124137a08e90bca829543aaa2cb30ff08784412221511042b85b5c3bae1e37059b85cdc156e16b70540826044b16155715258e00c55560b17044b853ec2bf61dc70b138725c3e8e14b9144c8daac2db216fd04cc85e143a12152506198e0aa6d572ecb10558b8ac2fc52aab84de85acc15662ff10f298725c2dfa14fb0f218751c513120ab84d982c5c2e2e08970a7d82bec2bf61dc70e4b8791c3d8e1f470fc2857cc2972257d1aa18568c3f312e2b84de8a0c4162e08970a7d857ec128e1f471615ca2641486242b8e7182f62705709bd04d98fc0c162e08970a7d857ec16ce1c970fa3857cc513216d90b7e8568c2fc60a130fa6823343c661d09060e4bb2e5fe20b170b8b8225c29f60afb0afd8251c138e1dc70ecb8791c3e8e1f850a5c8a2644afa2b4b0a7182d8c17b12b4b84de85f8c2a0a150305ec87e642c7a22029ca5c2dcc6f520bda98a5c55142c361e1b0f658572c14f61f1b19594a92e137a09b30e7382b9c2dce14fb057d87bec3a8e0b170aa38571c2d2e28990b5982acc3c860a530af9830cc2f16150505ec4962e13661c8517858739c15ce16e70a7d82bec3df60b1704cb8571c2d2e16b305598554c14a61f570af9830cc2aca26730a6b4bc2e594a380311c482c5c2e2e14fb057d8271c3b8e16270e4b87a9c2ace15971ab98535c78160c330e848a82a74170a2d12564a82e3b1215250fb885e12781709b30af9877cc14a637b30f5987f5c105a0a9111ba825847eda092b0a9582cac3d9615cb0be585b2c10b60a3b059d829ec2bd6165b041d8f0b416e637730bf187c2c38c61e5d06268738c2d7a1cbd048682d5c3916148d0bba8ca8a6ee709b30e518568c3a1626810e5a87d5c3ee2156c9ab9c2b143f0a257d0fab855944ce5217385ab854142c0a1f630eec499ce13660c2d04b08a1cc2be6247305ab8538c2a092473862c87794536528738ef98294c4f663f6d0feb8dece2f4635dc93d9c7acc12560b2b0f6585f2c14f6149b1e1682dcc2fca099494d9c55943c3208391f59c7dac29d61ecb05e5829ec113632b39e168265245671e1b0ae5823aa596709bd04d98ad4c6a063c510b438261c2b0e14fb0f7d82fec182e16e70f4b8bfc42e461f230bf14d4ce3ffe15ff045b8297c29fe350313198d74c6fa63c509319c3004136617550ba58232c2be61c970b4b87a5c29f61efb05fd87c1c2df6158714ce4df4e130e15870f7d82fec2dce3dfc91e9c739c51b214fb1e4c4d74e65723b1c92e9c7ffc3b7e0a230e974c74e3ffe087705118283a5da7084905c485e24121216090eb88c9542c513cd3856c85b64645934d38f7d85b9a49a71e3305a74e34e3b4a09a50b574c34e16c20c409069c212413661c650b328d5f24ea71e33181482aca56a709bd04d982c4c2c9e35030b594d54e109e1eff058f8d40c6b0131538aa985aca42a71f890f5985b2c145614ab0ad5859ac3fd61d5b051d82cec17760a7b0fbd8d04c2fb60c3b0ae5820ac10d615eb0b2d856ec2af61c9b12898f24c159217650b948fa4c16e6081504ca4fa4e3d7a1ea30e3c85a3418160a45050187ab43f253c93840087af43d66083d0ff28ad0c7a260b730fb287a8c38f2168d05a08280c290216211fc14f44e3d7a096311098562a4a271f890f5e87acc16ba175d163e8f43416e60ac904b18562c568622138ba685fe43eda27429a09c7e243d66214316f18fd8c3bba1cbd05ae85d7458fa0b7305648258c2b160b6d15a14b78e3f121eb304ae872f4107a1fdd056482dcc74fa1ea3147185f2c12b6168d045687cb42e520c0b0535820ac2ef528e38e3582dec587a17289fb1c20043f121eb31dd18b274107a1fdd1e8682b2416e63a7d0f518b18c29020a59058e85e842b6a) (ReplayFast.packedGroup 6 0x39ef8bb08310253df17a31a9b4c7be3df61ca70faa4fbbe17f61e969777c272c3b9615cb05e582d6c18b61e0d04a64f3be39ba09a89677c53ec39ce346c9277c762412aa09889477c52945d7530ef855c8781241df09a51b274fdbe134e14fb0e738725c5c02346c95b7c54242fd9336f86008cad44c4a206e96b7c7a5c17f6158692b7c7af43d661d510b18824ac3d961d5b051d829ec3cfa0b730fda87f7414c6174c9637c5f8c100a15789237c7e8c2be5386f8bc482e243ae222509037c31047f5f08fb0b7d853ec3df61f0704c38b7b2675f1d470fa3890b429f615fb0af4823ec2d0e1c871427486be137a08fb0b7d877ec29f61efb05fd8305c2d2e09e717008ac0a695f14fb1257c771c2c4e17850f124c2be15320c409057c254415913f2f8a7d8271a5e5f15e112874dcbe3d9615aa9397c7af43ffa367a9597c55641471332f9cc78f0ba465f369b18e74f4be3f1215650f0c8a63c7eda0a310ad08c73c139629fb0ae585ea43c5608d09517c78c451d616389117cc3ac14713c2f8a61879f2585f08010fc487cc43f6e1c770f0c8f33a405f080104958a63c3d961f191cfb4ef3e2efe171d05c74cf3e3c7e171d0f474f73e136616b305598594c512139cf8b528980c589d31cf914e82002439f1f8504624fb3e3c321eae9767c786411dd36cf840087e2418221d5712c08235a459f15650b224f33e10021f890b98822c428ee1c770b3b8f50c2aca30670b224dd3e100215a1041c8ad3e1042163099a7c20043f121ebd0b65856ac147614810564879f42b4209510aac893aa6c9f09a705d3853ec2bf608fb0b438721c589f3c5114274d13e3dca1f0a9227c8a3c1365384f8a71857ca509f0c01042482e242f121e090a84858a412e20c4095c7c26cc2d660ab306298a2425b1f0b1712188c0a24b1f0ab90b024e63e551e1ebc94c7c24ac2a561ecb0ae585bac2bd63a8e9347c2a4470f93a8f8e5c85ee2551f16390b41820e2451f178b062582fb2591f1e7b1e164d23e2b4a14b910288a23e5afa1f469847c5b942af1208f840087e243c6216310448872442ea229009987c30042a420b210e824b43e2e42350f8460831024a1f343d188789fda521f14fb0e734c43e134e210f9a948b8027c1f280d1e164b83e10021f8905ed820ec3d9617cb0b65856ac16561481056485c443c61280f85098519c15f60a169ffbc57cc11c608129bfbcd4a4162d27f792768d0f439ce14fb04d348fde3c621631044889a0a6bef1ecb053d8f0b273ef16cb0a404a7de39c6230298fbc2cac6a3a17cb041d82af26def08010f5e824ac2a561ecb0ae5828ec2cb61e7d056a8523271ef1f2f0f0c827ba61ef1caf0f0c82fba7eef08490e34825a43ea927779d5485af276ef3aa90a754adde42421fea99bbc20043d7a167d0a5b8583c395e14bf04b08da1c7eda14811b4d824aa6cef09bd04d98794c14a63080993bc212448ee156d0e5487ca43ea924778424822a43d521f54983bc7e24137a1eb30a428a8dc174a17a50fd28219428ca0b9f0b2f87ecc4e6e0b17044b853ec2bf61ce70fa3852e451321619042c8290c29b216fd0ad787bf4133215f90bb787fac3d96161b04dd82e4c3c89273784d985acc15662831052985e2c2dce35378af9894de3df616969c9bc5acc506215530f298739c29f616470ea387e6429712a378600826cc17a22d971cab85acc156628310aa98794c2f161ce70573853ec15f60b0706238751c114e16a704d38259c3e4e1767144c8e80415b214a105508d0f4396a3cd7106b82e742f3e2e429e6bc212413662acd172189b1c10ba0a5d0b364835e109209b3147d87eb42fda0c5d172182b5c12ee145f04af8267c105a36569cabc2c5c112e14fb0afd823ec39ce21469b2bc3004109209b30b598a0c42aa61ce70573853ec15f61d470bb38a26429420aa1147d87eb42fda0c5d172182a7c3ede3d4704cf4b65e6d2e1ce70a7d8591c3a8e0b170a5c85acc2aa638fa9b4bc3004137a2831058b85c5c3e2e08970a4b853ec15f61efb0afd82fec2d0e17270e4b85c1c2ace0a470e538585c3e8e0a870a5c8a2642c320859056c8290c29b214a10b7e8794c133215030b818284c3b9a08e31e638d99c75ce3fe71a8182b5c12ee37669ff3c20043f1209b31566857cc3be621e71fb38204418221537046b85d5c1462156513d94879e29ee0bf70adb859dc42ce1c769d73c7e243d66179d0fce85e7c3a7e350305c782c743cc208bd1073cbe747ed93f679db38d40c6ecf0a9f0a2f8e31a76cf1ebd1fd3829f43f1e173f053789ef413de1e61134182ec46d0d21678f30855944f663f6c9b33c7af43d661e1304898744c12de1f1f05f7877942aca1dc50f228c19e2a361ecb0b0d4fe9e136631a7054f85d7c143e08ef0af98d40c2aca0a910ef987a3c4f661e610f184c69e109209b31c63857cc6a061df31363855b43cba0add0b14856a4664e1cef0a4782dbc163a1e611fb682cac4f6617cb0e4a8ac9e107616bc9993c7e24504e161f04d78723c15221e610f18824ac2a560b2b0f658572c2f9615ab053d821ac2bd615bb0abd8526c15923c2d156e4a09e10021f8916e38520428c21f110f18824ac4f661ecb0eb2856ac15912dc78fc487acc3b960bcb05d5879ec15920b730eb285f9453f526c78424873c42d921ca90f948baa2798f084904d98217414ba0a6c9c63c2004559a1f6f04cf8307c3b5e1d890ab2877943d6229fb1b43852027a8f3e47141882c5c112e14fb0afd823ec428f1f4718764f91e10021ce70a7d8751c162e14b9144c8e8042d661619042c82b643b5e1493060f8a3ec3bca1eb118a58da1c3aca148116808272c16a215cb040d85fe24b0f0c0111fd8841c390232870a7d87ae45ef536878448820d428c238870f184ca1e11f61ce713838c3b43e8e15fb18034e21e3e82152b0ae5830aa410f1f890ad5859ac56860ac89383cac1c4df617e29583c26f447121717044b82bec2bf61fe70fa38a41e28c615030a5c4841e180220070a7d823ec39ce0c410bb8896ec2fc6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1644bcf0c5eec38f61ecb041585b2c2b5609ab20f0c2a245f3e1c88af70c20043a821e34a770c2f34136a1df4ab70c2bac10561f9aa370c2c842bb17ae18a72823c439896ae184d98b8047fed72e1938682af2a5c31f33045982b4c15260b72ae70cb80450816ce184de826cc2e461f230ff159386578225c0a270c300439c230d2ac70c23ec2df61dfb0a7d87bec17f60c170b4b8279c79016f61840087e243d7a1eb30eb6905843e0208110608830c412561d2b059587b2c179617cb051d829ec1736087b041d977042d7a0abd0f3e82d7416860b730e4587cca82c308010fc49c28411021d0104a4918843d7a54610b5e82f6c3fb61ecb05e5828ec1736087b2ee0879f416861df50ac187ccaa8c31ebd0f5982d74cd421fd50f869ce8416861e7d051d858ec3c761ecb0ae582f2c12561e2b0f3d878c418620b730f8287f7411a173a18f5e940843bea59a10f3e828ec2c761ecb0ae5824ac13360c310f26821d2b3431ebd0ac1826d4fd421d2b30d0c2f2c10f61f32bf50c78c418621f050f9982344517e17bab350d2a8417ea0b9b05e5874ac7ed94aa18f5e87acc168608c30f3e828ec2c761e3b0f658572c1796159b04cd879ec3dea0b730fee821d2e14308010f5e94304e64214d50e6a87bd42b360b9b0f6582f2c3fb616bd055e9ac862eba0b5d27105cc863d7a49210b5e82af42eba0b5d271087b2c2b365dc10f3e82d0c17ea1df5041a98082924308010f5e82f6c3fb61ecb05e585b2c17366bc0a710c7e243d6615ab053d883a28c4320e7055e5e8862f960b2b1fb65a8863f121ddd0bee82b2439221e31061887c1411a16c218eda877d298431eb3051d878ec3d960bcb05ed879ec2d7a0abd05ae8c382a04354410f595808610021ebd0bda8560c29024fc18f9985b2c3d9617bab3e0c20043d7a4dc1183a9af06bb821e7d05a194f063bea0bf50bda820d429015dc18fea8230c17e94dc18b658772cab831ecb05e5824ac17b60bab15da5a70610021ebd0a6a87354690a1e2ea0e0cfdb4152223feaf60c739c2dce14fb0f7d8229c130e46c19e2887d52f58308010f5e825742faa38690b5e82b54121a0bdb0f658216ad98309bd04d98780c3c161752b260c725c3d2e14fb05fd87c1c2b0e70c19e2885622a1831f890f59828ec3c761ecb05e582f6c17561e7b33a0c5af4157a175d05ae883a2d6830c010424826f413660c41047d873ec2df61dfb0a7d82bec3df60bfb0b238751c3a4e08a70b538259c2a2e15c705cb8261c158e09e7324082ae4f88209030f018568c2be61d15193b854142c5209e5053487d52f88309bd0fcc85bf439b21738ba20c540c2e7154418acd82e6c2f361ecb05e585f2c14f61fdb0a3d85af4157a1f3305ae891e2df030b1d0e8e8793aef0329fb0a4055e066dbe1626b3c0cad3c2901478185d582b22f7031f890424879742eba09a90564856a42c514381a4c0876542b4a1ea50e528cc3c3e1e258d0a478723c390a0a413e4052606180209b3172188e24162e17170a7d82bec298e1c970ecb8559c4c7e0c410a6082b04716215f30e8a820cc8503163d0f255f2061522267aae40c300415c239eea640c30043ac214e1062059206109209b305d187e8c435e1cb50af987d4c12661d15193b8cd7c3c956f018600826f413662a91060999004162e17170f8b8525c29f60afb0f7d82fec11f6168704a38531c138e1d9705c387f9c394e0a871e28898fc1882397f05708530411820ab90ac4988042b2a0b0b0f02854142be614630a66825f43c9616250eec58806109209b30faa8fddc3a2a16290af98742c1351640184de826cc6afe2d7f0e7382b9c2dce1e030f05853ec15f61efb045385f9c2b8e098714ff8518a47ff092b0a9587b2c2b9616eb0af58fef253ff3c511cbf4c7fe10021ebd1fb682a441256152b0e9587b2c2b960bcb0b6585bac10b60a3b0af58596c29d61cb90486821e44e5e1c8d048c879f429ea2b2f0a404f5fe39862e5e96bfc76942d65357f84d9876947421397f8424826cc3f4615f30e8a87d5415ca16790b14857442a09327f85488f4ba44ff3f2f060b4f1fe169616950f278757c17fe16ff1f074c1fe5e7e2142903fc5bec7f7f253717004befe112a1c950b4a8f0b453f60a7b04bd87b2c10561cab0fd58cafa737f0bdb175f87f6a637f0b170b4b8279c717d2ebf8f6582f2c2d9615ab0b558cafe10021f890544872243b6217b115cf4e2fe2b4a28cc945fc7b2c2c5530bf8f0185bf2417f15150e824fcfe5d1a0a88979fc20043f120bdb041d87b2c2f9616cb0ad582cac3c6216310448872442ea21d5105648527c2901363f93bb85aaa4c7f0c0104d982c842a42330f04828745448de0ab8921fc2cac63ee17cb15934c0fe2ea2083d19ae4ff7e10021f89051d878ec2a761ecb05e5820ac12560bab0fe5858c4159209510a404c77e3f1215ab19cf8821a5dbf0b671b6fc53ec162d26df849e8538c46392adf85558572c3c3522df8ab287ee279bf0a030b1c4b37e3a7a1ea50aa985acc2e2e0afb04138559c29ce1cc51c58855b429ca09dc99afc24f42c51235f8fc4824ac2a561ecb0ae5856ac2cb60ac90e46874a411192e5f858c858e26cbf15a517a68db3274bf08010fc487acc16e629fb053d825ec29021ecb0415824ac3f5620af0b184be7e10021f8905d8856c4573f148119cfc7bc41591239f8f5e8ccbc2c712d9f8494851e26b3f1e770a4f82a3c517a171b044d8526c3d960bcb0be585b2c2d560b2b114fc2a246e9a1c88964fccbf4157d349f862b85c743d6d389f8618824a43ce1309f85ae8302a413f16150a8a8dc7a5e3f1c9714c04dc7e2c521f85047882312563f1e7105444cc7e13661d0b0f05829b25a3f14810e8c820e24a3f0c3b04158726a523f16310ea88823a423f08490b5287dc43eaa15890a7288942543f15f3190fc5bf469a616969e0fca03c3f192c1f8460856243a420c409c0fc538c3a2a17e30faa8785c2bf60aa69bf7c28b4109927ef8600826cc1642152119878581429c60ab912f7c5b942be5) (ReplayFast.packedGroup 6 0x1f32bd24c28b42e7d5a498ac88534418814a498fe69c9262faa3868a924c2f3410ea15f4a124c725c2d2e14fb0f7d87c1c2df64c811a1088b0288931e2111175e12629d60a38ac24c81f411d5684986169fec290931e9712565c126105a3f6ca824c25743f9a16bca024c30b49b817f89861682af2bf1314c704e38c3ba9f130b7106205de2610021f890f5e87accb1121639051c82464d5121ecb0b8d82f6c2f767d910f99822cc3cfa0a930b1d878ec2a7615cb05e5820ac3cd60bab0f3d87f2c16e6148105458722c1442082104ca852f428d20b2905645aa2610021ebd0b65828ec29021e7d0f109f64428f617cb0bcd95226185a1df4b244c26b4175a1d5d0a38562263d7a1f6b0e7587b2c2f960a3b0a3d9f6443cf95f098f4985464116647710b1c55c2696120800b384c54ec2902082b0fe556c262b561eab195f52c262c720a39048c98c262ab21480a184c7af43f3e165f145e85c6c113655098f6582f2c147614eb043d879f414721d830f99544263f121ebd0f5985e743f3a087f04bf852f43cfa6609b2f082f6a8c131d2b04185e8263f1209cb0ee58572c1796081b05d582b2416a21fe50bfc5b026a12209bca604d3884297974098e6f8277c107e50710f1f5e02660ea40b0ac04c7e242b561feb056487f9416a20bf8a004c21243a7a0b8d0fc685aa43db977f185e58772aafe32703055559fc63f121eb30a3287ee2b7e308010f5e873542daa149f0e6f8d38287e31ce304825f7c62ec616330aa15b7c639c61504a6f8c2aa46fdd75f184de826cc1626089304625e7c618020c17050b853ec15f608fb0f639344418817ef18e90854844f416ef18f5882a229de31cab0f5587b2c2f960a3b0e7588e7ab5e336cd18765abc63f2209a8a578c26cc3f2216dd2278857ca85e33e010f1d5f3c6137a09b3047185d8c543d74f18e5082732a9e30a3b2f08878ea89e3381f37b882bec398e1ec72c085c3c63f121eb30e64879243f666370afb8c298429016f7184d98529c142e1f55052585f8a8ee335a90e755edc6122e0bfb0e835adc615861c85061682584cae16371945e87c6c393615cb041587b6c18765571846e85af2cae308010f5e8c1d43bea0bf50e6a931c416820a033f4892642fce34111304882aac2d561eab04d58572c179617cb0415856ec3fb6179b0e3d85af417ea08b30bf98200c10a54c718e42830b412c21639183a853ac3bea0bf505e5874ac9321507186169a702c0e30a2d0bb187f8aff6330750efa9264417e94fb18b0485492ef631d470b638305c2972157929c8972042d7216fb0f7d82b1ac76309b3047d85bec29f61efb060b85a5c410217e2b2d8d6ac42b1d45b1849582cac3d9617cb0ad5820ec4b9a0abcb0d8c7a84d56141b18f3092ac2fd6314dd1e3e57ac6675e14b8b758c751c168e14fb057d8531c3d8e16b90abc56ac63cc26ab1861692ac6ec2240b0b958c218c125a0a12b158c7e243c620c310f829e842d9631ebd0f598248c3a461c8cb258c7af43d6615130e96562c6113a2e42b458c5c44159148b1840082a24ec6216410618502c610021ebd32c89f3443dea0a833be882804d462243f210887b2c2c561e9b2e98830c4ec6251311b1f574c610021f890b2085c4415120ac90b5582f2c3fb66931855e924c6107a17dd043a544c6ec6216ab05e587f6c9da20abd0f82968c2ec631f8905448722413621da90564568c68ba21f88b518c20043f1215ab0ed587b2c2b96092b0e5582f6c3c56099b055e940c43e0a0a890e4485904175279d10618540c6100216310f18879342c8208750bb682222efa35dd13ee885af43fb6083b05e585f2c2d560b2b054487224290a21f4bee8c90fcb3a15dd18ad582eac3d960bcb04958772cfda145d18fd49e7463c9a08d0ace8c7e24290a28750b18878c4157a1d292b285fb461002148106108d2b29da31d2b0fed8ced2ada308490b1485b44df217ad1860082b0417c2318d06205cb4618421480a968c2004822249110e445f34610021ebd0efe890fc8aa217d5041a96d4417b617db0fed87b2c2b960bcb0b65856ac3e5616ab37a8c520410021f8905448722483c21fc11c4f56d4610021f890b5e82af43e1a175d061887ea482220ac90ad587b2c3956334d0e4451546f8a214850b18878c4292256510b5e82af45b6a15ab0f65872ac153641910f1a559463f120bdb0fed87b2c179615ab0b5582b243b521c88b128c5af4eb220abcbe28c20043f120a010ea0825043c620c310f8282a24395616ab0f6582f2c2c561fdb055e87ea4189a08d0b7c8c2124137a08fb0b438271c39ce162915e685bf42a2a1f630e8254e463a8e16c7163785ce2fb231ebd0f598784c12261732bac8c75742aba4e20b2c8c77d4b3220bf4bcc8c7c342d795991921f852149323080126e0858c4c9221e30a0c8c2ab415117e918f1a854ac2b96169aa748c30b4d52256918b658772c3d960bcb05d588d32d5230801224885aac3d560bcb0be5874ac2f3616310f18877d417ea649186109c44289230a890e448dd343a560bcb05cd90242a12347110b7e58246be2240918efa9144417e95f118acd82e6c3d960bcb0ad587f6cb82147118e7385b9c29f61efb060b85a5c5c020812b188c771c2c4e0b250b9287c942f094d118ecc85e442ef155118e828274418814511840082a2439121d412488c58842901711184a085202a2231d290b5e58446185a0bf4a088c5b2c3b965e118f6582f2c17564210bb08c2e6c591a0bcb0fed82af2f4231fa9046856846137a08130ff18b8043f86321eb108cd34c2df942118e5582f6cb82372e10b5e5b04629f64c118a638271ca8230ab90a8259046109209e90ef4858a2b02316b905bc5a04610021fcd29e05c046120e15070a7d857ec392e0aa731f05bf868dc20c00a7f0c77c4290177e18a638271c4b1d67e18ee38589c2f0a0924adf0c2c342a996be18b14857cc1066093d0f2558f865c021f54a1f0c251c2c4e15d905925b78629f60906a6f0d3b84147975e185ed92484cbc31ecb051d51786170a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x51798af599fc2c2f30801049587dacbcf316310410828e29cf3095d04d65d9e63e864ee1051c8596411a17a798f86822f2b4f31f4336105a9e6147256e10efa5c9e66fee2736a93cc7af412561d2b0f6582f2c14760b9b05fa951e639864fb8b23cc7af4e092092b0a95874ac3d9615cb05e5828ec2bd614eb3d4c9dee49f731f430f3e5dee63d7a15190b1c91ee613fa1fb8bddcc24643e2217b8b5dcc5d4415914bb9852c85202e77316170f7d85d1c297216190fdc576e610020a890e4485ec45b5955b9860b8585c29f61efb0e7385d1cbd7149b98f9d872ec3d9617cb2d84506e618026eb9042457ae66d9a50b8b75cd90443a6215310e6882b445dca0c40bd5cc3004109264111996874c42a625a490b1450ae611f616fb0a7d87bec182e16971256552e68eb234d90a7d8725c495a16170f7d85d1ca1732899342c852e281730c17339c5fce6180215350acc93f641019773986008f34c1379673986099e16414257b398600826f4182e16170a7d87bec11f61ce70ed385834141a15350e9a85bf412ea0c40a29cc304c7b020a12ac9cddf6413656939a31c9c4e2927317cd361c5c4e614260c170b0b8d86429f61efb23888725c3e2e4ed8ab1cda2c429016639a51c918e655221da30bd19f3c418254a3985098f07c182e36190bfa853ec38ce16ccb61cc78c43e2214911d2f550e6107a08bcb21cc747cf0714439956f82512f0730b6f0f8f8787c391e1fb11e168f7b41511403984de8304c14260843185f53f6615420c40bbecc739c2dce14fb0f7d8305c162e169725ecc304c142616b3055990f663c163110beecc26f48db214fb0e4b927643e2e08970f7d857ec2c2e0ba7128c527662d660ab310289fb6446f60c12bf6cc26f42c1a62d9050653b66137a09b30b599f364156546d984de8269c162e160d050685acc156662d98e818590c2df97cd984a98594c47e16cd9983e851e299b31c830b4187712a9b3080105448722417624fe0ac6cc2004147216390f2c87464290160d9840082684e6b17f5986008751c134e08b90b068283415422faca3acc23ec3bf614fb05fd8279c69b173598fd085202a6b309b30e9e9016418260a13139b82c5c2e2e14fb057d8739c392e15670a73892b46cee1e6d0e858277282b30a4f0ed28adac6ba56e598fc487694394a0a4f0f8f872242b6209f105645a96680b20c13139b82c5c29f61ce70e4b8a102b8b3158f04168cdb298b341e10e44827c416dd64598f7d8faea88b317dd0a765e1662f461da33e785a166180209bd0f4c826645b996059862c857e280b32a911c018d8648e216f9984de8725c2d2e14fb0f7d8305c2dce371105095ae6610021f8904088284428f163998f5e829ec3cf61ecb05e587dac3c767a99051c858e43aae16591c9e5a66639ae28bd3d4c82f2c113561998a8c858e2833316390a8c820043d7a1639051c824642cb20a592a4c5ea663b9614eb0f1d858e42a324498a94cc20043d7a1639051c824642a3209590f2c95266ce121e7cb24cc538c3c0944998f5e95c243cf95899af849432410021f890f5e997a411020b490e80825249bd27819208c87b2c2c560b1b051d829ec3ef61e7d32a4858e414721d8304ac8260c2cb21f33043d82f2c3a56089b04ca9c7241772158b0fee82344106141198f5e87acc3ed6171b0acd85eec147209950f99822cc3eca1d830f3e9ed242c761e3b0e568572c1796099b0f3d82dcc2da61c8b292482af2f0331ebd0f599efa43d961f6b0bdd828e43e6608b30ec182a2c152677e98f3e82dcc3c760bcb0f3d5efa63d7a1eb3058d828ec3cfa6549051c825642cb20a1504c59fe229bd31ebd05ed954243fb565e9840087af43d665dc90a6a873542daa09d7048082c0428fa422905498564c87527e692db4973a4297a0bdb0fed87b2c17960a7b043d82dcc15161f32ae74c7e243d66098b05b9829ec2cf6097b0f658572c1056092b0fb587d6c2f76176b0fd5828e42b5a1f33056487b1412521f590b7c820c2b6d31eb33cb4852f4dad21f330e4582dcc74fa3ddb053d5b5a62f76087b0f6582f2c9c42089b123e5e5a63f120bdb061d87b2c105615ab0e4d905a648fa0ac8bf34c7e243d660c4935d49dea43d960b6b0ff5829ec9c420b730a5e85f6c3fb60c3b0ae582f2c10561f2b046d85aac29d6087b0e4d856b42c720a390f998265428e2148b0f69826e439121f590ed482fe2ef53172b0fad82f6c2b5a14bd1bf6851c2d7531f890f59821a4182a394b0a5e50ea63d661d5d0b56956a416e64ca9053d556a63f121eb32b9487ccc39160a8b0b698522c3da65ea90564932a42b555ea9b354828e415d6082b0fcd857d2cd536ca90b1c87dac39d61ecb0be5852ac2cd60b6b0fbd87aac81521f58b654d52a499531ecb0acd857d2a95314ab0b3582dac3ef61f5927948265411360bcb0b55902a615120c092314853e428d14f2984dc96022ee5317a30f8555ca63f1217bb043d851ec38f61ecb05e585f2c105614ab0ad5859ac16d60c1b0a8d87deceb221d2b044d873ac13560ac90ec2858e414720a89060a8265413720bb9231487b4c178a1da90418518a63d661f5925148522cb0114a29adf88562c18121ef90a34508a63f121eb3045985eec3f76087b0a3d871ec3d9615cb05e585f2c105615ab053d87cac11b61d2b044d873ac135609ad0b1c875742aba1e19056482dccc9120c150e44826543b520bb904185772610021f890f5e9fb24ca920a3924a48760c10220c1137a487ccae3931eb305b9828543eca0994bf64c20043f121ebd0f59962243cfa0a39051d858ec3c761ecb0ae582f2c2f76176b040d879ec3e6608b3054982dcc1516148b0f699de2418220a110a8082fe43eb150c98f5e859f4296e160f043e9de22de93087b05e591822ee930a030b8c857d43c421480bda4c7af43d661f33045987a4c15261e7d051d878ec3d960bcb05ed879ec48f214bcb2a4c73ac829217cb0549851ec116549498f5e828e4ae121d8327e0505263d661f6b0e7587b2c2f960a7b0a3d82dcc15a6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17cb0b4d874ac39d6179b1ba787bd42c320bd50f1a85de4109a172d0b7287b72dcab1da52962826fcacab1d5d045e875b414797a558fc4824acd4ab1e310b188254456e952558a4085b2c3d960a9b0acd82f6c2f760bf50b5e822cc395a1e34bc2ac20042b56431505d5521563f120a890e4487bc43be20ac90e8f876c4c72a09bebbcac200415860bf505a0858e2f72b1f890544826c42f620ac9046e950e2c72b089d3eca50e563bca6058becac7294f0895d958fc4878c42c62171135dc556563d7a1eb32e4a910542d0a569504918748c12e60a6f3d249fa5647ee27bd134182d44106a235eab4ad2a54a7ca083b051685f2c86f21d3ea54ac2004d6ca5295ac32852043b9669152024572563c46147f2a4a828b43e7d5495bc8a96de4be2a48950ad598254fc294895aa8a92c5414f66095841a87b2c2b360bf4af8ac7af417b61fdb0f6582f2c2d960b9b3d8ada04417ea1fd50f3e52c5610025515053d879ec862b1ecb05e587dac2b361dcb288a85202aa2b1f890f598f0b4ce8179158f1d94304d22b0bcb1647524563f1228e90f5954456100261158efa8788414717e15840087af42b560bab0f6582f2c3ed6159b0ee5878ec29025b7905fa877d42f6a1e2135e25f056785a4c150b5e5b0562c6a0bf4a60acf0b47a1a0abcaa0ac7af4b6f27b78a20ad77942d961dcb0f6582f2c12560bdb0f3d94f94809249251e165bf96162e1f170a7d87bec392e16173df2dbc042fc55be5843a828b42e7e6a213d3c54f963f121eb30bce87e7411795de5840087e243d6642e527729ad94290258650bce87e742efe5a25045e82d2c3fb64de905e5853acec094ee5840087acc12e616ff05a582b0cd09230753672874ac3bea44490a4050b962a664c6520729ad92d9cb08013472878c4545e1d2b2272c2d0417960b9b05fa5a39610021e4104a0858e4adc20bf4a072d7d94b6ca1e30afb2c54ac2b96165b23b29e922aecb083905e287d628ecb0891041a9b2c2b6cb08913d245ad96caca5a252dbc828ec3c761ecb05e582f6c17561e7b1e1693b442d796565840087e243d6656650bce87e74117a1fdb041d82f2c2f960b9b059582fd412821e30ab32c2004d4ca527904a082d04545d6a658400878c4d0921e41044a87254f8cb3eb30b1c57196125635f722d853196100214810be0981942f3e145f2c32d4494c58a1ecb051d829ecc04960658f5e87accf84a1cc32d1294494124615230e9182c8c166e1ff70e3f82ecc924a092b0a95874ac16561ecb0ae582f2c2f960a2b0ad587cac2bd61e1b0b2d856ec2d560b9b041d99a943eea0a2d0b9f82a44d96176a58ed295a9639121f8eb352c7bd417aa0a2d0fc485cfc2faa09bf05c9964941592580904a8829bc39c658a50ed2872943d4a4c590fc7562963f125f250b5e82af43e1a0ba9049087f6410f15f258e4a95c943f1e1ef10e4455c96180217090ace8daec38e223b5062085dc439825d25045e87c3428f15d258fc482ea412422b310fec85f8c2a8a2cdf04f7564963922175d054652496145a70490b9f544963f125b79051d878ec7fbe1ecb05e5824ac17b61e7b0f188f0b4a2215a258fc487acc2f3a1f9d043f822f4cc125b78be12c2004884a1df50610878842c62222f0e955109610020b9b0fcd82f2c10561d2b0575979e2c04b08010f5e8f0b4d09230750e95949e43bea0bcb0f1085ed429d66bc58f3e8280c187173c58fc487acc39920ba50bd287e9410ca14650b6b879dc293e0b9f0fcf8217c2cbe1e5f0f24875243f661c7337bc87434a9896ec585f493204849264e112568739c2dce14fb0f7d8241c130e7ab8a962c5674f08962c58400824ac2b365cc58b18830843be94cc58b429c3142b5d54c5a3c29fe143abe1ccb26a285a148e8a15aeb862c20049e8a14813ddc87c442bd63a210f1853d1614b215510b188addc13f14745840096de4185a0a3b0a9d87b2c1056092b04f587f2c2c627bb92fbc535163ffe5b790e61828ec2c76153b0f658572c1056092b04f582aec3a361fcb04d1828b4185a6645048c87ee2cc8b08010a4087ee43fb26a45840087ae42c6215510f2887f042b5e15c50e718207c1826161536088305a888b089d3c22d0164b2720c13393c892b2e08b1c9737cc853ec14662ad4bfc2c2d2c9ef2099516ed828eaef0b099d1f0e85832cf0b2cef04d351e16ddf27584bdc2c77ec7a0242b8b5c2c2d2c132a171b044d87b2c17960a3b0a75821eceef2239ebac2c20043d7a5b053b8296214185a56850fb582bac3d96082b051d87e6c3cfa1df505fa85ed4f1095685840087af42c720a393a428566c17361ecb05e5828ec3a561e7d0aac852043c821e30ba42c20043bea0bf50f109e216146a1480ac42c7af42d961fcb0f65820ac3ed6159b0a9d828e43cfa0b832a445dc16186a61990575820ac3f366110ad82c30b4ea096b058e4482a24144215410a4058c1639d60aeb0be5820ac3d561f9b20485d41610027c05250287b2c2d9676050a7582bac1796082b0e9587e6c2c620bf50efa858d4e5a17605840087af42c720a39050185c64a4f26780a502c7af43ed6159b3102c58e414060bf4be02c7af4fff216cb04e587f2c3d9615cb0415824ac3ed6159b30bc878ac2a7660058b189d9e43cf97ff9840096fe43d96092b0fb5985e43c6216390f2085202b7f308010f5e8576c14761e7d32fc858e4147215590a4087904168252790f18597e611d614eb05758572c1796082b0f6d87f6c3f3608dd045e969e49bc16ef9850e9b3e4163a0a8f0e8e878743abe1ccb0ed28567c5c862b3111c482c5c29f61c971d055b3e6e9f2173d34cc5d3e6100216850ad79ea6483320bcb0fb5874ac3bd61ecb0b189eee42d965f798aa885202def364790f4f53de670861ebcbbbcc7af486120c03045951de6b6f20bf4bdbcd3b843cf95b79aa3c87af2d6f31cab0acd90242e6f34cd90f5e54de6132a251f0b5e50de616567048bebcc78cc3a121f71055982c5c292e14fb05fd85a1c150e70c0b4bcc5ae46a8549798a959c5e62b96) (ReplayFast.packedGroup 6 0xa010520820d4f1da0c490f1485d742d225aad0f65852ac2a36085b0e6d96bb4e76a08710a6d8f18c2e515aed860082efc2b3a36bb11da8310416421d2119b6934b42a565d2d2a76c572c121a165b0a465e3b6deda08910f18854ac2b961f2b0f0d903b6123233770f22829c2dedb1f8904ae9ced43eb608db0f658572c2b561e9b0ecd85f6c15921ef52498822f2fadb6bad273687b2c1256172b0b0d87d6c47ee73b504b782efc38e21ce30ace8daec128a0bef0aa99bf942d654e6d840087e242d9615ab0a4082b242f8215a904a8858c42a5615cb0f958786c11b673b505df856741802084905df871c46d7623b5172182514188237fd11c482fbc398216290b8b8554c7cfa7ae0b3d6c56d4107a1ef52df0822f2d75b08010fc4831242eba5aad0f6585b2c2bb6148120d68724466da152b0ae587cac10d61e1b0b94859c4108a30f70f22506b62faa09ad046d8572c3b3617db0f7a822f48d5b0bb50ada828f2b55b092b19b65aab6297e0a2d38165cab610021fff0b65828ac2956151b042d8756c39b61ebb0a4087834ba5a1d510ada8a5043ac60a590ee28202412417f2d840087e24d65a1ecb0b65856ac29020ac90ea8820f44e796b2d8fc4824ac6eda16310ee585d4417964780ae96c7ad43bba08eca696c21243fe22e4305e28dff43e3e16290f19878548919712dab48928b4c39a1ecb0ad5976542a561d2b05958572c179617cb0f6d85aac10767b94a516c20042902734d0ea8856d43d96163118ef854ac3a5615cb05e585a6c11b60b9b3166878d43de9702da76682efc936a0a4f31ca822743e3e78450f5282fbcbb9a15b129e687b2c395654d910809b962a79b1f890ad58546cd39a0ac8aee6d10e415116dcd840085b2c39b6148105f882ed439d979cd8bb6822f2b39b3f3f0f185a736c72a1f1f04f882f12a39b15f1222c587361002092b0e55878c42c820a88a766c5cb4e59a0a353d6697534149d7acd8bd882a24175a26a905555cb36ba9a7ccd052758b363aba1db10ed65f336100256910a4092334e69a1ca50f5287b2cc872151b0f2c87712919b08010fc485204e69a1ecb0ad59de34155616ab0ae582f2c11b61d2b0b18878c412a2494d05645cd361002092b0e5590d362c621fc10e44575363b4a704cb6a6c20043f121fa904a8876a429da1481056d8572c1395494d8fc4874a412521dacb0a6c20043f121fff0b65856ac2dd61feb0e6d87aec29020bb50e76823b43f820a210bf882cf43bba163105648558c2a5617f90ae5872e42bd608db0b5d876b413462d9eb826c5a74b2725bd53822892b2ff1b0a3d045e57e3610020a350b2082eb2ef1b32bf222282efacf1b559539fa91032f71b5a0d2c46906342d7a0abd18269d634c61a1ecb0fb59ec3485e24210bac6c2004fc2a1481210889c343d961eab051d85f2cb6f21ceb288a50636112a1c951e168facc14f61e7b0f6582f2c2b361e3b3d8656a362d961dcb0f6582f2c17b6628d8f3d85af4922a0abcae46c5af4157a1f890f5982f742fba390ca246ceb54c621788d857d8559ab11b16cb0fe587b2c10561f6b0acd854ecf6197f0d8f5e8766c3f3615cb041585a6c15d63cdf0f1a5ec363d7a5b792502828e43bea530d85c1879f2c61b08010fc487acc2b560a3b053d96de4785a16bd055e9843415921f5d059482dcc1316560cb086c20043f121eb30624821a49c42080b2b06c26547d66089b2272858e2b41b080105ed87f6c3d960bcb0b65828ec29d60b9b2dbc82fd4a16a16393206c2d042901440d84009ad94cfea5a2529f282f6c3fb6083b0f6582f2c2f9616cb05cd82cacb98a1480b3fad4a54100147f5aa4a96894a7ca0bdb32f097c52e7eb1ebd0f598788c124615230e9182c8c12e60b370ffb8517c38fe1dbd0a399f6d4c3ea16853f4a829bac3eb080131da96bd417b61ecb0b65856ac29021f891b5e903d4415d5af5840087e24e4ea56750b7f89a0c14de4375207a82b242b561dab0f658572c12561cab0f158a47c11a21fc13b5297dd4ad4940f5ac92872446c415f758400856ac17561ecb05e58566c3b96148106108738c3dea0c130bea9d9d4137d4375840087e243f521da904a8822f42902095d0e7185b2c3b9609bf060987b2c1796092b0e5582eac7d1a76a50fc79d9d62b3a4058ab3ac7e2416960ac3055e85af4f0aa1fa91b705c9d6f8ea52758b7f82d2c84eb404927725f1d610021f8910ce858c41256152b0f658572c2d96165b0a40964941592580905378738c18260c170b0b853ec3df61ce70e4b87c5cd76a4bb50fc75aed63b4a72d4a5dac7bc4728573b58bea939e2a76b1e19116f58ed61122362123b25f6d62e7e0c4d38da9fad29b6b1ce3170e5d6d61002092b0acd878c412821ef4acdac26f42e060ab4a4dac7694a58971b5848c87c443c62307d043c5fad610024cb50b42829bcd56a1481052c855443bf22b770b185aad63f1216cb0ee587b2c1796092b05d5878c476ea1630a65ac2004f70a7f350b7f82d2c15865255285a82f2c3a566848a85ac200429d60b9b308a5fcd610026a350ad582eac3d960bcb04958566c3b96148104008212413661e310b188554416221e510610829bc3dea1ce305ea8304c182e0a170a7d82bec3d7216870a638271c392e1467055c854143a2a15150af9858a42f4616dd04265a8d6100278350a4085b2c3d9609eb1d26937043f1e1c950ed287ee471ee169d349c5e0d6180217c1062082004f4aa1ecb0ff58576ca7aa16210f108308472861df90fc7829bc3b4a4ed4adeac305c2c2e14fb0f7d9ab52a7ab1f8936ea820ec2f960b2b352a5b75685aa16310a95874ac2b960bcb0b4d85aac173648550f7a87e3c3c6a1da5296a9602414de4ed58e718304c182e16170a7d87bec39ce6ad58e4b87c5ce5ab169d155454b563f120c492b2a50b5610021f890424874f43ca21fc104a88554415920a6f0f148738c18260c17050b853ec15f616870a638271c3d8e14670a73858a42a2a1505055c8218c2f226e550fc787224155616ab0f558572c1796))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16bd055e9628c2b36179b0fcd9fc343d9617cb0415828ec14f6147b0575879f4ee463278ac51c7af417ea1df50f1a82a6c2d361ecb0ae5828ec11d61e7d3b91c2e0c147157238f5e9510c17961fdb0b5e9f60c1166147b0be5873ac2f366204be91c54cc3b4a74232b215348e3d7a1eb32d3c82f74efd145238b4e878cc3a120c1d2491cbb7c156571238f5e82f6c3fb6083b0f6582f2c2f96162b0ff5828ec29d60b9b059596de43cfa54150f18858c43bea08d105c187a0c2bf215b9061c5d08e3d7a614327e185af417b61fdb041d87b2c179617cb0b15828ec29d60b9b0595980129f871eb30aae9db0cb6f20a3b0b1d878ec3d9615cb05e5824ac3ed6171b05ed8746c3cf61e31055e82dcc13161c8b05e2826542d3a167705dc828b43c661d09041c9c13410b20b9522465db0e3d7a1eb321a1879f4110653430f65858ac2a360a7b05b99630c157a1fdb041d82f2c2f9614eb05cd82cacecf21630ac61c30043d66098b0e4582f14145a169d0b3b9c1343c661d090eaa82e542d0a0ab3224689d4c162e0b210a7d90f82a6871f6b0acd9ec3286871eb3051d878ec3d960bcb049587dac2e360bdb0f3d878c42c720abd05b982ee46ce961438e61830d417ea1f9b04158546415d61638ab21c7af415ee159d3cc1856f439864a050f658546c3d360a7b2a2182f2c3fb616bd3c2182af2a8871ebd0a7582e6cc40978438f5991e0c101662830b42851dc7a8615190b3b858e4f7fa08eb0e3b8572c3c361644a3c1c7acc11ba0b730f6d82f743fba15cb043a8766c3be97d838f5e87acc100617f305fa823743b3615cb0f6d5e60e3d665e830b5e92a0c2fe60b93046e876ec179609daaf41c2f6c2fb61fdb0f658572c17960a3b0b4d82e6cb6f25bfca541d0a0c28ee16853141c28b4f08942838f5e9120cb6f21e7d0b2c9dc0c14723b77055e5120e3d660a3b0b1d87b2c2b96161b0b6d8746c11ba3d430405859dc128a5302bb81c7d0c2cb20a390fb587b2c2a360b1b0aed829ecc6055303bdfe871dac6071eb32881828b4936a16850a3b8f50c2cb21677353c9eff43b6a1c77051e8262c536551038f5993b84136a1fdd05cd9a9e416e60bcb0b2c825641016089b050a82652d4071ebd0544872ac3d561ecb0be5828ec39d6179b2dbc858e414720bf50efa8280ca6195803840087af4d7fa14d50e6a8737c13be083f2ffec7bd42b361ecb053d8f0b460e967fd85169c1328ffb09a30fdc5eff62b3a7d78adfec78d417e96bfda1fe8584c2afe1cff254a58ff63b4a14b2a1fec7af43d66678d0f098244c2a261d130539859cc156e090f04af875fc15fe0bbd043e876cc10e673dd3c0495bf29dfb4c3d347e5dbf6a5a21ef4ab7ec293c10021f89269e9e1f4aefa307526e085204106a08910f7a878c412560b2b0f6585f2c2b561e9b041d9a4c4159168fd840082b0c116658890bdd851ec3d9617cb0b6585e6cef2a1480abbec2004809214810fc48c1d4aafa0ac91707856ac2d7a1ecb049587d6c2db61e312fc682372aafb08010fc49e9f417b61fdb041d87b2c179617cb05b58546c29d60b2b0f18858c43c8217a905a8876a4aec97a7d8fc485af4157a17dd041e87ea42c62092b0a9587b2c2b961e9b0f6d821d411ba0a350f7a5e1f63f121fff0be0930f417fe1da524de852fcbe7a09510b18824ac16561ecb0be587fac2a361ebb041d82af410d2083d05d482f142ac61f1f0f1985a743a120a2d382682e542d0a448d196e825ba937b0c010fc4974f4177e159d11da9056418821771046097cf412a2163110ce8daf412560b2b0b5e82af43d9617cb043482ea42a36149b04ca82f1412ca1f1f0f1982acc162e17170a7d82bec2d0e0b871e289ee02be7b08010fc482b242b561dab10ce87b2c2b961d51061087f0417b60adb0eed873b4147a0abcae9ed4124435273b4a69ec7e241892703d389e85d742d7a083b0be582cac66d9713d840087e2480921481183a908f42d7a0abd0eae874a43c62092b0a9587b2c2b9615db0b4d878d48d5a1ef4a11ec20ec2f960b2b0a48878c2987b08010561822ccb1120a390a3d878842f96179b0efa5c0f610020a0135ee85c445c1e1e310b5e854ac3aba15cb0615857ac3db616bb172e5af762eba2e0f0b5e5cf763f121fff05a582254392a0bff2e4e85a1412de6ab5386291974c1ba0c490a48878c41256152b0e9582cac3d9615cb05e585f2c3fd6085b0f5d857ac2cb616bb05cd820ecc9ba09190e3c8268c106a175d0f7a822f4291a0a4d04865937610021fff35d685204e55a1551052c8558c2ff160dd840087e243ffe655d0a408554414b2163110ce824ac3a560b2b056487b2c179617cb0ff58756c3d760b9b041d85fe42ac667ad3f965957610021fff0500824643e221e310a958572c3e5615eb0f0d8236c2d761c7904d187434e76a40eca32ec20043f121fff2ece85204123261cd0f8887b2c3c6215ab0f4d8756c39b6152b0e9582cac2b960bcb0be5857ac2d7616ab0a7582e6c10761c79054487224ec62083904d1826c43a821cf9056487bd4a39a0ba9043a822f42e1a0b4caecec7e243ffe1551052c9cd34976a163110ce87b2c2a561d2b059582b243fd61ebb0ae582f2c2f9614910bfc8596c2d5614eb041d8558c151208393896854a43b720a8d0b26822f2b93b6aad0e86977b4e03a709d0fc49cd343d9615ab0564825449769709d840096c743d4a0bef2ee682ec4290216cb0ee587b2c17961cab05d59b962b63b08013ef682904106a7acd05df950743cba4d1d0f65987329a3b1f890424826f42b560ac90ad4822745c8623891bfe85c5c2c520afb041387a9c2ace7a1d2ee682fbc2aa608f1290e5e876137a1eb105d882fbc2aa6521dbd70855b4843b17030e5a5f0763956159b05ed87224f39a1ef4aa0ec3134c39a08910f65878c410b654ed0a955c0763f120c490bae9dfb487da169104d895fc4151177ed840082804189a336d39a682cac3d9617cb0aed9b73410767f8ca1f6c2004fbdb56910a40577b610021f89052787694fada) (ReplayFast.packedGroup 6 0x15950f0a87c2c2dba1628a345c7af43d6615ab05d587eac3d960bcb041585eec3c76097b0f99822cc2d26560aaa45c7d742979648b8bd19954a89171de535f95e22e39ca165304625a22e3e0e14870a7d87bec39ce1c970b0b9b7ccb9c16f0b8f5e9744cf3c27a0b0f3e8264c11657b0b8600855c4118a17450f449b3043d321cdd0620826a43e427952a685cf144bd82284f0a7282bb42dda09cd0f4482dc4ebe5710bb6f9952e2a2176b3338999b7ccb9c21c9736f0934ca9c171ccb0511852caac1709933305c2dcc15a61e7cbd05c7af411860b430f3e5282e10f6420b05e5873a45a39420b8fc485eec10f61ecb05e5856ac11362f6914e85102e137a76330b7e8285c16062fbcb805c91dc689d500b843391ccc28cd400b860082e442dba09a90ae08dfbaefe7084904d98592c2ed21714bdf9c212429520850b5f9c265453f6089b136e95362c7e71dfb19fa82fec13ce6df384de8570cf46575f38600821242dce09e70f7d82fec130e1dfb062087b442c5161f3860082124137a09b3060b8285c3c2e14fb057d857ec11f61ffb0b438531c38ce1ce70e4b87b1c154e0c410b1485ae45c0248f30bb18238c2dfa15f30b4c8c23a91e70c0104d99ddcc14aa15950b72857cca126153d3a785ddce109209bd0abc85a64579a16fd0eba827342ed216690ab487d542a7216a0aeb9c300410921ce330b98305c29f608fb0b438271c188216290f6885364417d61738ff18570cb4217e73a939964ccec6608130509853ec2dce1ce30fe185b1c3df67cf105639a5e2a4e70c0104de826cc182e0a170a7d82bec11f616870a638271c38ce1ce70e4b8765c170e1ec70f538519c2b2e60b32e599bacc39c645b30bbc82a642d322bcd062085bf4ada21d050ae1876543a2a4af10af9821343e166af10e3682ad28b67084904d98565415ca16e50b14857cca126153d0f25877b413996eb38600826f4136616b925a98d50c3af215f3054c85a6411c6153d062085bf43aea09ccae59c3004896616b925a9875e43da230aea259c3004109209d10ae8831042c520a9922a9582ce18021795052a82de42ef216b9054c8af3439c65510a399c53ec15f60a172c995acce39ce16e704f3853ec3df60bfb04838261c3bf64e32a699c5a5c3d2e1efb05fd85bec2b0e4e32ac99c739c392e2e013b195c4ce182e09170a7d82fec11f616870e83938ce89c241b8bb19c26f410260a130fc19e8ce3f8616fcad19c739c2dce09e70a7d87bec17f6090704c3877ecd86744e13d5c530ce3b8259b4ba19d054c136554338f5e87acc11661f3304c985a4c3da615d33bf4540ce10021ebd0b2b82edc2e9e08cf056787b3c3b9e4dd2b3e9c20043f1217310458871dc3c321639115985912c7a71ebd0f598248c16464752b6e9c760c3cf94dd397b4856ac175617ab0f6582f2c2f961f6b0acd8772c3c765b790b1c828e4b2a61e7d3bf198c22eda775f10a62823942f3146d38e6087312f5a71f89216987acad5a772d30fc452b4e2c127092b969c56ac2cd61469056450b4e17ba17dd14f25734e2d0e56130a7d87b0c817154d384248565429ca1e4b0a9e858a2d1a708010b6587fac29020a590efc5034e2d0e15870a7d82fec182e09970f4b9fac4d5c1475384f78e3dca76a58490b1c52d4e10920c17050b853ec15f616870a6387b1c2c5216b9057282de2caa71ce53f585154e15ca1778bca9c26343d99595384009dd243d7949538f1d96de4f5315153bb29820e2c2a7156504ca5054e1196174b0af95794e3eaa08c5061287e12eca716190bbc5594e2e561cab158f5194e137a09b30ed185e8c543d4a5386198792ae4a71f890f5987ffc3c32156512399864c18925f930e6196de41476093b0f6585f2c2c360abb3cc98286c13460bf3181d57e4e3f121eb33d4c9066494260bcb0fb5823ac78761deb0f658572c17e61c79060d8786c125245e0b6c9c21242d0e1dc70b13858a42f0a4fb0bcc9c7dac13d6171b041c94ed411f20994b0c9c7e24ed265b793d4c9066417964e12bb49c7e2414761e3b0f6582f2c2e360bab14e852a4e3d661f6505b9879ecc7327c9385e5878ecb6f16c9384d9857cc29a61fd30a595924e109209b30e9e87aa42e161edca449cf1443d1170938a9e87da2a12709b30fc38725c3ed2153d0af95bc4e137a09b30b7e9b02453de16e6a389c551c3c4e6fe10f125ac4e3bca0c5904ca8facc1472171b3e89d9784b6f15d13851d878ec2a761ecb05e5820ac39560bab0fe590782d2271de5062c8facc1471511394208304c39ce26e10a7d8241c83714e1385d58c7447d6556138b438261c29f61efb060b85b9ce7c54a138fc487accf532639905e582dcc1756089b040a905a2e8271d9304d65504e137a1dfb19fa82fec17862cf4b409c26f411f61dfb0a7d82fec182e09e70b7e82f0c3b460a12bbf1c20043d7a1ceb0bcd828e42c720b8305a0857d2e7c709bd339c82f0c2df943e3bdc29bb12fbc70869051e5778ed60a0800b6f1c7af43d6650e304a58732c83c6167d0f09829cc2c1e0bbd043e93bf417fd41e38f5e87accadc60a7d04b982fdc84e956e3be719d024d5c61ef72d0694f92d5c708010fc487af4952a1e0105249da8af9c708010f5e9638c29aa1cd50e6f878fc3dea0ac328105638e91c61ef723fa5238ea92a6f610e875438e10021f892c0182204166217310f98822c43e92085704bb827dc17ee17f70b078783c3c021d01052482524d40615b720c697a8ce2c61fd5293c9c122f2c7504904ae85f5478c217dab8b1c7accdec21d0f0ed29518c3e865b79051d858ec3c764c210f658572c1796159b05ed8266c3cf616bd055e82d7416e61fdd043a9868c3de954638f5e92e8c2b360b9b0fcd87b2c1796082b0b1582c6c14760a7b0e9587f6c15d61e7d0b5e82af4147251030b2c823442c614ba38f5e82fd43bea16b530d187b2c2a360a3b0f3e82e0c2b060a390be2853ac2cee0bcb229187f6c2bba0abcb0d1c24ac17b679910f1857a8e3d7a14f73e919da8e3a1e0ac32c4c95c8c9bd2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1eb30e86830c412560b2b0f6585f2c3fd60a7b041d8f0b4a09216bd055e820dc16ba0b7304c585a2c17f2089d15988755c476a2e430e7188e242fc60b172aad853ec138e4980a6ddc78b4a21575bb85169f9cc3f2217912eb95e6ee2a5a5a3322255a6ee12ae72bb0f0e946ee390a61bbab5d830c283770bf5061a95052bd771eb30b5e82af42aba3968ab5dc7af412561d2b293c87b2c17960c35246d5caee106e089d265d58aee14f61e7b0f6582f2c3c765342a65dc26f4cfb61d4305e187b0c2dfa1ce70b73853ec3df60c17058b85a5cd4761c8527ed8f0b4189a6cdb0f59826cc163a161d0518824ac3a560b2b0f6582f2c2f9614ab060d8546c2bb614eb041d87fc4a27615f3044582dcc147a2510a89dc7acc3be60a5305b9872cc39a61e33046b85f942c7227b305e2831143b096a3b8beb828b4390a0a310495854ac3d9615cb0ff5829ec2bd6703b0e319f3c439c636cf0529878cc3965703b8f598204cde261ca3044582dcc3eca6b98a7edc29ec3d96092b061859f6ef73623b5051685f5cb9b60c571b5d872141462092b0a9587b2c2b961feb051d829ec2cb61ebd0f59896ec5c862389058b853ec138e72db0bf18728c93020a8d0e468755c16ba1fd505b9879f4102a166305fc5cb6e38c608cd0e7187d348a4636ceae6dc2c74d9b71ebd0e42828c412561d2b293c87b2c17961fd5246dc28ec29d60b9b0f3e96de4ee461df4afadd1384eeb616e32aad5dd6e18022d911c018aaac2fc60b170e31962ac29f61c971a4785664a0560c40aeadc72bc2ac20a4ea6adc28bc2ac20a8eaaadc3004137a09b3312d95e6c29f61ce7155585c5c112e0afb0afd8791c2ace1fe70fa3852e4a17215030a3187e6414a61d0b04e0877042ad9625b8600826cc72ae1fa305598aaac39ce0ae70b73853ec15f61efb0ea38801c14ce1fa70b4b822e4154208a10a86857cc3f1615ccabcdc2c5cefd60a530b595ee6edb96631b0b748721412c27e9b05ce858dc13ee0b9f056f871fc3afe0c2d12dd8284c18261ca33f8d853ec162e16b30aa990a6c3ddd7e9bb74d825dcd4b16e9b86169a964174a0ad7054f85e7c28be095f35358834c4b760a130e5190a6e92a615650f0c82f2c3a561eeb0ef58226c3cf61631116f8f0b44cfa1cb8b84ddc124a1371d2b304dc2f2c92a5409b8b848daeafe3709bd05b38739c47121717057d8559c963609bd0f018240c798d4b1b8b7e8210c188634fcb18dc212413665beb05ce821742cba163704fb82e7c15be1c7f0ebf823cc2e5e16e9370d87a84945625bb290d9ffaadc375a1b2515972042f1e0b1d06168f034c3615a1b8a429c06ca4360c2d23f55486e180225bb05098304c3b4658ab0e73853ec3a8e0867058b852e4726e1ec1045a85e32e0370b3f041691fac4b767feb85099dfac29f61ce715835dfae137a1d470bf38a41a8fd75c813f9585e3ab7d76c6b0f5093f2cb90216e92d7587e243d6661eb37b582e942f4a14653c22901643d3e0a130a4282a44e0921ca3366c587ae10021f890b9887cc412ee15b73c2282c7429ee088917469c122b5d708010fc48204418220a110b0882b5c2c027845202c830b42fae0a130618852143946152b0ae5855ac2bd6165b35cc821e42aca272f0a4c5bdae3d7a1eb33cb59a9ac14fa09230e91825cc28be59393c2290164185a173f05098304c290a27373f4a82c5c14de14fb178f5e5ae3d7a1eb30fff859f42ce6095f05de821f4149e7845058e939ae297e14853824874ac17964e910a5d85b0ad4d76a59054f85e7c2d1e0c2d058e9f1ae781a4ab0ae35c7d4442a56c6bb52c82004174a0ad704bb82a7c2f3e145f04af858bc2dd2602b0616928ac2aca148512dd8284c18261ca30e319faac28c21da10a4085b2c3b961ecb05e5827ac3dd679ab0ea387d1c29f615fb0e738225c506179ab845c852e410b216190e3c87ee429227a090e5c5faae180209bd37958267c3b467f2b0b47962ac39ce0ae70a7d82bec3e0e1d47058b8551c117214b905598e4dc148609c10e40893bc2c4a242aac55c26f4506216fd044b8290c2bf61f47045c5fcae163a3e0f3c045bcae152241c138249aad41256152b059587b2c2b9617cb0515856ac14760a7b0af5820ecaa5655153a95c2c742d1d552b8400830043d7a41c10e3c858643e3208990a5c852044d061e7d0fa385f0416b217b50490857ec188216f10e4385dc449dd4a2b84de8e55c2d660ab325e58739c29f61d47060b822e429720a1306098290c153208630e318ec04a05717c1183b580aeef961f6f0aa9942e4511e16b2a7e5c58bcd4b177cb8e73964e429f61f6f058b8c54ab7971dc104e0859b29797403914b68c3b2a7975f1535bc85af4157a1ecb35905b72e11f61dfb0a7d82fec182e0b1704f38cc0ab3972cd904d95a72e112a1c951e168a7ec14f6097b0f65820ac39561fab20f05db2e185a440cab65cacc4182566cb8aa985acc42fa14c4ad65c20b447ed6acb841d9545295970bfb0a935cb2e3c76087b386558b2ed1965ccb2065906e2b997168704c38561c29f61efb05fd8305c2dce1e972e705a32e2df63fbf19fa5c32e9ef208b2a865c5bec7f7e58e0a065c241c3a0e14fb05fd823ec392e091717009444a8e970c01196882122b6971f1d12875ad2e3f9a47f4a5a5c5e84bee1734b8b3085c3aa6971ebd0f59828ec14f6660aaea5c3004124a15250a5085762aa971cc106205952e2b4a09a50552824fc131e14ef05749512aa29709b33225857cc142e17a3057d8519c1719764b8fc487ea41479664b8f5985eec10f64a0b210587b2c179608150ff28576c14f61fdb051e9522c16e5744b847190a02a8970b4b36c55912e8a7209b2a225d0ae489c2404b0a7d8241c182e7ab916b7892b2809716870e4b9eae4f6e224aca7c5c5c148915778b8e6085e62af1716870f438261c29f60afb0f7d8305c172e16e712ee8204a87171f650bb28237498116d8b8f599bc2cf3c20b430f99822cc8d160ad30b4982dcc14f61e7b0f6582f2c39561dcb20f05ba2e1092) (ReplayFast.packedGroup 6 0xb170a4b853ec17f616870543858a43ae21588a56bc316414724f870a7582f2c3a565cd78400878c42c6215512a6bc7c44290164d784de9a61cee4e1d4305e187b0c2dfa1ce7057385b9c3dce09e70a7d82bec3df615fb05fd8281c3e0e1d870b2385b1c3f8e08a704338239c2a2e0b1704cb8211c2a8e15c70f1387c9c14ce176705cb8261c158e1fa70b4b85f1c3cce1dfb20339285c3d1e1f0f0e4299a5c2d72088f31cb85794a0ae1c8f062c828e43ed63eb30f658306c2a3648570a47876142aa61dc50e69872ca90af0b650eb29be5aa0af09b3048a878cc2be60a530e595be5e3f121eb30e4793c5c3ed61ecb0ad5829ec15920b730ad48222c2e296397bacb85e14291e4d9712398723a9b2f1e332ea55d65e109209b30aa9872cc10661e330af987e14c9161ce53c4587d143eaa1f290a789904418a235430bcc59a5e3ef20c010424826ccfe2e155339e3872cc14aa08330f19857cc3f0a788b0fa287ca429e216190b14831042c722a2f0ad485f043ed61ecb31fd5fc5e922e148eaf8bc5f9417ca4b16a78bc7af4b1b20a391ebf91c5e3f9609590415854ec3cf94b178fc487dac29d61ecb05e5856ac2bb61d2b0fed82b242c621e310e9498fec397a1d51051e5245e3f1215653d4c87864179616390e9582eac3dd61deb1f59872e42f727a178a48858c42f520ac8a50bcf144656a56673b73825942b2a211f0a429479ce82f1785340b82ebc11de71a712398287ad02f7fe70f579c69c83320b6f0ef28facaffcf1eb32ef38fb3c2c722a2f38d398e6485361f6b1f5987c44292209af0f658cd3c2fca0aa305b95779e8bce08950ef287f943c325f9330c95179e100229fb1f59858e414721d1925dc5479e3f9e211f0bc29c69c185e1de51efd9339aedcf1f550af29b99c290a54e70fe7820bc2aca4ce72973c24ac16561ecb0be5829ec293632b2a673c58c416a225acaa73d639c5d9e08ef0ab29f192b1cf08493eb3858a43ae215893f938742439ba1715044583134b6ce4767193f87eba8ecf419925498facab6cf1eaf05b7873bcb5965ac7254987a8c4f657d6786008212413660b150f0485da43ad215f30ac48294ce84e17710a86831042e42384904f182b8c3d996e678aa987dc4bca61cb2ab33c2124136642670faa874542a2a15f30b1482b74c4cf1d713f935099e1802159513f783104298215890424826cc904e1e090e8482ae42c521dd90f72992642be5406786008237c3a5e1d8f05968f144509e1c8528d3825942b2a4a27324985e1415de59a713f7831043c32429b046082b04545e1ca31bf782a442a7d59a784379c69cd2261e1eb8d3c74248e2551a78600826cc3eaa15e52a5390a9c188214c10e60856243c121d090b8a87e142ee608330ba28534c396542a78600854242e4217ed040e878ccefe554a78424826cc3a2a15150b0a857cc2c521f850f0f9a09cde4e0aeebf93c3004583e09a8b793c55947d665298bb93c26ccd44e1ce7057385b9c3dce59390a7d82bec3df615fb04538305c2a2e0b170f9385d9c130e16970f3385acc15662e430ec782cb478a22b8f2093c20cc3c663dcf0a698542c3c161f550bf18738c2e2a1e0912d45a89e6ffa59c6a513c2124136615950a7287394eb8e16290af9878244f5174278a6e8294cee5164278a8a87e142be616293413c55c4f11548278424826ccaf8e15950e8a854542be61629052987e8c6db957c78424826cc3eaa0ae50b72858a44dbe15f2b9e3c26cc2aa66dc70faa9d71c39ca384eb6e3c21242b2a209ebae3c212413661f550a7287394d7c159c78626907ecf18e1d8f0f478563c3e1e25bb11c482c5c29f61c850e4b9641c2fc61ca32d63c2a44e09231ff13ce824ac2a566387355a87b2c2b961feb042d828ec2cb6090d3cc35e31e78a25bd535c39ee6c47122ca51b5d82c5c2e2e1f170a7d82bec3df61dc70e4b8209c394e45870a429651cba8e08010f5e8535415aa21c8aea3d351cf28e152ea6a3de51c3f5e1cef24a99a454e4a57947b0239851ab28f1553108f87dc4f7fa159510e75851e3d7a1eb30b18824ac2a561ecb0ae585b2c3fd6085b051d829ec2cb6090d282387f3c152279870e5187a8c2d4617e305b9879f438c61f4d0466820542ff245230eac830baa08f5b793fc35811ec70e709b0fe75fe1ee0921d2b05e59ea629f0f16cb0fe587b2c10561f6b0a9d96de414716b87846f874bc2a7e1c85384d58e1eb596092b0a9587b2c2b9615ab042d8596c121a5ffaa2c3c738cf7c9798785468b1f4e60d69878511831349b7641fb1ef495a1c2dce2e430f7d8763c130e65faab43cdff4f50e5a870ec75ea1e78a279faad43c7e244b76238928fd82c5c3d1e158f0a7d8271c392e59070bf18728caab64381044787c14b596092b0a9587b2c2b9616cb0ad587fac10b60a3b053d8596c121a5ffb2c9282b243fca0a913983c20043d7a1eb30e4682a34106a1fd505ae852043cfa0b7305ac8598c2ff159078f5e826f43d6609b30e318238c39c617630af98223c2dfa1df30f8296b2c3dfa092b0a95874ac3d9615cb05e585b2c2b561feb042d828ec16760a7b0b2d82e6c121a1e7d05b982054bff617f90b4182e0c3b0632a304fa57fee3f12268305a8820d411220ac90bae85232f7f70c0104de822e429721cd90a6c8c8b2c7f708010fc485b2c2b565638b6fdde6ecbeb54dfb8b5982acc3c863eecb2fdcf144b90223d2bcfdd7204509e30290f838d4a4e5a951fbae408f144557541fb851699ce4f73659392dea8763aedf708010fc487c043fc208110608828442c2214c90aeb854dc2a0216490aa49a6ec144650fb050e87874163a0837062b88ed45c865c811b7e543ee3d7a1eb30a42931ec2fae0c310495854ac3a560b2b0f658572c179617cb0f4d829ec2bd61edb0b5582e6c10763c2d0b5e82af4dcf65ebb0aae82dcc145a0bdd38268315c15120aad20bdc7bd417ea0a83043a5b9ee3d6608dd040587fccd731667b84318300410920a2d2e6999ce4eb767e733dc287e442f2216291bd6987ca98f7))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e9ead0fc26f413666f6f0b7e8794c903e1f17044b87bec2bf616170fa3822e42e7209990a819d3bc470217e2a40fc26cc5fe214b33d37830cc2be615a32b77822e43a8e0b470ba3853ec15f61efb047d87fec2d0e15e70acb8585cb9c217e305168738c399a1f4d0f4f856bc3e0a71ef0f81858644d1d71ef86008212410da14b50f85831043dca16a10584858a2addf0c013a7785ce43a8e0b470a7d82bec2bce15970f81821b4f5a21f0b0e9085654495d74ef8600858642b321485134787a7c145a14dd2e708da3488160c170e9085654695d6f6f8400830041366163338b7852cc29261553052985dbc2be609152ee699f84176214fb04038751c117217390e608586417c21e450be08ba6c2c35716f860082c5c112e14fb0afd823ec3bce1f473ef8822e42e721d752aa55e9be137a09b30b599a1bc296617390619858cc168e15f30b7e82bec39ca15a30af38565c3e06086d1e3e5a1be137a155304cc941be5a0614b2b037c55949f15406f849582cac3d9617cb0ad5829ec10765c8cb3d7d62c4471208970afd87d1ca75e1ea12b8754ebe297208b9285c9efecee721485040082c74291e1c8f0f479935c111e1da10a30855943bca7780b0d7c2c743b1d41af84de8751c162e14b90b5982acc16062f10b357c5c243c3a1d1d255785214d95d4aaf8e658b8043f7e169719a19f2be3df616fb2e405b2bec59e1d0d345787efcc95f598f36c797a3c14aa438eb457d553c3c7e73cf3797982be13ce32b53f97c2fecbe5f1dfb2e405bcbede9e1ea12e4085d8415c208fb0e7d85bec13f614fb057d87bec2bf61f070fe38749c114e17e7060b8211c172e09870b4b85f1c78a247cf39179d8bc3eaa4acf33e78de04d6825acb0eb75d8be13661595057285b948e9615f30f1e8238cea9d722f85488fdb42a5615cb0435857ac2cb615bb0abd99f3c3eaa502f044f89ecc16ba3e930b949853aa05f1d090ac4875c48e9659cb0f1e87da42fc61ccd050959f3e2bca52e6a3e7c26f43ee2211f0ac485654dd9d73cf84de82594899e5c81047d85bec13f61dfb0a7d87bec2bf60bfb0f8387f1c2fce09870be38279c78a248cf0fb885624dd9f1d090fc285d14118a1c9904cc82d4c2dfa146331d852b3e2fc677b10bb18ec02c59f5ccf2aa7878fc999d5ccf8a9f907ec3f7d4ccfaaa79433c157e70cf2267ccad47f5e33af285c9233e2aca1feeb867d7d3cb90150cfb7a797204b31e0abf2fa7c28b4f7096f4f84008cad46d763faf2f588cebcf7f608b90eb79dce4113e1de529738a7ecb9ae5d4f8a308768429014d4facc79953aea9f316d10d75553eb31e409ab2a7db63cbd1d454fae408b3442d2d594f8ace9026ad29f1533044e9ee6c476a6dfab0a7c7e2412560b2b297387b2c2f9615ab041d82b2410d21cbcbd27c7e2412560b2b297387b2c2f9615ab041d82b2410d20abcb627d4b9cd8714c4f8f188cdb411223a5eb227c54b487c5444f8f5e93de4473e72cb0f99828e4a09f0c0336e95813e39563fb50b555fe3e3d7a1639051c9636416324716abc7cb90c4711678f8b4e8a13a8f1f742724bb5ee3e3c660b24adc7c2c5c3e2e14fb0f7d85a1c394e46c0a1c7c5e5478a25ec11bfe5b63e3e0e0a870a7d82fec39ce1c970a4b8aaa2b31f5c81047d85bec3bf614fb0f7d82fec182e31beaf47cc0a417121509129488aa45551668f8400831642aa22d1ead47c300429821cc10ac485d143a121f84a147c7dc429ca688f32db8739c2dce14fb0f7d87c1c114e0987108f5a23e10922e4316528dff444a21588a047d7b04cb6e23891bfe87c5c78a231eeab87c300410921e1d058e916dc3c2209110a888775c3c6e0a8104c087724186e0a570a429b3dc2fb26ff732db8739c15ce16e70f73853ec15f61efb0afd8201c3e0e1fc7045382c5c132e15470ae38789c2d2e17c7300797bdc14aa0be90bf09903c2aa61f7104628a3bc3f09640f8fab85e14e3ee1f1513398535ce01f1e330e8485492c01f15e50aca85e54dcce71f6b7fbcb90c471236bb165282c5c3e2e08970a7d87bec2bf6094704e38771c2c4e1ca7060385f8417d25ef70af285654e3ee1f7112be85624104a1f84b8fbc7d5c92a6156505e58226c6df55ef78faa82594cdee14d7257b885cacdef1e330e84854942b121d450bc252bde3bca6b13062c8facc785a0a393e49879ead9ef155705118b90c471236bb2dea8b294162e1717044b853ec15f615fb04a38271c3b8e16270b938779c392e1d970f638209c3fce15970fa391edc16ae467728bb8535c3f0a1de53cbb87d5cab6e5acb33fe87f5af2ef09b30fb89e22c92ef15f304199d12aa2ef1e330e8485494891a17850f1c8554c3ee21cc5052a856228cef15e50aca85e54136664770e84824542b1215f30fb89d09c3eae15650feb94b9cb595647784de826cc2e2a1773052585f8c182677b704be93edc12f21e390aba8fc429f6f0a2d0a315dede137a16fd05ec9d1028f6f09b336f8857942b2a1d150b0a857cc29ae1f853a13895f43fae1f573824956de2aca3dfab2dbc8bd4137945b78fc487accc9ae179d0fce8737c2f660b8f0b5f93adc165e1c85235b53ade14462e4311da8dff4a3f546b78bec9aadce66d5ab78f0a9bb5ad56f09bd3b9b82f0c3d8616fd0e7382b9c2dce09e7195a853ec15f61efb05fd87c1c3b0e08a704cb8551c2b8e0b9704c382b1c2d2e1dfb1e289599aee6f2e4311c48daecb7aa0b170a7d8725c83f64586b99bc200428de74370ea18730cb6f22e4311c4828ec2a762ca51bfe82c5c2e2e1f170f65820ac78a214fb057d87bec1256161b05ed826ec3f961dc704138729c3c6216310e5e82e4cb28e15510e4a85bbc29021d190b2085512e86f75d7221b990de95ae091ea21bc78cc3a127bd7058b87c5c292e14fb0f7d82fec2d0e1dc70b138729c150e3c510a928847c2f097bd784de872cc15661e530f6185bf415ce32b5057d8551c3c4e6fe105925d75e137a1795256b8247c3c2a1e330e849bb5ca0ae1cb3055985a5c3ca61ec331085bb5e1092) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17cb0b108216c3ab615db041d87bd43c1a0aad7020822f3b4830b9b0bcd82f2c2f961d2b0f5588a7be483095d0bea9aa443d7ac4410f7a8566c3b36179b0f658572c2f96175b046d856ec3d560a892edc87ec43a5a73b50afe85e4b88831ebd0541820043d7ab0410a4085ec4112236870f1882ff46dedb0418400830842c422942f020c20043d7a16210fe082fc45a9a9581051e67e061002878105fa828ec146a1ecb316285203af031fff0f7a9d6d54f030c350a4c91ff30f0308010f5e82fd43bea0a35061a852042f6a1e7cc5c0c207c11b25b7ed9c0f8e0439964f7ec9c0c54b4d865e381cec093dfb4703152d2d199b7cb0703154b0ea5872542d2abb00cec0c54cdc502b5814a40ab2043a86a480dac0c5f65cb027c6acac0c520c5281e5818f5e87ffc3b7a1fbd04dfae606956216952b4893a44937216c2e4c0fda05e3018981841e8bbb3e30339bf17df82a245dd216bd0bd882ab4edf98181bbc583003fd0309b30e7385b9c29f61efb060b85a5c5b020a12fb40c72ac2d561ecb05e5829ec3fb63c2d312861a062b561fab0f65820ac17b6097b1e1682af395036c930b7e62a06137a15030f3c8518ba5031d471c3685d1bc503172d7a40ab2042fb27c6b0f5e876f4e67d9c818472872642af1ac81e240a5204390a50e2fa40c750c1446a4814a40d87fdc9031695255869206390a4e90e240c777c125e1c8522066e206136615f30a6e9452bd1030b170f8bb220629f61efb0e4b8585cc895d081844e8acc4ad9616b3050982c5c2f4614fb6f80c26cc16ce1c971227857cb9e0308013182858e414725de30f5585f2c2f361df505fa87884c819bb018f5982dcc53f60a7b0f659ade396031ebd0f59a54042cfa16730f39852dc2c1e0a4f0a5f87f348361bd018e3082e8429019d018fc482324edf5ad01840087af429aa1cd50a4f8ee33aa030a830f3e6540610021f89788085cc43e6215b70a7b852243f9a16ab05e5874aceffe3f6cf880c7e243d66ee010bce87e74146e0b8f0e9f852f43f9a083b70009e883dc031eb37300855cc2a6e1f8f0b9f87f34affec800f300c20043f12b4010f8082044142208c90fcb8595c15ae17d70fe693ffcedf615a50f528255c2eae08850ab2878642f7209eb0af587b2c2b960a3b047596de42c71b401e20087a7c2ebe65b0f200c288c2b4a694ee200ee0043f9a55ff3dbf6e0073002082d2bff6600750021fcd277f6a006105ac801921f8fdb3100368110f3e7c0061326169329a57400616e61e8b1eb47800610021ef70e6f94f9417b61c6105d08ba6a9fff1e61062b5dffe3cc215b6abffc20043cc21f8f052787a3c2b1e14610ed085204c7ff16cb0ee587b2c17960bdb05d5879ecaa2955ff8f3082a3acbff1cdf367f517fe2a6e1f890a64852dc3d6e17d705a59bd82c3ff1caf0f9782cbc3c5e1fb73f9553bfe2b6e0b8f29af55bfe13661ce70b7387b9c29f61efb0afd87f1c130e16970be3857cc16a66dc6b67fc7bdc10fe097f0bbf94f94ebc21d3ebc7fc2124136615950bca824543c2a15f30b1485e8c80155f7f8e878793c9eff3c7f25585ddfe3f120b4905fb9058429ed7b7f8a428d67ab6ff0c010fc4826f43d661533311f971fc2f4a14653f2f8725c152e16970a7d82bec3df61d47060b82c5c3c4e16fb05e385b9c117217390b0c87304d0de0c410bc2874843a4a1e250b19858542dfa15af0a8187c148c3e0a12ae3fd48fc933e795f3b2f9cefc917e0a370f7b8737ca7ca0bdb041d852143d9617cb0b6582cacb9ae16310a37879442c2a77e12c58822748bbe14fb20d75cefe10021f89255f822042e621f3105fb8583c3c0215b70444872ac15561eab0f658572c2f960a3b0b4d85e6ca47e1ebd24cf9d97c3dfa423f0f3e874343c6a1ef5054182fd2957f08010f5e948fc933e765f0f7e9e2fc29aa1cd504eb8277c107e284d0f475e2feaa7e76fb399f99cfa917f09b30b4c82e8c2e7217470f7d8585c2fc61ce30471897bcdd61673fa11f91cfe113a41fabd9fc552c3a9608950e4a9b13ae67f08010f5e87ffc956216951e0695a443f7a413f2748554fe10021ebd0fff852dc10fa0a4f255885a549d225691209fc5b0c3e7608bb0a5d872ec3d9615cb05e585f2c2b561f2b0e9587aac91626f50a91fc227441d5623f8ace9553a847f0c010424826ccabbe08b90ea382d1c2e8e1f470a7d82bec3df615fb047d87fec2d0e15e70acb8729c2c2e08970a5985acc186615f30ad185f8c14261f4d0e669c7bc3e061599062085a84144a0b093805858a2abbf459f2d6f9ab7a8bbf0c01044e8ae3c3c6623b5058b8225c29f615fb0ee38589c3e8e17390e6082664188217850e9087492b5bf159d2cc75ab7e10021f89266f85cc43e6215b70a7b822245d1a3f6ca66fc7af43ffe535f2c6f852dc10fa4e6aac6fddbec956216951e0685cfc3d7a1eb33f958248c16463f6d0548854ac3a5615cb05e5857ac173614790e4a902c2a6bf1f8f05278315c2b1e5d5f9fb69b57e12560b2b0f6585f2c2b560a7b35655e57e143a554f058e87e3c149e0c570adb82e3cd30d7e5fab8f82874aa9e0b1d05475d97e137a525f045c8751c3e8e14fb0afd8739c112e506ea92fdf87c1802084904de826cc11f616870ee38589c39ce1de7227085bf42c664e0b0b8b8225c15f615fb0b0382e1c2b2e1f470b9c87304188217210e908550cc6221d2505b1856542f2a1e150bc282d142be674270b148726415ba3adca2cfc20043d7a1cd50e6f8c932933f0c0104d98554c14a61e530af9830cc122a67e10a7d8201c2c8e1d47045382c5c1172173905598d97c3982159d0fcc9627c18820be11d809432c126263b10f3c87d52b13f0c0104de85c843a420b250f138249c15f615fb057382f9c6cee20e0ab8fc7e243d6609b30bd28219428ca1cd70f3b8527cf23e15530529857cc1866091533f0853ec162e089d05595e47ea23e08b90fa3857ec112e6e1ea88fcd97c9b764e1f3f0fc53ec162e6e1f8f19852ca9c3f08fb0e7397204b43e0a8ea30fc28b44d1e) (ReplayFast.packedGroup 6 0xe0918b7f8288c2d3a4d4ec048c7e24f4fa0ac8df88c7ffdf7c20a6f0e8a858543a3ef61105a5872542dfe0a235a8885b2c13961dcb0f658572c1796092b04f58566c17b61f3b0f158266c17561e311fb685b0c3e2214910b9f82fd43bea62c5359696f94d19667392e409cee36a2308010fc4b24442c621e315ff087c442922148105648308417560bcb16a6724461002092b0a95874ac3d9615cb05e58546c177615eb16a6851e43e2214810f1082ed42c421dd30fe27d84610024049183aabf842aca176504f7bf0443a866df3342482fd43bea56ff0495826fc3d967485051a8306c2a3614810ec2858842b89fc11f60887b2c12563f6d70087b04610021f890ad582dac1836151b0564876157fc2152b05958572c2f96156b0af5820ec157a0ba90ae285d6414021499043c82a45c023173f0516bfa04d1965c812a5c6ff86100216310f1882544a9adafe184ca94de42e36149b0e4d87b2c2f96082b0ad582cac18763874fdf0daad4b9ae092b0a9587b2c2b9658090af58ed73e7c31f2f0e429b78c3a86527532db82f0c3d861ccb0ed28739c15ce16e70f73853ec15f61efb0afd87f1c108e15470ae382e5c130e0ac70b4b85f1c78a2e1e120249a1243a560bcb58f0c2004d9ca50b50a4078786109209b3044a87254d9ca78557c708565535c20ab931e9b838439ca14e50537857cc2c5214e30a828f5ecc9320b6925298776335c31f890424826cc15ca16e50b14857cc2b520ac9207a85cfc10c69ce105378538c145a6c08ce70c20049e8a14810b658272c3d9615cb04958206c2c6243950f2892b4c3a3df8e1d47097b0371c350b504a882f2c3a561630d470c2124136663d37070829bc3a2a1615321378386d56a70c4d070c20043d7a1eb30fff82c1416aa0b95062a8795566c20a7d04918548c164609730ab9823fc130a16850f97829bcd56a71b52e6b85204125615510f659a34b66c31fff7eb085d3c119e15cf04c291034129dfd61f3d0826142d0a856146b082e9410bed960c6b0f79858902ce615f3091034115e0aaf0b17a99830ac31eb30eb98737d9541d9618fc487acd22c217a50fd285194293e0a2f2c469331322c3de616240b39857cc2a661220682abb7cc3440d0b977798610021ebd0a6a87354bff9ce61844a87254a5ce418d267387f3b2cc31f6b1fda853ab4cc38861220687c3c3f9e4ce7049582cac3d9617cb0ad5829ec1076169d0b5e82af4aa2a75910a97874bc145ae46132db96f5447120b170b8b853ec15f61c970ecb8565c5fb9e46184d98739c15ce16e70a7d82bec3df6099705cb85a5c8f1dc8618f838562310c3440d0fe785abc99ce307526e0824ac2a560b2b0f658572c2f9615ab051d87b6c107667c13d0585af4157a9f8156d079e863ffe1c5f0bef859fc881a14af0542879bcd56a5cd73d9f824ac2a560b2b0f658572c2f9615ab053d87b6c107616bd055e95454eb22ada1a1c5a36839b4323b52e40636867aea7a4efad0c5a74ca9db5a18fff85c25a3421c5f0bef859fc11fe7c6afcd0c52e4d0b208b8ecd0c7af4f22a17d53d6087bd413fad500f8d0c56ac14f67c14e8d0f1a85ad429ea15f509f1ac2bbe0c3f52506fa863c461cff525067a86174a085f0f2fb62839d431f4f04e782f3db141b6a18f16906e3ad430acf0bcf851fc2afe9120e350c7acc160a09850b42a2a843ae61cdf043fb2a86881a0b2ec550f8a850542174f0f679ee34129de2a18a4f8277c781aad00c150c7af43d66d4a10591855cc95620a6f0f979aad4112a1c95386275287c9421c9f646079286f71a9480d250f6284174a0a9f0bcf8517cf8d5d8a18600826f522421fe9040c828642e9e08cf056785b3c3d9ec9810e67b6c8412960b4b044a85a54785a69cb41c0906342f9e0a7b0ea78750c129e1ecb044e82a9439566ef1336576c873a421d435510b6084129e17cf0ad285ce4399693218ea387d1c29f615fb0e4b8225d7a4309b3044e8ce433a43c6210be782274399641112a7894f2c299e0a2d5c908253c144615a57440b648372431c853dc67648656620ab30b598304c49a615530e718753cc0de154ec890f588439be53e505ed87f6c10761ecb05e585f2c2d9616ab0595a388639120a890a428dd33ac43f22105cf82b7c38fe7c6ae310c7af43d666d8b3f386e8862d7a0abd0aae87574f5a5aa21adbc9ee342d2a54f0f910c20043d7aec210a6a87354293e09df0f7a8566c3d960a7b1e16ab403d843e8210abb87fdcf8d58c218b5e82af43fba8980ea10c28ec3c761ecb05e582f6c3cf65ebafc10c772c7c025a8cec10c2d2ca9e27a0af410c7e243d66b3810bd287e9410ca14650b6b8727c3f3e1e490ea487ecc38e67b7f04a582d2c2d2a1d5f646085f64144615a568608567dc7821ebd354885b2c3d96092b04f582a6c2b3661cd05fa8fdb43c6a0a030bfe87ee3c7831ebd74e085b2c3f961ecb0415824ac3956161b054d8566c2a760a8930e69594d73821ef50541879f42bfa0bfd0f226e7063d7a1dfd1fb697b83d383cac1040087af5b4828ec10a40820d4c39a08910f7a87b2c3c620a83051d854ac3cfa15cb05fe827f4a2f18ec18f5e9cd3560821ecb0f7a87fac2a360a3b0efe879f4e6f216830a41a2e042bf215aee560c20043d7ada41666087bd43bfa9cc10a40878d42d3615cb0a9582aac86999cc18400825043a8259cce660c20043d7ab041054185204c39a1ecb051d879f417fa09fd4c609c5e4155598c18e4482a2492f2374ce460c28bcb11a73c50ea1b3c03a18317d90511a0d042d9609cb0fe587b2c2b96082b0495872ac12d609eb0acd82f6c15761ddb0a9d82a242f621fb10fff858c5d682d34153c082fd3d683095d0bea822f4f83a1ef50f26828f3a6831ebd6bc082a0c3cfa0bfd23dc60d063d7af2410f4f9aa45b482a1410e5582aac2d561ecb0ae582f2c2a360a3b0af5874ad52821ef50541879f417fa09fd33f86a50610021ebd061a828d43cfa14810b41828b4d489a1418400872241512374d0bd8824ac3a560b2b0a4087b2c1796))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa9705598554c39c60a130a7d82bec3c6608630b238751c2a8e0bd90fcc85ce359e316310f28b9244b9ae86810bd7857749b69e4f1e47882dd5b1e2b8f14938a63c371e34ab1052b763c701621db6cc78e6dc4881a61ff0f87723c62e12b3715078ac3c6126e1df70ebfa6dc57cc1a0f1f5b8a7dc4121ee2b12206bcdc4161d9f718f5e87acd36e2fb710f098244c2a261d1305de821f43b6608732b7e872bbf6e3440d7158bcdc42d5d9b718becad6c3d6e30ab7715891034136ef3719c699c13366e308496938b95c418520ab733c29ee14ce720c17050b8585c29f60afb0f7d8719c39ce1c970a3385d1dd8e1e5718424826cdd4e2085d062e829742cba1d7f0ae4a85c42e5ede710e9582f2c889e1f7f0ed2a59c342e315e104d291d657262f6716f38c58c4b9ae1e510e378738ddd6229f6fb38fb2c43d7e1f1d187e659c63efeaeb10eceb5ac47c3a7b3976588a7dcb9ae1c6ef538dee1514e1aa718bdd8fed410f58a719f0eafec4ce71b2719dae82b23a4e3090f6fd8649c701620a4ef138c7944cd1e088f0e71874149822085904319454bd8e30c010424bfec43c2209110e88a81c4136e8871061bbb2c590e209a50af08a2644dda15dd4340b924390e3edb10aab621c6137a099d049a87fd4783e1c751b88681c63b4a1d9d331c9f763ff633e1d5fd8c2a74f671dfb1860082124396216b10fe499ce5d1020c17050b8585c29f60afb0f7d8739c392e15670a43a02c43b6eadb1043baf6c4133a093524da859b412da0b0f0f2e8524c4eee72caded8c5bdcd76a0b0f76d8d3de4b131adb184d285784153a2602fad8fb2c54561b5b1c458b52c54b6296d14ee8696c6109209b34b58ad2c418ba165d0ebfb8ac56b4289d10fbf85e3c167e1ccb0516b5ac5d96216310f289735c38de1ce30609bbac64c3a1eccd758c23ecd02614fb0bb18305c1825d6b1c95887afb2d63084904d9829943cca095f5ad0a27442d1e099f0516b8ac416be1ccb5158bb2c43b3e92b18a4e9ee6bc563c351546868ac62c621e515e589735c3b5dbcb18e718541444fe0c12f658c24ac16561ecb0be5820ecc4a1b4b1d858a52c3a963083f6f30652c63d7a1eb37f988784c2a2696d105ffba2c495620a4ef458f22c4ba7a8230e458d88fc177d88b18f5e829f56ca1b0b18f5eb82c42cfaef50f058f7985dea1a0b18ab2877947bf580b1921f88a7bfe63f1315b98857853e63162d2e658f1459e630a9d149e63cc772628330fb98c24d4ef09b731aeaf858b4c7e636cd7598ae4c42b1e243f2da5854fded02229ef598e0cc42b1e243f72489735d0d021faf0aee8a7dc53dac33194878305b06636785339c8305c142e16172adc853ec15f61efb0e738791c2e8e28990a5ca94c6fe72362d0fcc874d41019b931b9588305c2c2e14fb0f7d8739c2e8e5af0f898d757dec62092b059587b2c2f9615ab053d820ec2d7a0abd248aa5b452c62a231731882afbec6316310f1882c454c619631cb68ae0c3cc63623f0a9f698c72da208010f5e9a1243e2214817248aff8418420bab0f7a82f2c17aa1dfd16a68220d5ba1a23185169c1350da182318a5f828b4c7e667392e408305c2c2e14fb0f7d8739c2e8e7bfb2a5c852e41172c4318b0c9dce410b23666dc18d7dfc95620a4f32d8aa0c6145a63f3339c8305c2c2e14fb0f7d8531c138e1ce70ba3999ed2fa2092b059587b2c2f96083b222285af4157a75910ec765f462c621e310f2882c4410021ebd055cb92457fc21f112e6b82eac2902088f05e585f0418427bfb21f88b534f5a21ef50e6c856f55ba19dd18ad282694befdadd1f248856ac3d960a9b05ed878d42d7a1e5d17768222d73a2e9d132d86e747d3a20abf4ce8c5a74c95de9d1a329828b593a3500b04266274610021f89183fb0744dabe163119b6b034383a308010f5e85204112208350f1887bd417ea092b203782a0c3d961e9b043a65b4616964049183aa3945e5a186d1851698fccce720c170b0b853ec3df61ce70ba3a6d43e5a308010f5e87acd86a2a8d104898544c10e6d8d10b18878c5c9221f110ad5876ac29021ecb0ae5830843aa21fc105ed82b6c3bb61ced3b2582af3b1a31d2b05e5821ecfb21a8d1bd059a12417ea1d2b05e5821ec3d7a1e7d0401822cb81a30c2104a887bd41592372f30d167d462b961fbaf7a8c252c2aaa1ccb17009012460ea1c970b4b853ec3df61d470b7d85b9cdbe68e514da8c7af5daa2087d61a897dfcb9027bfb0a5c942e45132773970a870d463d7a0b433424877d43a56158330d07b5463d7ad5512e4097dfc95620a4f74a8755463d7a7bfb0a5c942e451321619042c9dce46ccee15174a8c79f4f416684905fa874ac10060bcb043d822cbc2a3089f0ff7875bc3bca15655f28cf7ecb9adde51840087af429021e7d3d059b0531ca30a3b2ae0878eb6ca31ebd0f5987ffc38fa1e2304918548c3a460b23059b87fdc3d9e145f0eef871fc11fe1cff0ede87ef4176614735ad0a83843f1ef3e10bec82695a122d85117008725c2d2e14fb0f7d8751c2df616e72e409b7ccf7f6b851fdf0829bbb0a308010fffb5645b722092b0a95874ac16561ecb0ae582f2c2f9616cb0ad5857ac173614bb041d85204c76a173f1daea0244169616ff0b61828b414460bf524da828d4137dbb918a4e982bbb72316310f188794429221f897ac882b2416a20a6f0e7187ae5c9223f6d2608937042e7e14fb05a5828b4182e16ff05118304beb23080118ae82eabab2308010be082805d3220b4b0b7f8288dc1220a550b4e90e3bd3234049183a87ae5f7c20a6f424887b2c2b56e4910a95874ac165615cb05e585f2c2ad615eb0f6d821ec107616bd0f2e8ed75f5220a910a3c821e42aca1498fd48c5cfc18021f890564823742b521ce3051698fccb9020c415e488750c14460bf50b7fbf246395a08b2de48c2124b9960c131e28858a4142e73b905c8825c415f609651456792463f121e315ff08add30923092b3162858c47eda1d430f2885cfc39c60a2d26088b8641825d0918af287e557e21) (ReplayFast.packedGroup 6 0x99a964d487e14f71e0acaccd4c26cc1416160b0ab6726a613660b8b0ec583073635309bd04d985c8c3e4614a30abe87bfc2b7eb8a94264bc8a43ee215537a54aeaa43e0e08870543853ec15f60bfb0ee38209c292eb228dd54c30042b1217890a84b4aa429f608070fe391b4c2fc1d2a98600823ec3b8e0c41056096a3c104e0a27057d82fec2e2e1d670e59827b412d9f4a98bca8f144b71e168704c3853ec3df61fc705e3ac8a371530965052a85655565215ef77c4a3ca4163e1d090f19afca43e0e14fb0ee38589c2f0a700edf94c56243ae26d930a7d8201c162eae28c794d2bddef12166f3fc78750cb6f217e3051d8305c3d9614fb04958271dc7121630d594c7dc42aa608e567e485a1c130e29fd0a7d87bec100e1f070b2387f1c162e0bc75714a06043f0a14c4c694c26f41366d3c90b9187c8c2e6e080f0f7f8213c2b7e1f3f0e6587695285214fb040387c1c3b0e1fc7060b82c5c2fc61d434d148259414aa1595571482c7ddf12f3c8d714c30043a121e33176985624396617710fd685f842e420b21040e82c9495961f66cd14f08a4130e1efb05e3ac8a5e4539cc90af76c8a63ee215530e59823143c661f84e114c300410923c511af6ad0a42a121e090b4485f842c5208c11e776d0a62b121f7159e4650a611f616870ee38f14567921f710aa9b3f25c05208c50fc2874243c6615890e5982a1c17f61496f014c2124104e0c27057d87bec110e17871af68562547122250e7e4c212412ca14e50b149ecfc3c1215890a4382a1c3df60bfb0b0b8525c2fc61cb30ea1878cc163ef3c9d26494a636793dcc90af774f27c392158f0edb8793c14ae1ccb326b8765410aacf890e52bbe24391ed6c975648750cb6f20a3b0a9d87b2c1056092b0fe5828b4ce721e310b188305c142e0b110a7d82bec138e1ec771387872618029ac905c0826dc3996bec98ed295c3bbd9308076764b8c23dd931f0736c7b3b2629f61ce732db7db2629f608070bf075b27d5924f16cb64c5a1c130e15870a7d87bec17f60c170b73921233593dcc962647ab263ed608eb0a7597c5c3d9615cb05e58facc3db61fdb0eb282d9411ba4e210e5e7732709929cc98fc485594f5321e1905e5858e4545e1d2b05d59e85c7d65a4c9af8b8facb8993b0c94264d6de414761e3b0a9d87b2c1796082b049582eac3f96e490d864c3004137a09b3050e82c743c3aab490a7e82c4c2e2608930a87875f42f7e17ff0b2785fbc3996cf890fb8872cc2e2e3503057d8791c104e76d30e608531356930c2d0600826f56c921ccb67c4aa5243daa1dd5047b8263c29be14ef0fb88554c12da09670ab38759c29f60afb05fd85a1c3b8e0b670e4b8765c294e171705138f144944e6e66d4a4c30048b6e0bd10b40856043b6e16f7053b873dc145a44452e6987b0ccb6e54130e73853ec100e1f070bf08e73b6c93093f055f87fbc3c9e0b0f0fdf828b42d4a1f717e24a49243ed614eb0f6582f2c2d9615ab0e95b924324930a39042ca092483321d6ec124c738df091fc498600859542eaa2e0119a18725c2d2e64c10a7d87bec2a121f070fe385bec178e5a8f06207e127a0925299044f874242c2a64c12bc597e2478a214fb64307412610c608e504099034c2c2e79f11e2887bec2a1214870ac47be26785a609b0f3d73e263d4a1da50a477de2610021f890fb5853acbe2e1ecb05e58facc2d9615ab0e958759415921e310b18a2e2612a208910a406ce2666da1e3149c4c22447fbde3898f288541347131cdd313370e2751120a38c1c4c3004137a81890a5c822e44c4a85890a7d823ec128e7bfb3b9c8310417b21dc104a1830330b131f0704b38239c2f1215e90f748fbf48e95c9898fb8a0624a17208fb0b7d853ec3df61f0704c3aba2303131d470fa3853ec2bf616870e43aba2678a21788e744c28b43ebd8e898b738f2d447a5b6898ea385d1c3e8e14fb0f7d857ec39ce1c970b0b8225c40a2357f0bf16aa262b360b9b4544c7b2c17961fdb438474a269dc21df50adab79434513307526e09813d2cc2aa7144847722614761e3b0f6582f2c17b60bab0f3d9f05369132ee97c10b50850f01e4898f5e9e454c7fe5f150b5e82af4d6421ecb0acd9ec5351131ebd04599413c3e65f089983aa274361131de530a9742265dd2d9a143c0782263d7a17d50f7a87ad4136a64b10f3e857f4ba79ef09c7288c1d5c561cf09841fbac231e131eb35d1082f6c3d96fb090ad9aac242fba34f4c384c2f35e341fb098f59829ecb7e216d305b97ac26185ade60d584c5574152637750a5e7cc263d261e7cd984d3704c09e80b0c984f0c241801e3098403a5424180dc3098506858343cea226cde84c735ce78a0a2ece84daad412dded09c728a598554e2c90905e59113b6a1308950e4a94b9b2a1314fb0afd8739c600dc50985279ecfb0a130bff3d9f7e4262d0ab9098f5e87acc124615230591ae14392130bab13da62426109209bd04d9a682414ca1e650f6b875dc3e9e169f04af8557d7412092d7ad88767c126a14750f8e87fd4134e1da70a7d87bec39ce1617117e6e82736e2440d0b1766826145a09bd04d9b2fc429fa1cfd0b0982c4c2e261f130e7985adc2a1eaff1420482cadd96217cb0bdf820ec3e3a09350a3a85af43fea1e5d0ad39e23414d98409cff88305c2c2e14fb0f7d823ec2d0e1da70f8bb40250162164ee804cf87478a2f73131fe85efc2ffedff176d882abbbfe309a5679867fc653ee5cd70ab76bfc6881ab5a1715882abc2c9e17ff04d2852cc162e14970a7d82fec11f6168705439720478a2678ee5f8c3004137a99f10ff482064183216cf0ee7bb7c4881ab5a104a785c3d73e2f9f0f6f8f57c5d9621ccf0f8e824d428eaeef0eaf8c58c43ca25cd70aa78a7dc44fe43f0fcf8c26942e71b9f18ea3b22042e8d99f18600826f5c9e21ed504ea877543dbe0a3f0f408760416fa1f7d4778ab3c5d96214df0f8ebbbc63fea09a764408769b1de3c4815ad0b8ac4ca96098f049fba20559e2ecb10a6faf4842b3ad0812b658acc4392e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbcd8c4ecc20043f12bcd90b9887cc429620b490ba4825dc17ee1d01406cbdd643d4214f70444872ac155616ab0f658572c1796162b053d8236c3a561fdb1e1697aec2d7a0abd315887974145a0b11231c9402dd102084d0b5982f5429260bacde6cc200569b21f970abb87ddc3feebb195e80bdba369b388d90f50a9285c9b31f89046482b5cedf584d98400858dc13ee0b9f056f871fcf8d6bb195e806236701b21f89606c8232415ae4fff3b7d68366abfe9ea0e06cc7985494180d9840087e242e6214b10ba4825dc17eef7596b4c853dbeeb3095d0bea9e58c2b5a3c2d1bd487d6b8eb31f8951ac82cc416921749042b825dc13ee15b70ed287875f2b2d3598fdba4d66390a0961287168d671ab21da54e7487a3c3c3a0c570fc782a3d7632fb1956f4635675e3217d94aac8787572b195598ff087e5c15ae1637062bbe566b31eec98dcace6a655f329e5948acac56542b20b9f056fbd96362b316d70eebbd96322b315770fbbbd96342b3be592cc782e94153ef658df2cc7a3c151ef658cf2cc2cdc3fee145f0e3f9663c3f1df6598424aec6574b217c90fe4876dd7732c3e933fe873db74b30c010424826f580b28c590f088744410520a815dccb0fa43fae0a2d231c99ce5d1023c1f050b85acc3a060afb0f5382ad318b30bd15dccb0fa588b2168f04cfbbe64b901c459acc78563c145ab9f1333d98fccce725939060b8521429f6c5090a638271c5dd2ecb14be870166126e178f2e40aee6587d20b3f77ccc28b55d61af99ed4cb0a65a7320adf0e3faec6417a2fb991774852151ca2b0f0fdccc5a54f67dbb998400971955512dc89670cbafa5883216957a0c8f0b3a733a399059b8517d4531a3998424aec65fe32f59904148295d6d1214b974ccb0fa54d321fd6faccc212413668199053287995d332c3e904cf828b4290af5b15a84a8ac3d3335c655544b7225d7d2ce19620c8552c3a9608950e4a85a5492718199f64cbda64b8caaa896e44b3865d7d2c4190b4ab1423ed33c3e90ac7b5a66145ab9f10a5ca9a66145ab9f12c9cba20501322898ed4cf2a6410919a99842487a85e532ca998be487f251931f299e14cbf264166e145f0e3fa8a67d9321f8ee14cc5b5c173edc98fe4ceec65fe328718ee4cc2e94151eec99db448a265b13214b8c64cc76dc4c06b6890f8382a1c513214b90a7d82fec39ce1497404c7626618028e89404c82c5c292e14fb05fd823ec2d0e0a871e2885e25b5d20b88c04cd37ec1379ff198eeb87ddc153e0adf4ce887a3b5e339b190f0eadc645e42d718db8cc258412add719f38c82584145de719e38c825843e5dc719dd8ca1c66ba9e0800fd8cd2d2c1001bb198ee59a455f0419b198f0eb4c642c6e0b9f056f871fd5bd2172ee98cc7af43d668de905e8ad464124615230e9182c8c2ae61537059b87fdc28bef3e10fc76d4674a320ba5056bab7a42c5da519840087e2512321fe104088304414221611046487e5d13d18919f3d4b4464390a6de2e88cc7c3d5bd2e219670ca8fa42a5efe19851685214f67e2ee97c10a394541e1ce19840087af5b912aa892e3287ad43bbaebe90f7a877d4186a0a350f3e8520c5dde14810ea8858c42e9a16950ead8b2851841e2198400a4fa5b912aa892e32bafa5883208950e4a85a54785a29fb7a0cc58c412f61d510415852043f565d94e20cc20043f121ebd7c10a308569120bdb0bed87f6c3d9615cb05e5856ac10b61d5b0bad8236c3c1a3e6d73f487dd4136a15b50f3e852042bfa5f8d05d6830c410e26bb8f3f4c20043d7a1ef516a6828d4290614810ea88a503d7d317d5148f82fd42d2a50497044bb1a417b593e9b3fe854bd47d363ff61f4db57d9bd2154b0ea582254392a169526276b7a6390a76cae6f4de455a1118de9840087af429aa1cd5056a85b5413ae1dd70fbb8527c153e09df0f47878bc4672169536f1627a62a02154934dd6c7a63b3ea8e8e8f4e87a414ae168f7200687a617d209e10424826cc6d761c65053287b5c3eaa23d3322c8729bedd30b1d5ad06dba63d3214d9062065ba63bca29fb5f2869ba62aca41c1101785a8c3d46256eed74c528446b19ae98e4ebcba3d5d308490b8a9dfcc3ad20accf974c26cc3fea09a70ed382e9c29f61efb0afd8725c2c2e089725ec673a63b4a15a50f876b3a7d2d21628e674daad5d9625cd6fa74f53a5a8d2170eea74c7874163a0c2d052b8263c8b6e168504479aad4a1365cd6f474c7dc4cd95a8e9850eafb2391d3161d58d4a34a3e1d30c2d2b876c3a6109209b30e32859943ede76cb7cb4828743b3e1f710aa98834c118a65b7148787f1beed31f710aa987313aed31e330e849248c3fd9a7698eaaa5b2478a18769f7c49254c17961d2b05d58226c13b61fdb76b462da63ffe15cf0e6585f3ba6d31f890f5997234f82a0abd04c59f78bfad36e670aca8847bbad315530fb8aeaa3dad31f893b65830b4e0921e1d0f18858c429220ac90fd485ea45e7a1cbcfcb4c7874ed95b9698a8483103b2d3092d3dc2665a63c66b168f4b4c21242d9209a90ee887a342d99b169e6349c03ba2d309b30b598542c13ca14d30eb8891dc2cd9be698ab28d633bcd31d1d0f0e878fc11be1da532db87b0c15ce1ee7195a82bec2bf617c70616916dc172a16850ab29d05bd4d30c2d15946a9a610021f89053d879ec12f61ecb05e5820ac12561dcb0fd5858c466da1e3145c482b23d8d31ecb0bad6b1a6124acc69abc082acb18d309bd0ed185e8d9501d46986169fcab28d315530f5285acb48d360d93824711a6105a63fec234c5985b0d1f86985b98724c3cf9d869840087e242e62160f0e8782a24390ac7a8d834c54dc17ee1f2f0b7f85c742cc21c8559847fea63d6616bd1a3c82af33f532e010e4b85a5c29f61efb0ea385b9ca171d7a98e8785c742b6de7a9851787214e789c7a98e5587aac13564ef10f6585f2c10560a3b0e75871ec9ef2c388d9d4c3004392e14fb0fe387314118a1cc106208748416421d3d0e4b82a5c2d2e14fb057d87bec12ce17970f1385d9c178e) (ReplayFast.packedGroup 6 0x17130e5b8783c3cbe0c3f0abf873fc3c3ac4f956f482abc144615a504c2852cc185a1f175d8c87bec2c2eab390e5f828b418261ce30ab785214f67ecce8c3c2e83e43a860a230f6182f0ccb6e1ce7057385b9c3dce09e70a7d82bec3df615fb05fd87c1c2d4e0867060b8571c14ce176704c382b1c3cce1dfb58c28735c3cee149f0fcf8597c145e1e1d04b087214185a588d30a1a7e04adc25684d8c2c7af43d66c0850b3e8784c122615130e89829cc2ce614b70b0782ef410fa1db30439872bc3c3a09610616a4214390aea8526e0a598460ea7485051c7aa1610021f89044a872549d226ce53c2aa6215a90a0ac95c70852042d9609cb0f658572c1256159b04cd858c43bea6d4d043a752163f120c490eaebc2143d9615db30a6828f4847a08bccc42c7e24fe5a0c49395687b2de10b092b0fad925343c6190858bea9ced46d520bf4e042edc14173a163704fb82b7c38fe172f0f0eab7a5f6320c2d5d8c6dc1610021f89557c82204166217310a5882d243e92085704bb82fdc3a0209490fdb82cb43c3af7590a7bb401412c20c2d0e4290634d40615b70ed28f1458a0ad42120dd8566c17361ecb05e5829ec3fb65ebae282c7af4145a9e050b18b27e412560b2b293c851dc3d9617cb061a8738c14760a7b041d9bc4c3cfa16bd0445855747c999e058f28b9815a40a14770e718204cde2608630e8a95043cc0b0c0105faa9fe43b360b9b0ae582f2ccf1e08db0fed856b4157a1e5d46fcb1013a40b0c0105ea830d5b3f216bd055e879742aba15dd580299e3c2d3ac4050efa85ad4139a17ed0571854246a1e37eee202c566c17361ecb05e58576c3a56764b0f188222c1622465304266c0172ff21eb2e802c2c143aaa1e550b428778c2bc61ee30a3b830b412c26a0320c6856dd4df2c9f90f28a4fe4cf1d97f9a69182f747f51a7f98f5982fd42b361d9b05cd87b2c2b960bcb053d8236c3fb615ad055e8557461c193f98600bd7e417ea52790ecd878c42b960b11046d856b43cba37ef46fcc2b041569f5f9860082f54186ad9f90b5e82af43cba15dd1bf78b43c1399d9f98fed9c48c179616f93c24727e63d7a1eb30b18824ac3a560b2b293c87b2c179617cb061a87fac2bb60a3b05cd820ec3cfa1df5055e969e417061e83173e828f34df31f516a10858c43a56527905e5830d417365414d57cc20043f1282f90f80820441822153704ab87874390ad378c17cc7acd19f209730f9787875d9f31c8506168258511618cf98a42a13e3e9f30a3b0f1d87b2c17960bdb05d598a3389f30c2d638c613e711f21e2f0597b63e63c3a98f98616aec65e372c8f9c38ca7e0311f31e1d687c8737dc1f1d0f9f07c82585d611e0f984b0be5a341f38979058282e5418aa1e5504c285a143f121e1d73bcb1de416921fb70616a5de612c26de2f3bcc28bc12c2bd08e3bcf6de4296e1caf0616b55e3b6f308010fc4b8de43e0208110608854dc12aed379861682584c375e379c1bc821fc185a93b8c1bcc7af55af20a7d0f97830b412c2b908d6bcc30b57632f1b94abc8bc859371d57984b09600b2af3a579438cbf5834af3b2794550715e6173a163704fb82e7c15be1c7f0ebf85cbd92f3096143b4625e7f4720a1d7f3c82e743afe169d0bc7830b509b18179a61983003fcf30c2d533c82e9415ae0977054f85e7c28be095f5d8ca1c65edd2169d0b47699e7a4f20b310fcb855dc3eee15f70ffb8243d763287197b7485a743b6db279de8082003a4f3cc790ff08215c2dae1dd70f1b82cdc156ebb19438cbdba42d3a0a56e63cc7acd1b728479783c855cc17ee1f2f04b087214b0058479840087e242e0214c90a5badc653a021da561ec8315be0f393b97fdc82ddc293e083f0f17bc6e412c2c9b8ffdcc7e253f72174969ac67ee70f72b3b97bdc82585cf52ade8fbdcc54bc145ebb19438cbdba43e1e0bd17f0c61ee62faab3b955dc828bd7632ebb9c38caace35773096173d4bc6e4f22a4778d9dcc7acc3ce6afd8c9dcc7bdc39be097f29f282cbc17b61fdb0f6582f2c2d960a3b05cdb10e31b7317d90ad2a67452171d5b98f6585b2d0e31e5b984ae85f54291a0a5b0b2d87b2c2b960a7b0bed8f0b4a091c9b98400a22e43d79f1b98acd8d7dc5dd1d1b98600826f413660a2d5cf8ba204ce728ab9060b8285c15c214fb057d8a26429721ce70e4b8519c3a2e1e990ee087b042b3216fd46348790cd92637ef048598ff315730c010424828b573e2e8812e6599ce4ccf6688b3dc28305c142e5c810620853ec15f628990a5c8528439ce1c970b0385c1c3d4e14670e8b9a164b36a4893463482bc4f7e64df0c45cc535439aa1ef4d85cc591460ce15c4c85ce98e5de72a73927ff9dffc3cc21e8f0fc782a3d8e31ef398f5e87acc2cfa1e730a5b8583c177a087d4bec8293b4e7393390f478315c2b6e1f8f0547aec659672ab39ddccb0fa39673158f3cdd852158a122ee9541864ce610021f890f5e87acc1366e639044085cc43e6214b105a485d2417ee1d010444bdd64395616ab0f55853dc3d960bcb0be5858ac3d360a7b0e9587f6c2f363c2d2f5d85af4157a62b10f2e8557416220a2d339c82dcc182e088b05ee853ec392e15f30bd1b274417aa417af31ce7405ac41a639851b87bdc12fee438fd1cc7e243d66f83905ce85e743f3a0a370f1b87bdc2bee179f0e6f821fc12fe1e1d0616822f417b61fdb0f6582f2c2d960a3b05cdb10e4165e15a57cacb90e6171ee0015250710e6b44afb1943c07e0e6185a9838dc1cc58bc2ac2168ecc1cc7af43d66c7d90b3e879cc296e0ab70b078243c12be1d7f05de821f43c3acfd9052787695f2b2afd9c9ac872bb9fb317094bec872bcbab6e48136f165f662fb21e610fffae6038fb308010fc4b1d642e12151d426ca8f641102173105fbb4f642b4a89d8e9ecc7edc2ac21c85350168f6793b2c3d9840087e251bb21f010408830442a6e09570ab0946eb1bb3c5d90f5e87acc14fa15730f97855853b01c5d9d2509356d763208010e3082e842ac21e2f0a40727662b4a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdd690a7d8771c2f0a49534cb482f2c123e1d2b062c93e1cb9adc915840087e24163ac57973bcb20556bcafa150ff08204418220a11056b820dc12ae0c5704b0bbb241062dd690a9585d5c2b9615650f0c857ac2f71fa15ca0a878bc3e5e162f0aab874bc3f9e1f0f06168d74c4912eec90f5082c5dbad27b3f2673853ec105e0b2b0ee3855942f9617850a4da65a444c60c2eca0ac25853bcaa8155c72a1da410021ebd0a6a82b543baeea68d40ac2a7d0ed1c8158fcb87ddc3feec979043b740563a860bc34ff287e5c2aee1f770afb87fdd92f231d2cff2c2c758af2b3e5051b878dc2f3e1cdf043f855fc2d7e0b2f05c7851bc12c265b70616bbb2439ce14fb040382c5d5c526436d9f2ed795fbca83e561f282585bbc9c3e58b6baf79307cb15575ef27f7963fc2bde58616b1793bbcbcde54ef2c7af414fa0c2d7c8473796185ac5e50eeba1da36bcb1cb70f2f830fc39fec9790557717963f1265b70e7382b9c3dce14fb057d857ec100e1f070b2387f1c162e1e270be3b5b9411920ad70a9b820dc12ae0c570eabaa3956452ae290bab891cc11add6e5c37282e94153e145f64bc858bb0dcb1f890f59aa39571cab2e50bd285194293e1f9f3a7c828bb65cba2e50e978237c137e8768d172ccae50302f7690bc2b13943c5e1f2f0fe7820bcf67e4ce738078559416560c2f0be58779473f5c4e5b1e9a1da5bcd208eedc72c7a3c3f1e1f0f0547bd3a351cb1ea104b0874bc656a1f0ed872ed095a0ca1ea17bb2875543caa0985055785cbc2c5e1557043b874bc3cc2d4450f877dd961366fb650e7985efc155e0a230ad2879855a49fb65d9b282cc412ee09f7057b87edc144615a52ca79dffb66cbe56540b282e742c6e09370efb82e7c15be1c7f0ebf85cbc144615a50f30a1c6588d2178f059f828b5ad61e56585d282b5c3dae1d77054f85e7c28be095f0ecf858bc144615a568b2879842d1dd1658ace9ee6d0e32c46905168267b02cba6650511996dc4ba631d30aab85b9c3df609870f30a73a43e1e159d1e288cae34ccbda650ad2a69943f2e15f7793276996165e9264cd32c569564ca594f041b85afde4cb0c2d4a326c99724ca0c2d531c64996185a9c650ff087e5c106e09570ad2988fc9ffd9c65d6328798539d1ac65ca32828bc2aae08770e979653de0c99465dc3285c25f0ca594f061ba6743f0cbf4250b7b6e196abfea8656432879843b6da8658f308295b90cbf0650f308763be0cb1e61239f95ffba0cb97a504eb8775c16ee1f77054f82b7c107e0c3f046f878bc144615a504c2988fc185aa4a10f4765e9610021f897ad282cc42e621f310ba487d2410ae097704fb82fdc2c1e1e0f057b87edc144615a504c2988fc2b6e08890e5587b2c14f63c2d044e9ee6c145acb00fad2c7af43d66d1a50b09859cc3ce60ab704878257c3afe0bbd05df872bc144615a504c2830b4c47e553ee8d2eda95f54a0ba50b6b855dc173e1e5f0acf828bc144615a504c2830b4c47ef6e905476da963f2e16370e5b8255c2b4a09850616b9363f54b0bd10616bdba541c29ce95912b72943b1e1d2f04df85afc2dee0c370ecf85efc4ba6d1b92eaf854fbb94b8325055787cbc2c5e1557043b82cbc3e1e159d599287b0ccb6e1ce7057385b9c3dce09e7195a853ec15f61efb0afd82fec3e0e1d870fe38229c162e09970aa38571c172e0987056385a5c2f8e1dfb1e289599dfad21fcf041787c159cc24ce70ab2824ac16561ecb0be5856ac2bb60a7b041db4da4a5cdb325bdcd828b42a5e6d5f76129dcdc3f9d83258511ab495324a1e370afb85e7d1849ad2584de826cc16261713057985adc2a1e164f0a5985674162e35030a7d823ecb90199258600821257c4aa6250f08824442a220829059b826043b920a570ace85214d9edbe25860082124396216b10be487fdc3d921db70ace94d64babe0a2d0e7b69897f44a145f311f87e3bf44b9a256512988fca6bd9a258a42ab094f67e8e50e512d757c133d8a25f844aa9a47859b22585ce824dc3bee1c7f05bf85cbc2f1e0a236b58828b4babe0b3ef612c7c14b595ac258a429ecfd45118c25b11fa98e3e84b159d6d4c6d0963d6617d97c12825cc2ae6153705fbbb3e3f04b1f890f59b3714174a1fa50a328735c2dae1e770abb8527c173e165f0f2f8567c12c20801061687215cf52f6e90ea187b0ccb6e0a8f50708739c15ce16e704f3876942b3a14fb057d87bec17f632b50f838761c114e09970aa38571c172e0987056385a5c3bf63c512b33856bc9e8a6ce52c46852039b8b95c50b1b827dc15be1d7f7a2265716185ab9c5056b825dc153e095f7a226e717d88a99c4ece2ed114813599c5840087e25898a0b050eaa831543caa1e850b4282585358a08810b9882d2410ae160f0f0782bdcd40650e30adb8750c178665b70ace8739c657214fb0b2387f1d0302f76955a266b17558a09d778626ab163d66c2c50b39852dc12de9d0928719735c3a86de44e162c20043f12f4450408830442c020c310495874ac3d960bcb051d82e6cb6f26cdb2a219628b898b1c8504b0a4915918ab0c50b09872dc3c1ef444e462c275c16eef0c58e6fb3c23618b08010fc4bcd142e620b490b0782bdca1c66a030ea1996dc2b6e1ce70b7387b9c3b4a159d0a7d87bec2bf61f070fe38229c162e09870be38f145fad2ab458e3b85594cfa58b45a82b910dbe68b1eb37b22859cc296e0bbf35fe8750c3d8665b70e7382b9c2dce09e70a7d82bec3df60bfb0f838761c114e09970aa38571c172e0987056385a5c3bf68e450527876942b3a3c51195c9599c12de08013672b79142c6215514e8485203bc8b092b0e9587b2c179616cb58f063916ad22cf00fb22c20043f12f4450408830442c029d01061887a942a561d2b293c9b36c2eae15cb05e585a6c29d63d7f0f1a649163fc208570eeb82adde88982458442a1da3f88b6b4b3c8a85a54b6f2e488f622c2cc43f2e1f770487bd11612c2ade8da22ccad4cb6dd4458ace8d76c657265b6d222c26f41366172d43c28584c1626) (ReplayFast.packedGroup 6 0x1485355a8738c2f5daaf5c57ab11a505e98af5d97aaace505e9b2f58a6f95b2c39c617af0f82a289505eb9a250faf7f3d63d4287197c7a8787429be34d1159895b2d7a420a13058b85c5c29f60afb6f808559c663df8f5e234aec643ebe14df1a6895b2c11c6b880c47ac26cc2f2a0a551e2896e3c2d0e1587055985acc29f60bfb060b87a5c142643d9060973dd6131eb7757974b49d36eeb0a1d53baa6ba5ceebb279761069dd77632089d0a6f61dd6c7fefb197e226edd63ee2096d04b38559c3ace14fb057d82fec3b8e14a70b8b8289cdccda37584de826cdd76a08fd0f1185c8c3e4608a30b7987bcc3a6e17370bfb8203c10be15df0a3f82bfc3ee6a9750ad287694115ec47504276a5d762ea0a230457bc5d612c28244d8bae49d4143af2750427876742b3a15bf0616aec65e88a87190457aace541c21f3f0bf1828b4182e0a170b0b853ec15f61efb047d87a9c28ce14e70ba397204801281790a5c7c9d6185a1c9d693ac7985edd19275cc3a8213d78ea0b0504c2aaed4115dbc758bf18305c2c2e14fb0f7d823ec3b4e84750f50830b5edd236cd0457b11d6390aabb4c23acd0f4163a1e610616b468330eb17094fda8daec2b7effb50bf18305c2c2e14fb0f7d823ec2d0e148716277fed6160a0985707c822bb3f6b1ea17bda82c14130a876904577ded62fc60c170a7d823ec7c3a4c812e40822bc185af4450e428787591d1ebb585babd6d3576b166143b472ed6dabe63ff52347ced66d3660d8d9dac751c521ed280c9dac7d6c11b61ecb0ae585f6de341fdb58aa58752c112a1c950b4a94b9c989dcdb5921e8c0052611f5b58600821241366a445587282875152af595615a872c4156216b10be487f242a1e16810ac087b242dee0b1d0edb87695dd92d15513018562417a20a556f6485f841446578f12dd94d64162e17170a7d82bec16ce1ea70ab38565d656a74270af989ea42fc6158d0ec6859b3656b09bd18f6872d44b5209030bf170ad70e6a15a50e5287695b4aaf735479a875b59e6a94b56a5a9d4adc969d4b5858e8593b296b0b1d0bc7792d7316a0b1d05c787e3c151e0a575b9aa0913316b0b1d05c787e3c151ecf890e4787214185a09614694bbe243a1ab6d52dbc828ec3d96092b0f18971652711cf35858ea73a31e6b0b1d062b7dcd6163a1e8edb9ac7a8570720b1d0bc7b39543c5a62cac39ac21241366ddd5051482e9438ca0a650b3282b5c3dae0a9f0bcf8517c12be155f04e4853cc3b3e161d058e85a3d646a1ea1057a823d439ea1ebd0f5982f4412c287190b1785b2c13961dcb0fe58288c3d9615cb05e5820ac4af6257d1069a65a4f7361d3b0b9d879ec2a760c1f0a428961c38c6cc350e73853ec3a8e0b17144c852e45afe0ab3042c8586429261cd30bc1879f42c06156505518a7ec2fca0b72d91ae5f542c5e0a2368f4895ec4afa99693dcd97204290a25870e31aa0d5986b09bd11c4906bcb15608970a7d825f42bf609470fa38a26429727bfb0accadf5417b1a8358600826f439ce0ae70a7d82bec2c8e1d47058b8551c513214b916bf8290c3ca68fd50fcc8720448558fd59d8082a656fab17c105168a8db2fab0c2d0e42ac3a5df128bd50ea1996dd6daa0ae7060f82bec3c4e700ec5eae65a4f7360c1f5b6a96de414761ecb0495828b43c62c6d504cf77756137a09b354ea8584c162617130e7985adc2afe1cb3058e82c5c2c9e14fb16c7823ecb9020aaf0e42ad79353ab084904d9a7d54173a085d062e829742c6e093705cf82b7c38fe1d7f0f5f82c742f1e0c2d4d6a85cbc390ac578db6ad3c5def12d6c8cb6ac28ec3d96092b59c471b5666da9388c36ac30042f120b890bb8ae5a335ab0a236bb48547c4af65c814a6a88e2561aa0897438c857ec2d961dcb0fa3852143d960bcb285c9efec2e361e7b0f77871bc785ab088ca6ac300439ce0ae70a7d82bec3a8e09670bb3852e45132f0d5062082a8456ddf0d5ade58300361ab2389044b857ec3e8e1485285c9efec3dde1c6f0ab2a5ba33eabf95549aaa1d54395e0957051787cbc3a5e0b1d0f87b67143d42f0e8c3aac288df2b261af6d2a88ed4f7361dcd058e8315c171e1f8f054799ebb26ab0c01042487f843c2209110a8885b5c3bae1e37059b82adc13021dc9061b8555c163a0a23052b8daec290a1ea1367b7e5562fb2f1550ff085b5c166e0ab7061682584ae1df155cd2ab69557ca9d1558e4b85a5c29f61efb058b85b9ccb6e2488df2ac2c7418ae0b8f0fc782a3df4a9ce55b2db8739c2dce09e70a7d87bec17f6090704c3877ed6d41fa55861682584c9adda55858e8293b34ab1ebd0f5985c2508aa167d0f098744c2ce61e730a5b82efc17a2ed9504b0bbb24d56e1c850616825bd3a125cd70a958572c3c36be6905f7b75a42b2a428ec22afb6543f121eb304b0bbb25fb2a6ab70a42a2e542f4a1fa50a328735c293e1f9f73bc856bc8e8a65b706168739c2dce1ee73862853ec3df615fb0b6587f1c114e0b1704c385a5c2f8e1ecb7eb4a2d143ed6176f3fc78207b172b1ebd0f59b0e5414fa09730a9b830b57211c3958616b93657d91fd95841b826fc2b3e0c2d58f47b6562f2a0a552f60996dc871df59585988215c12ee09f70f0782bdc163a15b70ed293adddd92a995355ba2653532b1795052a9023b132b8e9532db8739c2dce1ee70a7d87bec2bf61fc7045382c5c130e16970be3a2d15fad22c2ec74ac92245c860b170b8b87c5c6ffa14fb057d87bec3b8e08270e539651c585e44370e8496adb152b08010fc482c143aaa0b95062a879543d0a09850b4285615a12a0881059885cc41162085704bb827dc17ee160f0f0782bdc3f6e0b1d04b0856dddd92dd690e3b855943c32164533e99f44c2c35d0958f5e87acd162a167d0b098784c3a2616730f39852dc156e090f04af875fc177e1caf04b782c7412c20c2d05279aad5dd925cd76eb4854ac17de15cb0f0daf9a3162bd015648a82e74146e1e370afb85e7c39be087f0abf85afc165e146f058e82584185a0b8f1244bbb24162e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa6adfa5685ba5ad1ab62d5f16a92b43dfe093f05af85abc3c9e3fdd04d2bb2b416eabcad5156c7874cd5e82ad8fdf982bcdbe5bcadb1ffa1c64290a8a24f656c2874293a63ff75dc87efbe95bb14d0fbf6d2b615d284acea56c5b3c3cfee4adeb4687dfb495bd68d04c285abb095b0b1d4f967e2b7ad1a082d37c0b2ed3315b0c0104de87ffc3fd208190fa78273c2b9e0bcf0bbe85f3d16d2094f0ad2bef337e5b16971668a7ea33e5b082d65da7bcb6a5c21eb2d796c52750819cf2da10e826f31e5b17d94d167dcb6621a3e1cdb96f1cb42eaa47593fac8a43c4bd9c72d91e98b7f4134e0ba70a7d857ec11f61c87436a72cb618021ce704f3853ec17f61d470efd822e56dd214b8c196d3e249125fd2d8e8eb74b37a5b1fcd4e96774b63f9ab92cce96e34b45ed2e48928609e82b1a5b1ebd0ad582eac3d960bcb0acd8772c3c765dc13d05a2003725b16e96234a1c64dec1e92d8b738f2d5ed19c92d99b785dc50711f12d8e4b887f44551d12d8bdda2a2410f5e12d8fff877fc3b4a263342267f8b7ad1a1efedf16f5a34136dde2d860085a5cc9821efb0a6089dd31c5b1d1d7a227d8b7089ae78cdb16f5a342ffdd62d8e8a992632c5b16957d16798b63d7a1eb304e985b4cefd1fa2d844a87255cc9aef88cd16f30b412960b4b791687f359059f22d840087e243ffe842d0fe6a1dd42e6214b10bbb827dc2fee0c0f0e87bdd652b89cc2d8416ad0b3185b1ebd481687acb685ba42d7816a50b7905a842d43ba690b63ffeb82d0607610b63ffea02d0f9b6e0b7905af02d6b46a80b43a1e8774e416c595c176e8774f816c2584dec1b02d8e428c73dda11902d8ae987b4df0d1a02deb4687adb805b1c850518824ac3a560b2b0f6582f2c2f960a3b053d821ece596083b27bcb9f37ff521f32d3e6c54cd439a95cd6de67ef37129a8f4d0e6776f37129a0c0104deac5343fd208190b2b82edc2e9e08cf056787b3c3b9e1ccf0b74830b5e88abb1904a7a1c65567217395cf88533b6b9b1e1d68a68733b2b9b0c0104de85ba5ad1a1fe9040c828642cae1e5705db85edc2e9e08cf056787b3c3b9e1e1d5b268733b439b1dcd4566abb342dd2d68d0b87a7b362a3a894d0e676bb362dd2d68d0b2b82edc3b9e170f0b16879859d41a6cd8f9e82f6cb41a1ecb0b65bec63b59bf44517b4b1334175677f17d8c62b36180209bd44a6aa535629a08410ff4820642cae1e5705db85d3c119e0acf0f678773c2efa1ccf0f0ea133412c2c4cd0e4292a53899b0a952819613361366094f0b9c8751c168e17470fa3853ec15f61efb0afd85a1c2e4e166705b38725c3a2e1ca70b0b8225c78a20b2d0b599049c15658f4d8b8782ba42a3a8d4d061187275f69a1739623a8253bf69b09b30ea382d1c2e8e1f470a7d82bec3df615fb0e4b8745c2c2e08970b598f73c3a9e14d30f058284c3b9abb197b4098365b7198d4de2268253c144617390ea385d1c29f61efb0e4b8585d371ad94d8ee687f34c89614ced4a6c30043f02b14cc4a6c2275a29ab14d8b74b5a33a29b0c0104de87fa410320a190b2b8795c176e17b70ba78233c159e1ecf0ee785ba56c9ba64d0511bc5d4129de64d94fdbec634c9b9321612682c14172a09850b42bf134129e154f412287795576a31cf0b878a7edd1d215650ea7709362e72dc4d04a77f13649a6ac6905a777137048a1ea139a5ae03469a2bd21058b8525c29f60bfb0b4382a1d0819c44d858ebd113089b1fff6b4687cdc181e17df0fefa21354099c84d85429efeb109bf1750fff852bc2b4adf8d058e8313b409b1fff67c68313c3b4a958d6fc6d82bd5f1acda11a996be37831a09bce7c6c798597198f8db1ff85af5a6d209950bb28dcf3cf1b1fff0edfbce34189e151d0f30aae33b71b1fb1054466e377632eb8dd93cbdba3571b0c2d64c072e3616ea0c2d7b747ce363b4afe8d46c685e5414aa3c512dc797b042b0e0bfb0f4b9aed5db1b09bd0fff87875c3198d8d8f0e87ffde31ae58d4ac6fd114295de58d84de9720411f616fb0efd853ec3df60bfb058b85a5c13cec18d15547c636137a1fff7ad0bda35c31bf4450a57b06363b8608230b7e7fa36160a1d550616aba343c3ae7a0d746c7a85eb421d436c7c7da3639ce21fd129475a36180209bd0e65a8dd411aa1ed504ea857543baa15d705eb85ddc11ee1c9f0b4f85b7c3dbe1ddf05ef828fc2c7e1e810ec082df43efa0c2d7a4682c14130ac97904977d237101ae48d0511bc5d4125de48de74487434189a162d0f16a3035f01a17090ed2b02343d42871931ff8787429beb80d6b868d3457a41c08dfedab7c3429be1e1d51f477c362e5ab80d1598b5c357a429d0d0e4bbdb2469a1d70d84d982c5c2e2e1f170a4b853ec15f61efb05fd85a1c16ce1c970ab38539c394e0a874206b70342cda2505056e891dc2be6164b041982fb33a1bbd2116bf82acd28d21c97054b87a5c69a214930419878cc29de14fb057d82fec3a8e08a704b38239c3e4e0a670bb38561db81a64c10b36894142de21e090af6878a448ee15e50b8a8738c2fc615cd0e5187944180a17390b0ca48343d966ad3271082d94613e157b0ebd8572c1796152b04558246d781a0c30c906c24ac2e56161b0b18830c4292abc0d84488b213b81b08490eb885a242c521e3d0bf663036143aa7756206bd1150e32159d559c8537b881be77504c76103670de0848fc06f49d4131db80d8bca8295478a25b8f0ac38fbbd7a41880df8ba824bc144615a567ba85a7511ea0bd17e7aaabd43c3a14df159895b2c14261ca36d7aa0fd410c61fa36f80853ec3a8e08a70bf382c5c1566bd210419878cc152e0afb0aa387c9c14ce1ce3757482f643eaa8a810b9c60fd6290a7b3f48fa87d7ce0920a915534824ac2a561ecb0ae587fac10b60a3b0b2daa7d4121a1ce30e4685ebc106a26833cc36a7d6b8d6a6e920e0853bc12ca15535dba647d7a10217a30aa9b7c0429f616470ea38749c114e09670a8b82c5c3f320ab35e9085ce43c660a97057d8551c17b20a0568b487d53b5eb) (ReplayFast.packedGroup 6 0x6f4edceec7a85e3ba36cd0af0bdb743c9ef8ad164f7c77796ba09a569aebe175fb6a0abed0eec725c2d2e14fb0f7d8751c2df616e764267bb76134ab71cd76efe085ed02d6dcc76ecdb35edbb207f6cb46db76125a86dceb6ed8364657e39bf43408e8742d7986dd9fb79a32d1e622e014fd48725c2d2e14fb0f7d8591c3a8e16e70a5c822e461daa530e16ec2dd549b982ddd1c09e6ec3f2a16550aaa85d545c0270110b4b87a5c3df60bfb0b7d8561d2701a4ddd3aeb637541bacb5d05a5aad73b1bb1ebd0f598248c2a461d230591ac1b42a660b4b604eace742e7da0dde9aeb5d742a961d4b05a582254392a16956b4694b9c53f60abf438c9313baebbab5d6b46a1bb4157da75d8f59829cd50da0b4b75aeb4d7535da14bef5aed06c4149dab5d8a42b257396bbd68d05ff9be05cb3a1e4ee9aec2695d0bacc5d6e2e85215dab9835d9774be0850e328d9d32f0a1e03dabb8c5d72aeaa1b52da287190b6587b2c2f767d90f2aef2575ad1ae95d612ea68950e32bb19772e87efbd2bb5c81051698fcb92bb96d1438c85b2c3b961fcb0f6582f2c10560bdb0bdd879ec2a76de5dbd05a7977cf9a08b2f72ec28b4d1165ccb53b4abcb3ecbb0a2d339cb0cc4a971965d84d99194c15c6163d5d2e8212c9a15ba5d84249d12ca9a60b15048a858a43f0a7b0af92ec7265390208e5059c85ae43ff25ec0e12ec750cdbe698f95dc887efbb8bb0b4b044a872542d2ae45ce62ee8e04c89d8c5d850ebe174169608950e4ab9177ad1a0bff14fda1c650a11f85d8e8eb5a3417fea2accc2ec78750559e85d84a58b804392e16970a7d87bec3a8e16fb0b7397204dbe650b96426822e4297208590b0c9dce46cce14856bce82874cd5dd79df7a8a1c642d9609cb0ee5aec643d9615cb05e585c6c2db60bdb0eed82eac3cf68f8cd9cec7af43d6609230a9182c8c3f7a0bb3583682d2c3a3aecf90f9782614290aa59cc6cec566c17b617bb05fabf2442d79e59d8f30b46834b3b88b10f50a1c643cc21da10b658272c3b961f8f0f658572c179609a50495827ac2b3616db05ed85eec1036099b05ad82eac157a16bd0f2ebe2745c02969d0516ab2732d3b1f890ea19b7cc2b860ae7057d82e5c76ba0ac9046e85f74607e1fa90434821d414620bf90b7a82c4414de0bd50e56ba74416661d150e699d12b593bb3b5045c852e410b216191dae88b7cf41209ef0537b2cb4e215f89d8e4b85a5c29f61efb0ea385bec2dce6df37cd0852e413de1619116f782762f76232f5538702771e3a1e550b7482dd43a3aecf90f9782695923a1f8ec78ec5ba43a3a871cdb8ec588c2bc220ef3057adcb4675ec92cc38ec7e25723a17d95e8e82c142d0a0a6f041689ef5f7c20b5118e785b2c3b961ecb05e5827ac1756b270de8efb3e54a3a2a8104f382fec3bf6082d6a8e8f8752a39d51df28ea547760d21f8ef28ef21b5d259a51d8416ac1a43f1ef72d4f986e4763e5e0985788e85c2416eac91d8fe687985d841f11d8fc7b21b4105a8e1d0a428bcbd11621ea1438c97ac42d9616190f6582a4413d60878c70edb7ccc15e724904df75877ad1a0b5ecb0ecef3c693ed7a905478293da0d9fa1deb468743b743b082d590e76876639e8244cd0ec7ffd63d9ea1deb46878fb543b0b750ab0a9283143b84690adb7c876290a0a30d90ec20043f121fff05bab3fb43fc20811060885844119214c90fcb8595c15ae15d70b1b874dc3e6e14b70e5bb96e5085a8f2d041b8255c130a6f610f5093ffc134a149d1fd78cebc656a6df30a4297ac4513250b96426828c4ee7217570eaba82c411adcfed8fc487acd93dad5ed5af682b0db7da17a50fd28597c12c21c8535c276fb610021ebd0f59b37b43c26160f05de821f4fb2217bb0a3d87b2c2f9616cb0bcdbec6417ea08350a40822149879cdedda1687bdd68da53e4daf6f67b54bd9d5ed8ba782b3c3b9ec82cd2f6c7ffc13fe0c0f0e2f859fd2859d9edc236aa1b5ad1a1d5f4796727b63ffe9aed7f76ac7b62e9e1c5f6b468757bc3db0c010fff85e057c5a08b6ff76fbbb4176e0acf0ee7b36b3dddb1fff4376827fc181e167f66d66dbb63ffe1dbf0acebd8b5c25a454f3a1961bb708dad68d54368743d79599aed840087e243ffe15334fb682cc42e621f310458852c42e921f49042b82edc12ee177704fb85fdc181e160f0f0787edcf2c60985057b875b509da77ff3bbf613b6134a149d3bbf982bc3d426df31fd78cebcbd627bfb045cb26242c3277390a3b8216438ee15650b3b8779561719f6dc7b685d3c159e1dcf7e9663db63ffee76d04ff8717c2cfeb92cf3b6c75b43d66956d0b09859cc3ce60ab704878257c147e1d7f057f872bdf0da09855ab682694293a60af36f9a75b43d4214854b68675b67f5e33af045c852e59312c84d62186d5b6149e57ff2558655b78ada085f0a3fbf4b38adb1f890f59a31b5d8dad06d05d285e9428ca16d70abb82e7c3cbe1d490e39828bc130a826d282482af42b3eae6d0547957fdd841ae6d84d285274c15e6df30a4282a45d4da1ea1438c8cebc297216cb0b0c87b2c13d617b8f536dc12412561d2b0f6582f2c2d9615db051d82e6c147a7a0b6944609b617b61ecb0b65828ed0e324920f636d4f94d9fed5b905ed631b6393e16df7e966d1b617b61ecb0b65828edf6324920e236c5675c259846deb4685dfbf0db1ebd0f598784c2a265d3d05df6a1b7ad1a0bfee436c2874293a4a4904df6c1b7ad1a16fee836c2d2dfa59906d8b74bc5d3c0db0c010fffbd8b43f2a16550baa9d0cc392e0a970b4bbc4b429f60afb0f7d87a843e0e1fc70b538789c2df60bc71f0ea3cb4105a1c850f0e876fd2daa5b795ed6bdda42aa65a8f0fb8b3cb41882172159d46f6b63ffe1def0bc29c03d6daa171ee6d6c7ffdab5a0a0f54a682c3bab5b1fff5a56b46b43e9e16cf04e78573c179e17cf45b48253c2e1e0a2304c2a73a42d3aa7cce8d6c7ffd4d5a15ff045b8297c3fbe1e7f0a7f877fc295e0c4f4e7485a756d5a16e97b166dab62eaa74330b4b9f2bde259))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16c70fe38229c10ce0c170a8b8265c14ce0b9704c382b1c2d2e17c70efd8f1445c02f283055e85af535061e5d0516b460dcb061ecb0a8d8576c14f69e5d0fdd8572c11b69d830eb687acc147aaf2d4b2e8222c3916098b057b9ab85e4ba0bc505d6873942cee0bd50faa87425d3a278ff3df99224b3b071eb304d98524c2fe60b730445857cc8ca61ce50f857960e3d6616db0bdda797411661f330b3d85fcc391615cb046e8776c3d26e62d051e7460e38eebe830f6585b6c2f7608b30ac9b340b7d0715db053da79743f7615cb0f0d826cc3adaaf2d051e82bdc11a6088b0ac9857cc8ca6094504b287c2b3507af2d057bb5084bd7637a968417ca0e3d7a0bdb0fed87b2c17960a3b053d821ec1166af2d057bbbcb5e611ec8385169732cd116aefd7b819a32c78a214b9045c8b8053f521619042c85a5c38ee1efb116785b9c2c3677390f65a57f42cedd0838f5e87acc2b3616db05ed85eec2d7a08b30bf9823743d261cad0f3e826d42de9f7038516abbf4ce72f65d3465852e411720c170e3b8586429f622cf0e738586d09fa1ecb051d9e82b66078d030adb87c24395616ab04d587b2c1796082b051d829ec3fb61c7b6f2e7340e2d2608dcc681c3004134af1fd0ea18570cdbe61ce7057385b9c3dce09e70a7d82bec3df615fb05fd87c1c3b0e1d470fe38229c182e151704cb8571c3c4e0a6705cb8261c158e16970be3877ec78a22e012e40b000c145ae3fd0f65858ac14760a7b7101822cc3e66d8037800a30b438ee1677056c874250659e203843d851ec179617cb0e9587f6c2f360abd0b5e877d417ea15dd3158879742d6a0bd50588ba744290a08e30b18879441399d803845987ccc2926f0010e69a30b438ee16774b2e87424d5c26e8b05927000f47fa0b3971fe87b2c14760a7b53fe851dc3e0a1f510b18874ac16560bcb0be5af9f34ffb09b365fea1bf43be615f30e8ab58b43eaa0a79055c72ff611661f330e69a30b42cee1615102178ff75bfa1eb2d1fec7acc10b2d0fd0a3b823642cee95fd0f65ab7f62db60bdb0bdda36742d7a21b90459657f63d7a1eb30a8d828ec14f617c50ae987b4c3cfa0b73579682bdc186af0bcf8fef9af51dfa7a0b051d87b2c145a161b3465abbf4297216191167a0cf438edaefd8ea38843d73e18efdd97e8a2643a8e17470a7d87bec392e16175e7e61bf62f761fbb043d87b2c2b960bcb053d87b6c3fb65ebb2ab86cbf74d7a9cfd0e7385b9c29f61efb060b85a5d79fb2e016e7ec28b4c8959cfd8516a13f45c029fa90e4b871dc29f615650ea3852e42c327739647e613f7676af65d0a5c871dc2c3277390ab2b23f62c8a16770f0da7d44a865d0fd8f8287d45a2fa1630d07ec7acc3ffeb77d0b09859cc3ce614b7055b8243c15fe09ff04c2bd2f36efb1fff7d3e8750c3a7209390e8eb8df439ae16d70abb8217c38be1e5f0b119b7cc13cef6e905fd97cbc151de37d8fff9167dfafa1f3758de7f5f62c46d97d0600821243fc209110a88878dc166e17370b5b9b7cc15ce0afb77848571c3e0a43f105ab765f610021f894f3e82044182214c90a9b830c5a2fb092b0e9582cac3d960bcb0be5829ed7cfb087b041da79733cfbce7d0afb87fdd0979ce7ddb3e855fc39fe84bcdb3ef19f428fe6df3531c9fcbc13cdc67dfa5e8788d4979fa7d8fffb4ef5d77ad47d593e855dc38be1e5f04c2a11f364fb827d0fcb87ddc2bee1ff77e96873db04fb1d1d22ff997fc8b3e97bd04c2a11f439fe1cb70abfaf4b4397dd47d85d282b5c153e179f0a2fb12f308fbbfbd543e85c74679e2c9f0fc7a587350fb887d0e6b9edfb10fb459f483e854dda0fbb21d0beb641f616ea1fff32ffa32f5f17af6e906276fef62bc21d1d63de9167c8bfe65ff4bdeb6ef43c46fd2d0f9f65ef63ffe08ff7e96822fb8f7b1cd70a4f87e7d35da1e9eedded17fccbfef8bcf5dec7f842dae1dd70f1b82cddfa5a1fd6e9def8ef43a3abdbcf1dec2e9415ae0a9f0bcf8517d9179bdbd840087e25537a1f01040883044119214c90a9bb56f61862092b0e9582cac3d960bcb0be5828ec14f6087b041db7973537b1fff48de8717c2fbeb1bd8b3f823fd097991bd84c2b0af55d7a8abd05ce878dc2bee157f476eb9af54c71aebd8b6b855dc173e1e5f476ebdba4151ee6bdae40a9af611f616fb0efd853ec3df60bfb060b85a5c13ce2e011d0562af68b3e84bd059b87fdc39fef4bcf15ee0d75e9f27a0ae15ec5cdc101eacbd047d853ec182e0a2d36706b2f66d9a5c81465efdba4109df4bdfc5e82a7c28be095f545eb5873497b1d1d425e712f7fa5a099ec25ec5215de11f8bdc85e82b7c38fe1d7f7256aa2f61696c8bd8e8eaad73117b871943c07c2f62aba16bd10d49d04b217b08010f5eb1f7429aa1cd5056a85b5413be083f048082c042f7aea1d05baadcf7cfba170904d282d2c3a3ad33d559e8750cdbe616f578dcaee4411bdab3df01e85d7d05ba933d6bee8237ba67b1ea1192664cf65dd28f0964dc87a85fa79833dcfd4bd973fa7b913d6896a4ed518420bdb0f658756c14f6e93d629e87acc2b66ab09041e8d3d38a7b1eb305b987f742a9a17510fe89e5a3d27b1eb3449e82a4da001893d8f5985ccc135a0a8b1e50644f63d66351934659a22cb9963c510a42b48f5ecbab3b5339c823bc297208b9060b8564c2aca14fb0e73b2134ee720baf050f9992c3bca173304ca94de43da6171b0aae8bea3a47b0c010424826f42caa2e010a658725c152e169750ee8fd8429f60afb0f7d831043b0e1d47060b8781c2a8e0a670b73852e411721ec104e085664ee720bd924499f3c4c0e209430f04ab3a3c07b1f8947ee94124ba7af75972dc8564c2fb609290a388572c3e558fdd846f9bd843d42d7dd8a4e8cd0c7569e7ddfb9ab96743d1dc7dde16e8287527bad3dd55eeb2d742a666f80d5eec2695f0ba0b4b6b46a61753bb9d3dd8b11a777327bb1ebd0e3eac1b5b1ba171d048e87e3dddba09beceeec7475ad1a0bff5cee82dd596bad35d058e87874134a1fbf255785214e79e) (ReplayFast.packedGroup 6 0x1c970b0bb6535b9faeb8d31ff8533bb4271fff5bb1a884c13fe0c0f0bef859fc11fe0b1d0f30830b4f8d5a213eb46b108df43a846d6b0e824fd34c59c13c7718300410921fff5771b8f8c13fe15ff045b8303c141e15cf0e2f8297c2fbe1fdf0b3f879fc11fe14ff0edf877fc189e1da50ace85ba5ec5ac46d5b768252c3f2a16550baa9d0cc295e1c97054b85a5c3d2e14fb057d87bec17f61f070ec38211c2df615877a2285875a7c6a3890b1487824fde2de2ce9f1c7ffdc0da08bef1f1f978c3abe17ff0bbf82ffc3a1e16ff0f7f878fc16be093f058785f3c136e906d0b74a698bcbc7aee30e65bbb8d629a0bb70ba787d3c119e0acf0f678273c3b9e0bcf0e6785c3c3b4a159d7f718261520da094eff71ed7354f9a0a236d668253bddc716cf7a566bb8e2e5a1e1d5b7163b8e2cae16e942166db8e3ffe976304a582d2c112a1c950b4a87a55c3dabaa34d0ebd38c176e1f4f046782b3c2d9e1ecf04e78573c3b9e0bcf0be78a7edd4c6c0234b16856941446a7cd0b4ea62b3e9c71fff5bb1b938d60da08fef271c30b561c6c4237d0eb5a3508dad4235436ba8757632093f43518c73d0a11b0e38fff827fc2bfe0c0f05078297c2fbe1fdf0b3f879fc3bfebb197b1687275d71a169d06276dd8e3ffefe2d0a7f65d8e3f121eb30fffac58c39920ba50bd287e9410ca1cd70b6b879dc2aee174f0a4f8727c173e1f9f042f8717c2cbe1e5f78b1854cc2dd20c2d7611828bd2a86098544b1825743d3edf43646182a3c114a0aa5040f85dbc2b261fb17c61bced4bb9989638a4294de3e2c716e94d0e6c58e3f121eb30fffb298c2f3a1f9d051b87bdc159e1cdf043f859fc12fe16e97b316398e185aa6ccfb31e11b4297a0bdb0fed87b2c179616cb051d82e6cf4160c2d445e6698f454616aef531c2615b43a094ee531c5ba410021fff72318220410ae0bb70bbb82fdc181e160f7d0e854cc185ad2c30e86b518c15861c8504b096263a8c71fb704c2bf90bc8c71ebd0fffb588d2f46167d0a5b82adc121e1dcf04af828fc15fe09ff54369f6442f76087b0f6582f2c2d960c2d67d1bbe8c130aafa2f7d1ecf0d5f4731cf0e5773e8faf46b3c30e57872159211d7a38582aa9c32f471fff7f91b87b57546d9a305078573c14be17df0fef879fc11fe14ff0eff87ffde88a0c2d0a57aec65d96285a30ad2a1c64189ec5a33a1985a5c3df616fb0b7397205db1aa1dd0f3785214b9adc5a38b4eb9e330b47bb197658bda059585d9a38600826f51d461fe9040c87d3c119e16cf0f678273c2f9e8b697251828b5bd4617d9601177a8e129e098505118569573e21738c751ec1b5ad1aea1d6b0eb92b58d460a2d6d5171a8f743a0abec351e92b5e97a16aedd51c595d0859daa3d251b0a8d60dafe2d4216b5a35d43ad423049fa8a8de88a16aed151c26154445c2a38600826f43fd208190b2b8233c3d9e09cf0be7b928d804609850511abbf42e71e4a3dd0e8533b49471e5574518595c119e1ecf0be7856958045e8a3d836bf8b5085ad68d750eb508c127ea0a37a228e34b41471e4f5591aec8c2d5dff238f5e87ffc2a66cb23053e8788c2a6e0b370ffb87b3c28be1ddf0e3f823fdb64617d904c2aec8e185ac7dced91c7cbc16eaecf8f591c30b5b1b9ab238616ad08b9647ad230b84830b410021ebd0fffb748c29aa1cd504eb8577d5c4617deee91ebb74100290c30fc46b48e10021f890fffb848c3e021fe10408830443f2e1657056b8575c2c6e1d370f9b8315c185ad07d0e86b00b56247095704c2a550dbe85e123840087af43ffee2230a6a873542bbe17df0616ab88fa67ad2234d1182b0c7bc9b6238b4fba88bac4709bd0fff873f42c261cb7061f873fc2bfec2235b166688e3a86b222f511f088c11aa1dd70fbba888ce811b2238616ae08ba4472ee90b7a6488e185af4bcf111c30b5c579a2238616acf0b84470c2d55ae6088f7846ba1d0f4f6f08e3a1a0c2d0a429c3c3d8471c85145e9fe14d70a232f0b8d6d08e2e12aa1cea11f5a34161d9423af419628c5b529e5ce211c26f439fab62cfc11c30b52a85b8238600826f54586bfc30ff482064176e1f4f046785b3dff86c0230516a008b8047f44504a76008f5dfa1f38ffe1ec874299dbfc3d7e1823542eee16df55ae6bf0f6f8608570eeb878dd56b9b7c3d3e182cc43eee15f755ae69f0f37860977054f85e7d4b86f4bd0b1766f0f27860b9d04fb82b7d6786a5c30b976cf0e2fb2f8bce9e1c5f65158593c3ff61a870ce812d1c34ee1aad743f6e1c854bbc6770e125a3f6f72e1bd70d143a1fb6fae1e970c3e1eaedd1e96874bbcb870a9d66da6970e390ae09d581685b2c3b961fcb0f6582f2c10560bdb0f3d854ec9ef29e5ce8e1f4b0d643af4450a976870e3dee1cdf7a2282cbbfd8717d94961a2b0c3dee53e505ed87f6c3d960bcb0b65828ec1736087b0f5ea1c64f416fac38efa82fd43e6608b30ac18200ca211cac3b06ca3883158790bd696187435fc85d2c3d90e853db25870b770e6fbe2f3458708010fc485c043e021fe104088304429921f970b2b82b5c2bae1637683e87435805a09570becb7d0d4185f8c38e558586c2f76148904a285b142e65c8c3840087e258186f4bd0f80a430e10220c115061d3ffdab79c0c38e6b82a3d41b216235b6e77d0e3f121eb304d2bb50c2f4a1fa50e6b8527d4e861d430a42b8d0b4e87d3430bb785214132a70f10b8d8226c2b261ecb05e5828ec10f67a0b045974d0fecbabf2d170078d0ee1e209950b8d8226c3d960bcb0b6582e6d91f1ed43840087e25e97a1f010408830441422e542caa1c7a8541f9e5438516b450c2eaeb94368bebc87372871d43577e852e42c3214850ab285ee4f41665e104f57450e290a0a3168be8750decba68cb4fd47f90e10021f890fff82204166217310f98822c429620b490ba487d2412ee09f705fb85fdc181e1e0f0e8082924129282dd598187a84effe09a576418750c3f8615c336f98739c15ce16e70f738279c29f60afb0f7d857ec17f60a070f838761c3a8e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x92230e576a14e3f121eb351c985e743f3a0a370f7b82b3c28fe157f5d8982d2d5f260b0504c2a398c165daf93ebc9a1a4d76260b4b054aa398baf270b2f0b7487af57626153305a5b064c297af82305ed87f6d34461ecb05e585b2c1736087b0616a1c65f585a3938b74820043f121fff7549a464c3fc20811060887e5c2cae0ad70b1b874dc3e6e1cb70b0085925e92617d754c9aec4c16960c2d50616a64f7626153305a5b064d69260c2d58916464f76260b4b0616b22f3832709bd0fff8235415fa15d70bbb8727c2dbe1ddf05ef87f7c147e163f0b74bea4c130a092f4349e38b57625fa93dd89854cc16961d1d5b117aa4e10021f890fffaec4c16620b49042b82edc12ee177704fb85fdc181e1e0f0f008292531261fb70e8ead24de9271d0d68496d24e185abb130561abb8d76260b4b0e4282584ae4662bb4a116624f762609850e8eaec4c2a660b4b0616b4f0ba127bb1305a5ae873c12709b305ce827cc2c6e09f70b6782e7c15be1c7f053f875fc16fe16e95d89a9c4c130a8e2d0b9769c4f7626153305a587475d445bb138fffa704c15d29a1d70f6aea8da95a1fff6a89bf44c13fe0c0f0bef859fc11fec474fe89eb44c176e08cf0f678773d8899ad13fd0ea11b550daea1d5836b11d3aa271fff6289b684da8460a0ee289c3004137a1fff577187fa410320bb70fa78233c159e1ecf04e78573c3b9e0bcf0be78733d16d2094f0511826142b4aa7cd0b9ca7b343d3a1d470ba3853ec3df6) (ReplayFast.packedGroup 3 0x5d898747410021ebd0fffaec4d8326a1530a6a8735415aa16d504eb8775c16ee1f7704678527c153e1cdf056f8277c2bbe17df041f830fc12020b010bde82dd5caa61e2f04c2830b42dd2b73cf2a9eec4c15860c2d5d8982d2c2dea159b05cd85e6c3d960bcb0be5856ac14f61fdb0a3d8bda53cb9a153cf2987e7c2dd2aee35d8982d2d04459e538fffbd94c13fe167f047fa8e4beca71ebd0f59b824d64a61c7d0f11825cc2a6e0b3705fb87fdc3d9e145f0e7f82dd5832616e975916c94e3d66a8530b09859cc296e0ab70b078243c3b9e0aff5771aec4c16967d910bdd87b2c2b562f697a49a114c130a6b710e576114f5dc6bb1305a59adc58326))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| pos 17 ||| neg 22 ||| pos 28 ||| neg 32 ||| neg 36 ||| neg 48 ||| neg 96 ||| neg 103 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 17 ||| neg 22 ||| pos 28 ||| neg 32 ||| neg 36 ||| neg 48 ||| neg 96 ||| neg 103 ||| neg 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 17 ||| neg 22 ||| pos 28 ||| neg 32 ||| neg 36 ||| neg 48 ||| neg 96 ||| neg 103 ||| neg 107)) (b8 : f 8 = true) (b17 : f 17 = false) (b22 : f 22 = true) (b28 : f 28 = false) (b32 : f 32 = true) (b36 : f 36 = true) (b48 : f 48 = true) (b96 : f 96 = true) (b103 : f 103 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 34, 45, 56, 65, 73, 97, 193, 207, 215] := by
    by_contra hno
    have : (neg 8 ||| pos 17 ||| neg 22 ||| pos 28 ||| neg 32 ||| neg 36 ||| neg 48 ||| neg 96 ||| neg 103 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 34 ||| 2 ^ 45 ||| 2 ^ 56 ||| 2 ^ 65 ||| 2 ^ 73 ||| 2 ^ 97 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 215).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h34 : (2 ^ 34 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h56 : (2 ^ 56 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h73 : (2 ^ 73 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h34, h45, h56, h65, h73, h97, h193, h207, h215]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 34/2=17 by decide, show 34%2=0 by decide] at ek; simp [b17] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 56/2=28 by decide, show 56%2=0 by decide] at ek; simp [b28] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek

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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b17 : CertH5.Sinz.extAssign p w 17 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (17 : Nat) = CertH5.slot 16 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (16, true, false) (by decide)).mp ⟨i, (coord (q i) 16 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b28 : CertH5.Sinz.extAssign p w 28 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (28 : Nat) = CertH5.slot 27 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (27, true, false) (by decide)).mp ⟨i, (coord (q i) 27 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  exact Packed32Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b17 b22 b28 b32 b36 b48 b96 b103 b107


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
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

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
  have b96 : CertH5.Sinz.extAssign p w 96 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (31, false, false) (by decide)).mp ⟨i, (coord (q i) 31 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed32Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b96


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
  have b32 : CertH5.Sinz.extAssign p w 32 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (31, true, false) (by decide)).mp ⟨i, (coord (q i) 31 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed32Bank.L3Data.block (CertH5.Sinz.extAssign p w) result b32


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 :=
  (Packed32Bank.R0.main (Packed32Bank.R1.main (Packed32Bank.R2.main Packed32Bank.L0Proof Packed32Bank.L1Proof) Packed32Bank.L2Proof) Packed32Bank.L3Proof)

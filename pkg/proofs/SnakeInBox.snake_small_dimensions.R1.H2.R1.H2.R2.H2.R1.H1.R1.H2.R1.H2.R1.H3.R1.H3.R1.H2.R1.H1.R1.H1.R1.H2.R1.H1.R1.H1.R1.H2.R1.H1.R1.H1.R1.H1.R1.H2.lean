import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  (∀ z ∈ ([(59,false,true),(59,true,false),(31,true,true),(37,true,true),(55,true,true),(15,true,false),(7,true,true),(38,true,true),(44,true,false),(21,true,true),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(59,false,false),(59,true,false),(31,true,true),(37,true,true),(55,true,true),(15,true,false),(7,true,true),(38,true,true),(44,true,false),(21,true,true),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ (s i == s 0) = false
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 1275109379) (.fork (leaf 4496334851) (leaf 1275125763)))) (.fork (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))) (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139))))) (.fork (.fork (.fork (leaf 9060786307) (leaf 9866092675)) (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 9329238147)))) (.fork (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 9866141827))) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 13087432835)))))) (.fork (.fork (.fork (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387)))) (.fork (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843))) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963))))) (.fork (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 78582687194285503361908741) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755)))) (.fork (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939))) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39035280089091))))) (.fork (.fork (.fork (leaf 79187223900077411688054791) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 83022725570691) (leaf 91818818592899)))) (.fork (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227))) (.fork (leaf 109412615250051) (.fork (leaf 1122313) (leaf 13745036271623)))))) (.fork (.fork (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 13745036271621)))) (.fork (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741))) (.fork (leaf 40133852209157) (.fork (leaf 22541666230281) (leaf 40133852274697))))) (.fork (.fork (.fork (leaf 40134926016521) (.fork (leaf 79791760605869319544422404) (leaf 92918464454791))) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943)))) (.fork (.fork (leaf 92918464454789) (.fork (leaf 92919001325701) (leaf 110511187370117))) (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110512261177481)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110512261243017) (leaf 118482109704489460334379140)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221748859011))) (.fork (leaf 94018647187587) (.fork (leaf 1155085) (leaf 15944059559941))))) (.fork (.fork (.fork (leaf 24740152582149) (leaf 42332338626565)) (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 42334217707533)))) (.fork (.fork (leaf 24740957888517) (.fork (leaf 42334217805837) (leaf 86321394720901))) (.fork (leaf 112710479093893) (.fork (leaf 119691183116071077963448452) (leaf 119691183188135269071143044)))))) (.fork (.fork (.fork (.fork (leaf 1171471) (leaf 17043571204103)) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799)))) (.fork (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 25840603750407))) (.fork (leaf 96217938911367) (.fork (leaf 120295719821861886777966726) (leaf 120295719893927177397289094))))) (.fork (.fork (.fork (leaf 1187857) (leaf 9346855575561)) (.fork (leaf 44531361898505) (.fork (leaf 44531361882121) (leaf 82208726765350394861289480)))) (.fork (.fork (leaf 82209907429028706310520840) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))) (.fork (leaf 82209907429036952849055752) (.fork (leaf 79724190736521) (leaf 114908697059469))))))) (.fork (.fork (.fork (.fork (.fork (leaf 114908697059465) (leaf 114908697043081)) (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)))) (.fork (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731))))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941)))) (.fork (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))) (.fork (leaf 46732801155093) (.fork (leaf 46732801187861) (leaf 46732801122309)))))) (.fork (.fork (.fork (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))) (.fork (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 122108149311589196837830788))) (.fork (leaf 122109329903209914249134212) (.fork (leaf 122109330011296305306026116) (leaf 122109330011298504329281668))))) (.fork (.fork (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279)))) (.fork (.fork (leaf 47832447000599) (.fork (leaf 47832447049751) (leaf 47832446984199))) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 118208171532423) (leaf 122712686017380005652349062)))) (.fork (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717087114120544390) (leaf 122713866717090412655427718))) (.fork (leaf 1253401) (.fork (leaf 13745439023113) (leaf 31337759301653))))) (.fork (.fork (.fork (leaf 31337759301641) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)))) (.fork (.fork (leaf 84628054252200188107194376) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344))) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 3959660571)) (.fork (leaf 2080595987) (.fork (leaf 1812094987) (leaf 3959644179)))) (.fork (.fork (leaf 3959644171) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))) (.fork (leaf 10537361547) (.fork (leaf 12550660251) (leaf 10403078283))))) (.fork (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429))) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883))))))) (.fork (.fork (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 121506572230797)))) (.fork (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351))))) (.fork (.fork (.fork (leaf 34636696870927) (leaf 52228882915343)) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)))) (.fork (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 105014032031887))) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))))) (.fork (.fork (.fork (.fork (leaf 106113677910169) (leaf 123708011454623)) (.fork (leaf 106113677893785) (.fork (leaf 123708011454621) (leaf 123708011454617)))) (.fork (.fork (leaf 123708011454609) (.fork (leaf 1335331) (leaf 54428308889603))) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))))) (.fork (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528894275589)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 88255274414891845003001860) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557)))) (.fork (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 125905692565637))) (.fork (leaf 125906229436549) (.fork (leaf 126945623585576176900653188) (leaf 1368103))))) (.fork (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 56628540203047)))) (.fork (.fork (leaf 88858040197222780681601030) (.fork (leaf 88859811120685952419553314) (leaf 88859811084653856798556166))) (.fork (leaf 88859811120682653817520134) (.fork (leaf 100617059377319) (leaf 96218610196615)))))) (.fork (.fork (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127550160291368085226799238)))) (.fork (.fork (leaf 1384489) (.fork (leaf 22542605918217) (leaf 57727112241189))) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))))) (.fork (.fork (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)))) (.fork (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898317))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59927477723179) (leaf 59926403964941)) (.fork (leaf 59926403915789) (.fork (leaf 59927477723149) (leaf 90671650296583557193433100)))) (.fork (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))) (.fork (leaf 90673421238059478307602444) (.fork (leaf 103915460059301) (leaf 129363770354696766184784012))))) (.fork (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 34637770743823) (.fork (leaf 61027123585067) (leaf 61026049810447)))) (.fork (.fork (leaf 61027123585039) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))))) (.fork (.fork (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 129968307114531869905174670) (.fork (leaf 1450033) (leaf 62126769446959))) (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 62126769446929))))) (.fork (.fork (.fork (leaf 106114751783081) (.fork (leaf 106114751766697) (leaf 106114751733905))) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))) (.fork (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 33538661834773))) (.fork (leaf 29140480991253) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337364)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)) (.fork (leaf 103915996995749) (.fork (leaf 134702859460787) (leaf 134702322573477)))) (.fork (.fork (leaf 134702859460773) (.fork (leaf 134702859460757) (leaf 134702322458773))) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212))))) (.fork (.fork (.fork (leaf 131781917195880447467618452) (leaf 1499191)) (.fork (leaf 65425170161715) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))) (.fork (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))) (.fork (leaf 93696104730988573316399126) (.fork (leaf 135802505322675) (leaf 135802505322663)))))) (.fork (.fork (.fork (.fork (leaf 135802505322647) (leaf 135801968320663)) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453874649108426571926)))) (.fork (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581))) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 35737953542185))))) (.fork (.fork (.fork (leaf 35737953542169) (leaf 35737953443865)) (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 136902151184567)))) (.fork (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 106115288604825))) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243)))) (.fork (.fork (leaf 138001528610971) (.fork (leaf 138001260044443) (leaf 1548349))) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))))) (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735)))))) (.fork (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))))) (.fork (.fork (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 192))) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 8657575999)))) (.fork (.fork (leaf 4362575929) (.fork (leaf 8657575997) (leaf 4362543153))) (.fork (leaf 8657575993) (.fork (leaf 8657575985) (leaf 792320313167227029817276104736)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953575613) (leaf 12953575601)) (.fork (leaf 12953575585) (.fork (leaf 12953559217) (leaf 12953559201)))) (.fork (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))))) (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301)))))) (.fork (.fork (.fork (.fork (leaf 42336097181701) (leaf 55531042054213)) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 55531042086981)))) (.fork (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125907571875973))) (.fork (leaf 136617030250594996665729156) (.fork (leaf 136617030286625992707948676) (leaf 1630279))))) (.fork (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967)))) (.fork (.fork (leaf 56630687948871) (.fork (leaf 98531217821732469624815622) (leaf 127007083520135))) (.fork (leaf 127008023044231) (.fork (leaf 137221566956385805480247430) (leaf 137221566992417901034094726))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1646665) (leaf 57729259987013)) (.fork (leaf 57729259986953) (.fork (leaf 57729259970569) (leaf 57730333745161)))) (.fork (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754527523827993837576))) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 114912455598217))))) (.fork (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))) (.fork (.fork (leaf 1679437) (.fork (leaf 42336231399437) (leaf 59929625469003))) (.fork (leaf 59928551710733) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)))))) (.fork (.fork (.fork (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 121510062301381) (leaf 130306155323589)))) (.fork (.fork (leaf 121510062301325) (.fork (leaf 61028197556239) (leaf 61029271330887))) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438))))) (.fork (.fork (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 1712209))) (.fork (leaf 62127843434573) (.fork (leaf 62127843434569) (leaf 62127843434513)))) (.fork (.fork (leaf 62127843418185) (.fork (leaf 62127843418129) (leaf 62127843385361))) (.fork (leaf 123709085556937) (.fork (leaf 123709085556881) (leaf 123709085524113))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140244250453817950360633488) (leaf 140244250521373594172883088)) (.fork (leaf 102158438020455122562727954) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)))) (.fork (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 64327672045651))) (.fork (leaf 46734814781461) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))))) (.fork (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 134705007206611) (.fork (leaf 121510330785941) (leaf 134705007206597)))) (.fork (.fork (leaf 134705007206549) (.fork (leaf 134704470204565) (leaf 141453323896930263275028676))) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323896930263274913940)))))) (.fork (.fork (.fork (.fork (leaf 1761367) (leaf 47834326425623)) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)))) (.fork (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 135804653068499))) (.fork (leaf 135804653068487) (.fork (leaf 135804653068439) (leaf 135804116066455))))) (.fork (.fork (.fork (leaf 142057860602721072089546950) (leaf 142057860602721072089546902)) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 1777753)))) (.fork (.fork (leaf 48934106603593) (.fork (leaf 48934106603545) (leaf 48934106505241))) (.fork (leaf 48933972287513) (.fork (leaf 103972048137830297584173080) (leaf 103972048137830297584074776))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136904298930391) (leaf 136904298930389)) (.fork (leaf 123709622493337) (.fork (leaf 136903762026697) (leaf 136904298930377)))) (.fork (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345))) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771))))) (.fork (.fork (.fork (leaf 1810525) (leaf 68725718556749)) (.fork (leaf 51132995575837) (.fork (leaf 68725718556701) (leaf 68725718491165)))) (.fork (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 123709890928797))) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653)))))) (.fork (.fork (.fork (.fork (leaf 143871470688569400049107100) (leaf 1826911)) (.fork (leaf 52232641437727) (.fork (leaf 69825364418591) (leaf 69825364353055)))) (.fork (.fork (leaf 105785658228184424664186910) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (leaf 140202833862815) (.fork (leaf 144476007394360208863641758) (leaf 123710025212113))))) (.fork (.fork (.fork (leaf 123709890896033) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512))) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)))) (.fork (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 7181492323) (leaf 7718363235)) (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491)))) (.fork (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 876496006111077417330701516834))) (.fork (leaf 15504023779) (.fork (leaf 15369789635) (leaf 15369789603))))) (.fork (.fork (.fork (leaf 15504007363) (leaf 15504007331)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731)))) (.fork (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264549)))))) (.fork (.fork (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 134706081079523))) (.fork (leaf 130307497681093) (.fork (leaf 134705544192197) (leaf 134705544192165))))) (.fork (.fork (.fork (leaf 125909316706469) (.fork (leaf 1892455) (leaf 61029942616163))) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279)))) (.fork (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743))) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411)))) (.fork (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703))) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))))) (.fork (.fork (.fork (leaf 1908841) (leaf 62129454243913)) (.fork (leaf 62129454243881) (.fork (leaf 62129454227529) (leaf 62129454227497)))) (.fork (.fork (leaf 62129453998121) (.fork (leaf 108807751456828358694338600) (leaf 136904835915977))) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593)))))) (.fork (.fork (.fork (.fork (leaf 136904835899561) (leaf 128108474212521)) (.fork (leaf 136904835670185) (.fork (leaf 1925227) (leaf 67627280851043)))) (.fork (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723))) (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989))))) (.fork (.fork (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605))) (.fork (leaf 62129722466349) (.fork (leaf 148707174052606756505026764) (leaf 1957999)))) (.fork (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071))) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140203773452463) (leaf 149311710749391465442230478)) (.fork (leaf 149311194236051052899713198) (.fork (leaf 1974385) (leaf 62129856946281)))) (.fork (.fork (leaf 70926084202605) (.fork (leaf 62129856946257) (leaf 62129856913489))) (.fork (leaf 70926084186217) (.fork (leaf 62129722695761) (leaf 70926084153425))))) (.fork (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225344864161882050265136) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)))) (.fork (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491))) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643)))))) (.fork (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727329169461)))) (.fork (.fork (leaf 64328208916533) (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582389300))) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))))) (.fork (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 151125025714356761367576756) (leaf 2023543)))) (.fork (.fork (leaf 69826975162455) (.fork (leaf 69826975162423) (leaf 69826975031351))) (.fork (leaf 65427854778423) (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519461942))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055)))) (.fork (.fork (leaf 136905775308983) (.fork (leaf 151729562420147570182111414) (leaf 136905775554777))) (.fork (leaf 136905775456473) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992))))) (.fork (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))) (.fork (.fork (leaf 8523833451) (.fork (leaf 8255332459) (leaf 8255332411))) (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)))))) (.fork (.fork (.fork (.fork (leaf 16980599003) (leaf 17114816731)) (.fork (leaf 17114816699) (.fork (leaf 16846315755) (leaf 16846315707)))) (.fork (.fork (leaf 16846250203) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938))) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))))) (.fork (.fork (.fork (leaf 68727732019293) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460))) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757)))) (.fork (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919)))) (.fork (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311))) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041))))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 141304358969537)) (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201)))) (.fork (.fork (leaf 141303956119745) (.fork (leaf 4210947) (leaf 4235779))) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (leaf 4227333) (.fork (leaf 4210951) (leaf 4260103))) (.fork (leaf 4227337) (.fork (leaf 4276489) (leaf 4227345))))) (.fork (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4227349)))) (.fork (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))) (.fork (leaf 4325657) (.fork (leaf 4210971) (leaf 4243739))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741)))) (.fork (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4342047))) (.fork (leaf 4243749) (.fork (leaf 4276517) (leaf 4210983))))) (.fork (.fork (.fork (leaf 4260135) (leaf 4276519)) (.fork (leaf 4227369) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291))) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909)))))) (.fork (.fork (.fork (.fork (leaf 4358445) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4358447) (leaf 4210995)))) (.fork (.fork (leaf 4243763) (.fork (leaf 4276531) (leaf 4325683))) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533))))) (.fork (.fork (.fork (leaf 4358453) (.fork (leaf 4210999) (leaf 4260151))) (.fork (leaf 4276535) (.fork (leaf 4358455) (leaf 4227393)))) (.fork (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))) (.fork (leaf 4211015) (.fork (leaf 4227401) (leaf 4260169))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4292941)))) (.fork (.fork (leaf 4342093) (.fork (leaf 4211023) (leaf 4260175))) (.fork (leaf 4342095) (.fork (leaf 4276563) (leaf 4325715))))) (.fork (.fork (.fork (leaf 4227413) (leaf 4243797)) (.fork (leaf 4342101) (.fork (leaf 4211031) (leaf 4260183)))) (.fork (.fork (leaf 4342103) (.fork (leaf 4227417) (leaf 4276569))) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4211043)))))) (.fork (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4211047)))) (.fork (.fork (leaf 4227433) (.fork (leaf 4276585) (leaf 4227441))) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361))))) (.fork (.fork (.fork (leaf 4358513) (leaf 4227445)) (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4211067)))) (.fork (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755))) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 4260223)) (.fork (leaf 4292991) (.fork (leaf 4358527) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))))) (.fork (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4473225)))) (.fork (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4407695))) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4424081)))))) (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4473237)))) (.fork (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239))) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))))) (.fork (.fork (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707))) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (.fork (leaf 4440477) (leaf 4407711))) (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4424101)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440485) (leaf 4473253)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4473255)))) (.fork (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723))))) (.fork (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))) (.fork (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647))) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4424117)))))) (.fork (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271)))) (.fork (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4489661))) (.fork (leaf 4555197) (.fork (leaf 4407743) (leaf 4456895))))) (.fork (.fork (.fork (leaf 4489663) (leaf 4522431)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))) (.fork (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133))) (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4407751))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456903) (leaf 4473287)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))) (.fork (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4424145))) (.fork (leaf 4489681) (.fork (leaf 4407763) (leaf 4522451))))) (.fork (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4473303) (.fork (leaf 4424157) (leaf 4440541))) (.fork (leaf 4489693) (.fork (leaf 4538845) (leaf 4407775)))))) (.fork (.fork (.fork (.fork (leaf 4456927) (leaf 4489695)) (.fork (leaf 4522463) (.fork (leaf 4424161) (leaf 4456929)))) (.fork (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849))) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))))) (.fork (.fork (.fork (leaf 4555235) (.fork (leaf 4407783) (leaf 4424173))) (.fork (leaf 4440557) (.fork (leaf 4407791) (leaf 4456943)))) (.fork (.fork (leaf 4489711) (.fork (leaf 4424181) (leaf 4440565))) (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4456951)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257)))) (.fork (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))))) (.fork (.fork (.fork (leaf 4489725) (leaf 4407807)) (.fork (leaf 4489727) (.fork (leaf 1204235) (leaf 1138707)))) (.fork (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731))) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))))) (.fork (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627)))) (.fork (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915))) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))))) (.fork (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560)))) (.fork (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 14362001419))) (.fork (leaf 14362435670) (.fork (leaf 1794059) (leaf 1794187))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))) (.fork (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667))) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 10200743955))))) (.fork (.fork (.fork (leaf 10201751576) (leaf 286739)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443)))) (.fork (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523))) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526)))))) (.fork (.fork (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883)))) (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 14227767315))))) (.fork (.fork (.fork (leaf 14228283476) (.fork (leaf 14362001427) (leaf 1794067))) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856)))) (.fork (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))) (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 95667712540696)))) (.fork (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680))) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688))))) (.fork (.fork (.fork (leaf 109961363914776) (leaf 116558433779736)) (.fork (leaf 117657945423896) (.fork (leaf 14698086424) (leaf 123155503644696)))) (.fork (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 10201489432))) (.fork (leaf 16308699160) (.fork (leaf 11677319203) (leaf 11678277678)))))) (.fork (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363)))) (.fork (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))))) (.fork (.fork (.fork (leaf 13423108168) (leaf 14227767331)) (.fork (leaf 14228414548) (.fork (leaf 14362001443) (leaf 14362632278)))) (.fork (.fork (leaf 1794083) (.fork (leaf 1794211) (leaf 15033172003))) (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1335403) (leaf 1925283)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411)))) (.fork (.fork (leaf 1990819) (.fork (leaf 11677425710) (leaf 12550783022))) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806))))) (.fork (.fork (.fork (leaf 116559910174766) (leaf 117659421818926)) (.fork (leaf 14698266670) (.fork (leaf 123156980039726) (leaf 11677818926)))) (.fork (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406))) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180)))))) (.fork (.fork (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 109963242962996) (.fork (leaf 116560312827956) (leaf 117659824472116)))) (.fork (.fork (leaf 14698315828) (.fork (leaf 123157382692916) (leaf 12080472116))) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 12214296630))))) (.fork (.fork (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478))) (.fork (leaf 109963377180726) (.fork (leaf 14698332214) (leaf 123157516910646)))) (.fork (.fork (leaf 12214689846) (.fork (leaf 12214755382) (leaf 16308944950))) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 14227767355) (leaf 14228611156)))) (.fork (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107))) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603))))) (.fork (.fork (.fork (leaf 1925179) (leaf 1532011)) (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715)))) (.fork (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691))) (.fork (leaf 13423370312) (.fork (leaf 14227767363) (leaf 14362001475)))))) (.fork (.fork (.fork (.fork (leaf 1794115) (leaf 1794243)) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611)))) (.fork (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315))) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))))) (.fork (.fork (.fork (leaf 1990851) (leaf 116561655005256)) (.fork (leaf 117661166649416) (.fork (leaf 14698479688) (leaf 123158724870216)))) (.fork (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952))) (.fork (leaf 16309092424) (.fork (leaf 117661971955796) (leaf 123159530176596))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14227955796) (leaf 15772319828)) (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 123159664394326)))) (.fork (.fork (leaf 14362173526) (.fork (leaf 14362239062) (leaf 16309207126))) (.fork (leaf 15034179680) (.fork (leaf 1794155) (leaf 1925339))))) (.fork (.fork (.fork (leaf 1794163) (leaf 1990875)) (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 15033327712)))) (.fork (.fork (leaf 16309289056) (.fork (leaf 1990763) (leaf 1925235))) (.fork (leaf 97) (.fork (leaf 1275158531) (leaf 95117487743109)))))) (.fork (.fork (.fork (.fork (leaf 95118293082253) (leaf 95118293049477)) (.fork (leaf 112711552966797) (.fork (leaf 119691183188135269272494218) (leaf 43432789794823)))) (.fork (.fork (leaf 43433863667727) (.fork (leaf 87420906365063) (leaf 96217938927759))) (.fork (leaf 120295719893919480815894662) (.fork (leaf 103915460059277) (leaf 130304812884109))))) (.fork (.fork (.fork (leaf 129361999467265690067828876) (.fork (leaf 105015105904783) (leaf 105015105872015))) (.fork (leaf 103915996881045) (.fork (leaf 131779851142528144019587220) (leaf 65424633159703)))) (.fork (.fork (leaf 132386453901671256282251414) (.fork (leaf 106115288703145) (leaf 55531042021381))) (.fork (leaf 117111478853765) (.fork (leaf 125908377182341) (leaf 127008023060679)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118210990497927) (leaf 128107132035271)) (.fork (leaf 138430640403999518663131274) (.fork (leaf 114912724033677) (leaf 130305886822541)))) (.fork (.fork (leaf 139035177109789777520525452) (.fork (leaf 102762974726248130400518164) (leaf 121510330785989))) (.fork (leaf 121510330671253) (.fork (leaf 141453323878914215296663700) (leaf 65427317907539))))) (.fork (.fork (.fork (leaf 65426781003847) (leaf 122609976631447)) (.fork (leaf 122609976533143) (.fork (leaf 142056975131983386175389846) (leaf 103971162662587912732344344)))) (.fork (.fork (leaf 123709622509769) (.fork (leaf 123709622509721) (leaf 123709622493385))) (.fork (leaf 15772459235) (.fork (leaf 15772475619) (leaf 64328745918563)))))) (.fork (.fork (.fork (.fork (leaf 107598678076773038304034852) (leaf 128108474425541)) (.fork (leaf 128108474425509) (.fork (leaf 130307497681061) (leaf 146289027247455171178430628)))) (.fork (.fork (leaf 65428391780451) (.fork (leaf 147498100659037338362216648) (leaf 138004750229731))) (.fork (leaf 138004481728683) (.fork (leaf 139104127590605) (leaf 139104127393965))))) (.fork (.fork (.fork (leaf 148706731317236538923385004) (.fork (leaf 138005018599635) (leaf 68727329300565))) (.fork (leaf 68727329300533) (.fork (leaf 139104664461525) (leaf 139104664461493)))) (.fork (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 151125025727869210456785076))) (.fork (leaf 151124878140404171691163828) (.fork (leaf 113039213253971786519593014) (leaf 113038991888536552793096246))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204310323415) (leaf 140204310192311)) (.fork (leaf 151729562424653919393988822) (.fork (leaf 151729562424653919393988790) (leaf 139105067180253)))) (.fork (.fork (leaf 139105067180221) (.fork (leaf 69827243729007) (leaf 4211027))) (.fork (leaf 4243813) (.fork (leaf 4260215) (leaf 4489613))))) (.fork (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525)))) (.fork (.fork (leaf 4506065) (.fork (leaf 4440549) (leaf 4424169))) (.fork (leaf 4506089) (.fork (leaf 4522491) (leaf 16643981323)))))) (.fork (.fork (.fork (.fork (leaf 16644137080) (leaf 16643981331)) (.fork (leaf 16644202616) (.fork (leaf 136349643374616) (leaf 16643981347)))) (.fork (.fork (leaf 16644333688) (.fork (leaf 136351119769646) (leaf 136351522422836))) (.fork (leaf 136351656640566) (.fork (leaf 16643981371) (leaf 16644530296))))) (.fork (.fork (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 136352864600136))) (.fork (leaf 136353669906516) (.fork (leaf 15772336214) (leaf 136353804124246)))) (.fork (.fork (leaf 16644792440) (.fork (leaf 136354475212896) (leaf 16643981419))) (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [45, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 4 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 4 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩, ⟨extraU1, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xeb836ba0b5d01ae0eae83576055c095d00ae879703977032e0d2e8297404b838bb062e022e8217400b83f3bc1f380f3a1b9d05ce01cec3b381b3a059d04ce00cee1e9c0e9d034e86a702a76029c1c9d064e812702277c01383e3a0f1d038e0d8e82c76031c1d1d068e814702477008e0f0e838740c38343b050e010e870741838083bc1038003a1fed07f603f6c37d817da03ed0ef606f6e05ec19ed04f6807b07bb60eec06ed0d7682bb00bb7e1cec0ced0276823b003b43edb07b603b686db416d806db875b035b40ada096c016d879b039b40cda1a6c0a6de026c1c6d0636811b021b6006c1fad07d681eb06eb705d601d6876b41b580b5b04d600d687ab41d580d5be1aac0aad0156872b032b4095b0456005687cb41e580e5b86cb02cb4065a1d2c0d2d814b024b4025a1e2c0e2de062c1a2d0516808b070b60c2c042d0416800b07f3707e603e686f341798079b0ee606e6817343398139bf807307b341d9a06cc1acd0566c0598399a0ccd02660466e00cc1f4d07a681d306d360b4c034d0ea68353015378253005343c9a0e4c064d869302934049a1c4c0c4dc0898109a004d0fc607c6c0f18371a0b8d01c60ec6f836301634131a018c1e8d0746c0d18351a0a8d01460e46e0c8c048d0446802307c360f0c070d0d8682c300c378743034340a1a090c010d8783038340c1a1a0c0a0dc0418381a0c0d02060406c00183fea0ff503fa0dfafc17e807ea1df506fa02fa867d609f401f50f7a83bd01bd70d7a057a80bd439e819eb027a047a803d43ee81eebc0ee836ea0b7501ba0ebac1ae80aea097500ba0f3ae0e7406750d3a829d009d61c740c75023a821d001d7c3f681f6a07b50dda05da80ed61db40db502da826d006d70f5a075a81ad43568156b015a0e5a832d40968116bc01683e6a0f35039a0d9ac1668066a1d35069a029ae093401350f1a838d018d61a340a35011a870d030d7f810d020d4006a1fd40fd503eac37a817aa03d50eea06eae05d419d504ea807507b560ed406d50d6a82b500b5787350335409aa08d400d587d503d540eaa1b540b55c06a83aaa0d5502aa04aac02a83caa0e55032a0d2af82950095438aa0c540455042ac00a83f2a0f9503ca0dcae0b9403950eca836501656099401950f4a83a501a5786a502a54052a1c940c95812502254012a1f140f15c0e28362a0b15018a0e8ac1a280a2a0915008a0f0afc1c280c2a1a15050a010a870560c140415040a800507f9707f203f286f9417c807cb0ef206f28179433c813cbc03c83dca0ee503720d72c15c805ca1ce506720272e08e400e50fb283d901d961b640b6501b2875903597c0ac812ca01650f320732819961a640a65013287190319702320432801943f481f4b03d20dd282e9407483b4bc1b480b4a09a500d20f52c1d480d4a1aa505520152e1ca40ca502528229002961f240f25039286c902c97f01920e92834940a48124a01258789038940c4a1a240a25c0448384a0c2502120412c00483f8a0fc503e20de2f05e201e2877141b880b8b0ce204e2807143d881d8b81b106b14158a02c41cc5833101314118a00c41f45f07a203a286d141688068a1d45835101514128a01441e45c1c880c8a1a4505220122c3888188a044504220022f0fc207c281e143708170b01c20ec2836140b08130b806107a141d0a06841a8582a100a14390a0c840485f8221002143e0a0f0407050d82c1608060a1d0506820282e090401050f028381018161a040a050102870103017810102014000a1ff80ff981fe06fe417f203f81df9c1bf00bf219f904fc00fcc3df01df206f90d7c057cf80be073e419f204f808f9007cc3ef01ef207790dbc05bce03781d7906bc815e025e601781e79073c819e069e7829e009e438f20c780479821e001e43f720fb807b9c3770177203b90edc06dcc0b70337209b900dc0f5cff83ae01ae435720ab802b90e5cc1970097208b9005c0f9ce0f3807390d9c82ce00ce61d380d39029c824e004e7878e038e40c721a380a39808e070e4187204380839c00703fb20fd903ec0decc17b007b21dd906ec02ecf86760276403b21ed80ed9036cc35b015b202d90e6c066ce04d808d9006c87d603d6607581b5905ac80d60756783560156412b201581e5983960196434b20a580259c38b018b20459042c002cc3f301f3207990dcc05ccfc07303b320d9902cc04cc806661e980e99034c86a602a67014c0e4c8326409301133004c0f8c83c640e303633c163006321d19068c028cc123002321e19070c030ce1a180a19010c87060306604180819000c87fa03fa7c0fd037d20be901f40ef4837a605e819e904f4807a07ba70774037486ba415d005d30e740674813a411d001d3c3ed01ed207690db405b4c06d03ad20d6902b404b4e01681e690734819a069a60a6802690e34831a011a7f0434003487ea41f500f521ba982ea00ea43b520da805a9c135003521ea907540354c3550155202a90e540654f02540454802a43e501e5303940d9482ca406503a53834a014a4125201281e29838a018a434520a280229f0e140614810a4105000521fc983f201f2437920bc803c9c3b901b9205c90ce404e4c03903d920ec903640d64f0564016487324199009930464006487d241e900e9386d202d2406921d480d4981520252402921e480e49f819206924149202481c490624c0890109200490fc407c4e07881b8905c480e2076260d88058904c4806207a2783a201a2435120a880289872203224091208880089c3e101e1207090d840584c06103a120d0902840484f8042078241c1206081a090504c041038120c0902040404e00081ff107f881fc06fc60bf003f10ef8837c017c7867c027c403e21ef00ef181bc06bc415e202f01cf1c19e009e208f100780fb8c1ee00ee21b7105b801b8ff0eb806b8815c412e002e21e71839c019c434e20a700271c38e018e2047104380038c3f601f6207b10dd805d8f01d80ed8836c40b60136300d80f5883ac40d60356382ac00ac439620cb004b1822c002c43e620f300731f0d98059880cc43a601a620531824c004c43c620e300631c3460146202310e180618c0860106200310fe807e8f03e80de882f4407a03ba306e802e88674413a003a387b403b440da21ad00ad180b40734419a204d008d1f803407d441ea207501b5105a8c06a03aa20d5102a804a8e01501e5107288194069460a5002510e288314011478214001443f220f90079186e402e4407221d900d91c0b20132201910f480748c0d2035220a9101480e48f832401244112200901f110788c0e2036220b1101880e88e0d10051104888044078460e1006110d0882840084787040304408220810001187f803f840fc21be00be1c07c03bc20de102f00cf0c13c003c21ee107700370fe1ae00ae1017087380338409c30470007087d841ec00ec386d802d8406c21d600d6181580258402c21e600e61e06601a6105308098071860c6004610430801807e8707d003d086e84174007430ed006d08168413400343e1ea00ea1035086a802a8405430e500650812841140014387c803c840e421b200b2180c8074841a4205200921e01201e2107108188068860a2002210e108308010870410001087f041f800f830de005e080f043b801b83f02e00ce08270403803d820ec181b006b04158202c01cc1c1980098208c100600fa0c1e800e821b4105a001a0f0ea006a081504128002830f2007208190434801483809007104188204400841801007e041f0207801b81f05c001c0876041b000b0304c000c087a041d000d0386a002a0405021c800c8181200220401021f000f01e07001b01058080c0074060d00050104808040078070700030086804140004030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x254986aa87b4c162a09c50b998294c11a52e498f6982b4c19a60db31524c2dcc2e6532498bd4828a244930c0b048582d6c18b61fd3059185b8a509309c91fa88fa0240930b5906be4fe261a7616e697c4c2d6c2df20c0b04954ee2618021dc905ed85dec2c820d5106544d6261aba173292c4c5a24195139899298824aa531335c10f644c6261002163d0b6987cac19360dbd14d08308c6d621e049144c58f42da617c30fe187d8a4913165d06544e22644a216e29444c302c61130c4b0664482263f723fd10ae1835f26e131e3b0bb349c26147a30e10b994ac262d860d7c9984c30f43dba0ca89e84c2d6c51612d098b7c87d8c4a13244106954e426114208809484c572412961f2b064d828a453420d9513984e8261a461fd29504c88242dc532099e0483552441324b1042d4f0262f0e1f870bed820ec2ef61f170b638d08469613ff18ae485b4c16aa1ea90f0a8332418960c0b0f9582d6c42620a0492f8c28a41ad21e3094f8c7ecc2e6531f18b698cbc43fa60b9504d182754140a25310f354cbc62b920b5b066d8302c3e161e6b0fa58c3c251e30a1504ea4c3c614520d9504ea4fdc61a461eb297b8c5b8c718228b093b8c572418b6165b048587c2c2c961f8b066485aa42e61397185ed830ec2fb60a3b04b38325c7d8136719b9887f4a4ce317311d38c7bac2c160d8a9938c9d04131522718f858596a78e320310b2d4b1c63b9a1e231238c2c3478a216e29438c5b4c134629a1127087f4a5f631f2b064d8a6843c093bb1860587e6a576308010b6083304199234d10b984d6c615ea1709048682db468821f6a90d8c7f6c10760c7a9758c302c189536b18650828124d630b6b04ea4eac612120a289558c57241a9609cb0514835c414b134b19e00834d24963160b0695823e251630b230fe94c2c61816080a9058c2da413a93f3184408782414513731860582d6a4e630d690f024ecc611020d091998c25c4145123318625823227a631fd31698c7c2c19b535318b0585d6a4a630c0b0f954e4c610021f610f7082202426309a30fe94f8c63c7a17fd1e184d8c61002096104708220254631e4b058582baa446322d1062d4f0c63ffa1fb29618c7ae41a0a1ef9063c4e0c63f2208809418c23643eb20c949018c7c2c3f153fd18f1e87ee41b061eb893e8c7e742f513bd185b8828a257a317cd1ee84cf4619360dbc91e8c5dd41a193dd195908ca84754225d184c587e2c18161f0b064d82d6c2cb622609b68c36f44da30c0b064d4eb462bc23cd11a688332245a3090b0b254f3462bc217cd05984d3462c9624d1848582e2a71a30c0b04354a3462ece0a3c9868c28ec11f60ca89fa8c28ec12f52f5186aa87b4c2ef60afb0bed834ec158e0967054b834d4147a0c3d0f2e8dc4262a31dc906aa82fa44e220d350f2e8571c147a0d3b0fb3489461a1a3c51862d8b14612160cea9a28c36f448a31e230b714e1462d7216e304158242c18b53f919420832a25f231dc906aa87b4c11f61ec705b38325c62220ca9061e82fa413ba0d350bd985cca43230a3b1f48c7b1c1a692e919048834d26d231dc90f6987aec1b7617db0f1d85dec3e2e1767065485ccc13ba0c3c9848c28ec137520918b2a85cca7e232e11051d8c4426e230cf30b9949c463b920d550f698277417d21733069a87c5c2fb60ac69c88c28ec16cd291184ee85cca62230b67064b8f00414792e118f1e82b9c1a2e0d7d1508c234c3d060ad29108c28ec3c0d3c1184008220468230aa10598490462d2a1fa50f124a0462fc20a110b2048046100215c9064882a44126127e18b698e304734216e299f0c572418a20a2904a58302c12561f9b047c833542dc521e18528828a27dc3163d049182c8c1b7a0c9b0b4d8302c12161f9b0fad8e304458124e18b4d8242c3eb528e19e308355261c31f171070c5f6c12cd3f61841d82a9a5ec30c0104b38ed042fb61fe10b088fe8246c3163d0b698202c42c232a092b0c58f42da6094b159088586181617c30fe18d4026cc31e3d0afe82ff415a52a6185ca8281264c3175b1130ce3045f413c618f44879542fd1346184008d0042b9138618f4c8270250c3080105b08b10240c30da31c204fe8617b6164097d0c58f42da623a10fe18a68469821fd291d0c58f42da608e3057185f0c734309f30fe94a6862c7a16d30fe18a8827d4308010b1e82c642e320c049d50c20045e4232c09950c58f42da6080b0f0585c2c1816090b0f8587e6c3eb6099b1f104bc862b920ae116e08f70414512b218b1e85b4c12960b4b0fa58302c12161f0b0fcd85a6c19b63e219c6087f4c13e634c105718a8862d460dbc9910c57243ffe0d5f05144b0866d8209b89a10c77241aaa0819050c832a26043177b047d85f6c14761e1705738ef066d820ad295e0c7e442e6133c18ae48ab042da53dc18f6882cc25b8317910b984d7062cf6097b0bed828ec3e2e0b671f60cf00418792ec18f89835f26d831e3d04e182b0c1af92ac185e9828a2658330c1044048b062b9216d3041487f4a698309f30b1185b8a71831ef304d182b8a61830ad105b082cc27e830da30ae8833326e830bf10b2049d0618161dea9da0c78f412ce0b670bed828ec17b608e704bd8781c1afa09c905618de042f712e418b1e82c3416620cfd047187fe411f122418570821d416192c4185708220268830c0b0f0d491062c16085a9c20c5c8c11c528418bed85dea60830dbd1020c22047f03099b0f8585c2a6f030c010f1e834e41b06164111c0c30843f713d818634828f25b0316c30bdc4d6062fb60a3b05ed825ec6303164106c487b227d030c971e008a2026d030c0104bd8781c790209c9061087ae279030c01061d825ec2c8209890f644a206137608fb05b3826c43d621dc9061e828f43bd20a69065448c063bd63d01860585baa5a0317db05ed4d4063f3608e29280c3054174a09d49480c77c42c8131018ee48281c120e17db0f1d85dec1af60ca90b4487b2244031e850fbc4f0061aaa30010f694d00611020a290f058242c169530018ef985fcc2e65) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x97b0f64827a43dd23c15861e834d4682b1f67069d8571a702b1ee9069a4a0563c7a088d04c185a327fcb1ed105144bf963b920bdb061d85f6c1476167b04b3823ec139220f9051e4979613923f5118884a7962f9a3c1898f2c20ec2c0d21e58422858927dcb080106b083384110126e58b3d825ec16f617db051d834ec11ce1f1705b385c5c7d7128e58400857241016094b17b2ca5a41101376597748f7424ecb24e904004ed962ca22b658b9182be266cb163d1e9c85ae470d20ae3055c82bf42e060dbc98b2c289c3c4e09270bed828ec3c7608e70f8b82d9c162e3eb89e32c24243d2a0a249a32c5f342bbd246584a582d2c1816090b0fe585a6c7a7216b89bd2c2c8c11f127a584008220468c227b9040548e962c7a2e4506818b2126b4b08010ae48b7042d520881058482d227d4b28a504c58362c3f160c0b0b0587c2c60f20d2b0b2d87e44494b2839066a82be2514b1731062888fa2414b2125149287e442e62098b0bc58302c1616094b056582aac10d60b5b05b58f312524b08011c3c8c912424b1e0b1ee28242c6c4b1f5b1a64498962c5e1dc311124a8961a7616e71b604889618021e3d044c832642c5e0bb90f8e8c096140e1e0704838bf162fb60a3b0f1d87c5c16ce3111058b8fde27b8b080b05058782c1a160c0b0b058242c16161e6b0b65831ac16961f5b04d582754108a30c49e62c2114699230c504ea493162c7a177d06d18338a618b15c90b69828542c2a0a290fe9824243da21e25063982ba27a8b163d068187f626a8b098b0bc58302c16160b5b05b58f916699209d49722c200411021fd91d22c282c2c160bca9922c57244f0a0b09113c8302c13160c4b0b9882cc416920cd10b54885e4145127858400857241102080b05058782c1a160c0b0b058242c1616098b0f35831ac3eb609ab0b988d324108a09d50512826a450f12c858400858f41102080b05058782c1816160b048587e6c17961f5b0fec8d3242e060ae29e82ceac416912d058b1e8202c3c16170b06058242c3e161fcb0fcd87d6c133616b91a64836f415fa16e29e02c20041936099b060587c2c1316170b0b988214411012ff984058782c2e160c0b048587c2c3f361f5b04cd8d32468a125f98b1e8262c70d20c0b0f118cf427df31e3d049d8bde41a761ec306618cbe62dce0d7c917cc2f3468513cf98551836f259f3080b060585a2a49f3163d0b698578c17c61624907cc31a419513f799724830f25ef30bdb061d8e5c42fb60a3b0f0b8325c5c92311096bcc20041612090904408d1845f72080a90bcc352c1696160b0485831ac3d562c78953cc202c18162330913cc2aac10d62c7984228289268f30ca90b6e8d62270f315d904404a1e612123460983ccdce410012079864d8d4e45f730c0b05b88c2224f730c0b06288f2a2577324d104154cee618a20a2891dcc20042c7a0d190b8c8f5a24b730c1d050e87efa53731733049c8294c45713eb98f1e87c74147a0c3d17248aae619861ec306be48ae63ea63cb98449835f259730c010f1e87b4c11320c990b4c877142d4a171311644dce61016318904404ece611920cc9068489d224673092306de4f4e62c7a0d431e144d4e62b920c9b0b4d8302c12160c4b05a58ef625c7339311fc08bba24c7316d3064d85a6c1816090b0fcd87d6c718228b113f04e0e613320880941cc58f42da617c30fe18338a5fb31fb505864df663ee21fb517a44ef6614520d0904644cf66100215c90b1e85cd43e6a0cb50aeb85bdc133e084f0aef85f7c2bc21e0d0fb5833ac1816090b04a58786c17160a2905988342461b308e905b648366170a1e6e9facc2bd411012f5984008572479a2173104288c564110234610505835a411d2160b048d85db262b31709057a833443eda33c1048d8582c1a952a5986258c9664da22ee8912cc21442da20880962cc597c67320c5e922cc7cdc186e163710088262c17160c0b04858326c19d62ee91cf44ce6610020b0d06868e7a43f6a0af510204e66610023c9906058262c3ed63cd10b9882c341a1a0aa106608274468c13c998ae4858f41016094b064d82d6c145234c9148c82e2c3f163869048587c2c19d6165b05868343415c62519867e82c0c1b79291984008572479a217310668835a411020cc10fa082c34546217489e0cc215c176e34199ee8890664b522ee89c0cc262c17161f8b06058242c3e1629090b258596c119216d5067148fa6166217311ee082b443f2234609cf4c58f4161a0d0d0bda833d41b792ee98b1e82d0c12860dbc9d74c20041936099b060587c2c1316170b1274c2cc42e620ad11c184c3a61002163d058c85c64199e0da30ae885814166234a90f954f5a62e4616510b98833e445520d8a94b4c3344145131698ae48326c2d36099b06058242c3e160c4b05a585c2c14523931068485d2248d30da304374e1a613161f8b060587c2c16b6165b1ae44dea618021e3d044c832643d7133a99a648dcc43ed53da986058252a5b530a291ad4c2744166125a9864d85a6c13360c0b048587c2c13160b4b0b858ea82755317331554c3574565132a9869d824ea4553160b06954f2a6131617309654c34c469530c0b04c5492a63cd20d511f144a2a63c7a1ed305298794c5e53173306be8325c76530a3b05734aca62bba083c9994c7b4c17b60c3b0bed828ec2d2e0c9714f84a4a62cba1ddd1094c34b413d93e298431879a416a20a2c9314c29ec2c8e0aa50b528254c10913c298ba1836f2585309d105144d0a62e4616511c14c99c4149928298bc782d3c3e9e0bcd0b2885c8c149a16eb0f758cf261816160b05ad8216c6b9334c90b714972614760c969ce4c7b4c62220a3d051d8259c5c2217db0b8987c5c2e652ac9864e87c74149d22c9852985cca79930c970b994b326176a08809a64c5b4c3de639a09c64c302c3db528c98fae82ba2619308d30b9282f127e930b7106644bd26161a2a31066449d262e121f711a304ad2618720d0499a4c23d4110123498bd182c127a931f730aee4b5262dba17329aa4c5c8c2dc5) (ReplayFast.packedGroup 6 0x233d04698304c3e261eb306ce8bd841079233d8ee48785c1a2e17170bed828ec1a76177b05b382dec107a1ec90b2e89622747b1e6d0ef08977411aa203d05418f27416ee1dd905d2821e45ed9203d8b6985a4c72ba097705d282ddc3f260c730566823442ba2245d0b3b497762c7a16d3116e8d5742d2608831cae8289412ee1f9304e98784c572922dd8fff82d546eba3c9d05bb826542d2a0add043c85d34131a0af89baec5b4c3ffe0a73056e87e4c2e9a169504c68dbd26abb3c9d12aec789416ed395d864985fc411a609c90b8b834ec16f5365d859285d5412493a5d84a982e2464bb0bed0f6487a9c58bb17db0b3d4d17617261f6c922ec35543f2a0c391b40828ec2e0e09870f63834141a6a0c790b8a8c40458613d9d94ce82eda5b3b1e3d16268db0410060ad294cec7dd44339319d8af085d22433b15e11c444fa763f4a0a24974ec345c6d3b3911041e49a762eaa21f49d4ec241c3c760b16994ec33d43d261f6c9e4ec78f415061f6d056c8203c12a60b890f64859ec16f617db069d8361c188e08e70b8b87a941afa08d3044982912723b1f750b064a47615ba174c988ec242c3d15211d852e87eca7c3b386906984b87659520c9a9b0ec262c1a61261d8fad87f4a743b080119ca833042e61221d9a3682b8a783b080b0f058302c12161f9b1b1285b8a603b1f6b06758abb41816090b064d82d6c18b62fcc99f6c2b8c2da60b23197a4b7b6101629ed0f05497b63eea0dbc9cf6c21d4669129ed86058242c3f361f5b12764bbb62d3636ed848587d6c65e93aed86058f42255db1f6b06758302c12160b5b062d893b669920ae29c76ca20451db3f510f644c3b61a5616f89076c2a8c3d462c6c97b6c9db414b220b493b6c58f419fa09fd15044cdb618020d550f1e827242cf61e7b04bd85f6c10760a3b05ed8239c167609470f63859041afa0d3514188788258db2d2d0fe94d1b62c7a0b0d128c8343250db0dbd065187f4a40db1f910b988262c17160c0b04858326c19d608010b1e82c341a1a22410660836f42e620b030fc5889c415c536ad9ad285cc24d5b0c0b04858326c16b60c5b1fe64f2b62c7a16d3169687f4c1b263b2d06de82a6c2c160bcb063589cb63fb20d249d96c788c1b6a16e3123882b8467292d2d8b1e82d6c3eb60c0b048587e6c2d3634509f16c77243c7a086304ee877a4476a0c791b5a488b63e0a0b050fd085f42685b0dbd065182b8a705b0c0105dd8281c47020a089fe6c2b8c5f9b163d0b6987a8c15461fd31a60836f2479b176506aa4f7363b9234cd065485dec15f617db069d8259c152e0a3d061e8c1343da53acd8f1e8fd343da532cd8ee48785c6e9a3f909666c24e41af934cd8600830ec12f61ec904e482a246e813f4d8bf187f8c11a5374d8ee48345c2e2e0a3b069d82d9c16f60c3d04f487b224a9b0c0117c8828ec3f76097b0f0382b9c13920a0906108b132549b08d30669877f415253c4d9d4687f4a589b36c10fdc4d136702a1ec89226cf6041391384d8fb283552509b0a3b068b4c13614ba17ad0b9982dcc11a5378d868e832742c9d3b8d8bba89a32571b1dc90fd48d5d2471b15c90b69858343ed60c0b04a58786c16b60a290fe9822241b2608ec9346c823478693a8d869185b8a551b1dc9142487b2410d23bd50f69836ec6d221e3b0bd98a342411b33a90b064fc36100215c90b7c823e4192208789586c5724199208c905b8828a41a12217505bf835fc6991310d863c85a1c3bce36b49706c20ec3fb5360d86aa87b4c10c615d50bd9828f412ce17db0b438779c4691380d85498234a501b0a3b0f038dea2401b0d550f69859541ae60b730582830f441c2168691fac35543da61f950529896d24beb16e305718788c79f131f58f848349243eb3e7505db4fbd61a1239b4977ac7c243e9136f5843c82be24deb0967051e4ebd61aaa08951fda4cbd63d461fd2917ac2e743d653cf58b6987cac16b61fd304d182e543c0930f58ae4827542d2a0d950622828a41ae2174495bac25641af9337584008572417621fb10ba24d5d618d238d504d84e5d62b9216d30f728311242eb20b10ae44f9d6100215c905d885ec43e913a758491833e254eb0c3d051e87b7468f13c7584008572417621fb105a24e1d63da61f1706cb8ecd240eb1fe504ea4fed61aba1fb297dac302c7d6937b58ae48252c10d63c6505144ced650220c0091dac35543da61ec7064b896d6666a0d349cdac2054145129b586958de92636b17330f2a834d27d6b092b1bd24bad67f220ac69b5ac7c141a0a1f830bd14aad612d20a28995ac77241aaa2f5106548295462a23c149c5ac5b4c3e560b5b176a482d62e462a089f9acb75416b52f358f1e8781c15ce20889d9ac2bcc2e652b358b058292a666b1f150b9948cd61aaa0b8518744b4d6180216110ff085902726b0d95136a4a4d6192e31359ac48c442426b1669069a4f8d63b920d550f69859a4112a2a3596a4820f2646b1679064a488d63de216409e1ac5b4c2eea160d0fb5833ac1816090b05ad8316c5fab1fd30f5182b8a4fab160b05d54ef5618021eb104d885e842f82164096eac302c1b5535d58b698352c3e96160b0f85822ac19b62ed58fe98268c54c126d58b6987b44180a1f2b04558302c2c161f9b0bad8bdc271ab0dbb1b84828f261ab0c010f6482724151229009baac5f946ca927558b998297410792b558ae485b4c16461fd305ad8336c18161f0b049587d2c14520c51050a87de26cab15c90fcd8216c1816160b04a5834ac14520c511100491563e6e090f1144831fc18b63395048582b843f6a3b95867582c32572b1fe50ba24ce5610021f9b062d8596c1816090b0f858202c19d61f8b1c8a4fa5616b61f5b06058242c3ed61e0b1e8a4ca563f360c5b06058242c10160ceb1e8a4e25617160b30944ac7c2c3f160d30904ac2a2417a217e8978ac36f41936099b060587c2c3ed6170b1e8aca18467312d1584ca8a2c26a2b0b8b062885cc2722b088114308d0441a19211585498b8427c2b1dc906aa8be441476))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16d292d5cf854545539ab8ae18ac2253571ed305b38325c5222083c9755c36cc16b936ab852487b224d570c0104c4831842e0a09549155c7b4c2cf6097b1ae085f6c14760cf30f8b8c4d241571dc90f638571c14760d3b04bd87d9c4899332b86008d8ac5f2232cd051d87eec12f6298b04e48f9cc19023dcd05044d8ae3b9208690b348979254571dc90f69832a45f2232cd0bbd8bd44147608d30bed825ec174e096704e4828f41b6617ad05ae4cf2e10c60cbb0b4385d1c3bce17d104aa85e8c2e0931cb8ee48932c14763fd306348597413921e7b05bd820ec1a7608170b8b8e0324997097b060b8345c13922eb304694fd2e3da6234b1df98e22c11a60db314068ffca46970d550aea8d2cc3b921ed30b74827a46c960bb30bd98ba7411a5364b84318ee2c14761fbb04bd8345c139208d304e2828242f5a083d04b385f6c2d0e1de71bc5ce1d41a0a1fa29dc5c7b4c10c609870bf38325c172e0d050b9987e8c15e5298b8600878f43da60c3b04bd8305c1a2e23fd0b208272411a60bbd05d988b4a69170a2904e8834c271171dc906aa8cc2c1476097b0f6487ba413d20d351a0a820f266171dc906aa87b1c16ce0d3505f4820f2721717230b288b422621728950b2d4842e3b920d5513888ffcc1476097b1a6687b243dd20d350b638571c10760d3b0bd387d9c16ba083c9ff9c35543da61ec7064b8c6d277e71dc906aa8345c2e2e0a3b069d87b1c16f6344c9cf9c772447fa2f53051d8272418d23fd29b79c5e547ae526f38ee48785c1a2e17170bed828ec1a760bdb0bbd8319c16ce0b7b04e487b2418d237739f298aca24ee70ae315768b7b4672a286117ec4f5ce19ba097296b9c284c45e93573860083184149139738571825cc71921f9a90b9c7e743d653e738ee482724138a08d30f0b85f6c17b6177b186a832a258e71edd0af6826b410793873860087724158e16c70f6385f6c10760a3b05ed85dec102e097b068b827243d9208d311698590415120ca904f88bace2be20a929b59c272445661ec89d59ca1842e612ab3986a827c4195122b38ee48854c79012cb38ff98355269671ec906bd878ec120e37a89859c7b4c10662aa89f99c838418792f338b44826244ca527338bac8590276671ed3047d87b1c192e31330b994b4ce18021dc9061087bc461a22f349899c77241aaa1689062a832a410d20d349d19c30043b920c610544832a418d208691fe9828ec3c0e0ae71019cdb042f713fd386aa87b4c3d8e0b67064b834d46e22083c91e9c30043c7a301306698234c3bfa0ac31b608f54c11ce16410bed87f9c45a53ad384e48f94c3d9132d385618334a45a70bf10ef882a4a59a70c010ee4832a414921ef1063d8b8342c813f539b608334a5ea71e3d0b3d82dec2fb60d3b047385c5c6bf93d538f1e82f6c127617db069d8785c2dce35fc90a9c5a2450253e538600877241b1224129329ca04c2c813a538600877241aaa1ed3104987f345b261641054483624195220538634821a4107a0d3513c9c33cc2bb93b9385bd8ca4c1a760cc30b8b8334a5b271dc906aa87b4c13921ec905f887bc419521ee904f4834d4107a2a938bd982d7265271e3d0b3d82dec2fb60d3b047385c5c1afa1ec306694824e3b9226e514614bc4e3c7a0bdb049d85f6c1a761e170b738aae419a52d1386168fa026a270d1711fe8330c19a529138b4a8241262270c010ee487c5c192e0a970bed828ec1a76167b061d82bec13921ec91209c59043d1228138f78832a260270c010f0b82c5c2e2e17db0f1d834ec17b608e7048382dec2c822c4d06108272273c73ee5055c4a78e2b920c1512808284c184a1e950ba2833c414512ae38b688233265c71dc905ed830ec2fb60a3b0b3d823ec13921ec90af887a2419512f638400857243ffe0bb10bd887ec410e21fc9043b8303c2c1e0d0f0447828043c0217c91a7e877dc3e3a384d06aa87fcc2c7a21fd057187e6c10b60c5b0b2d8302c2c16090b0f85828ac10d61deb0f0d87c6c19360d9b05ad87b6c1a5616db0f458592c3f160dbd05018fd0c61460bb711518e08c101d22a390fa878f43f4a0c6505bb825dc12a636029851c58f42da61fff0b248e08c101e28230fe982b743e663a2305bb8d97415b20c830eec82b342cee08d10ee18820c442217b89d11c7b4c12a63c9d11fe82dd414763a5d064b8b522704716f50fb64a08e3b920d550b1e8cb0c16ea0c831761825cc152a099505bb8254c74ba23fd0f6e828ec11f61ec705b38325c4a052ec38b6985d743ce63a5d059282dda65870a831e4e82ddc3db234c385f08930e2ca217309c61c36242c8128c384e48c44418d22f909fa1c58f42da616930f818a40c6a863ffd1c0187f4c3e6632829aa1c35542da61fcd12218264c18e60b7705668574447fa1677043c828ec3f2a1ec7069a85f9476c924438ee4835542da61ed30fe987ccc1a46328305c982db416ee175d11fe828ec3d8e1fa705b38325c107a173306ce831541a6a17e50b3487acc5b7a0b5c9941c7ffc101e0add0566823442ba216771041828ec47f920838ee4835543da608fb0afd87b1c16ce0c970b99859542dba28e11281c34d47c6a0ca89481c78f4176e21f50632825dc6c071dc306698785c162e17db0f1d8239c120e0d7d05ac8b13270070b6d0bae88ff440073911061e4fff63da6087311fe828ec192e31111ac48be4247fb1e3d05738345c6bfb0d7d12fec334c3bfa08d294fec35f463fb17db0473487f655fa16e30691858f479f22eed0b694abf62c7a1f9b06058326c79f12cfd85308590269fb0d550b1e87fcc42fa0dbd064d85a6c1816090b0fcd87d6c67da16e299bec7a8c7411237d8f1e8781c15ce0d1716ce8db041afa1e530669485f61aaa0a030fb285c8c2dc61f9b042d8316c1816160b0485828ac10d61deb0f0d87c6c1b360d5b05ad8272c1a560bab04ad85b6c19d60aa312de4b6f6467a0c130469496f62da63d9d064e87dd47112160d04da85fdc747a080f05b68ca743eda345d0bae87f4c2d260b771cae825dc182a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xce70b7385f6c10760d3b0b3d8585c127609c90f64859042be20989043f8354c3fda0cd30ee187afa5cef0d131ec38234a4cef0c010f1e87ffc3c2e0917058b8916c2fb6083b0f1d8bd4c7aa608e70f4b8249c13921ec90b20835f47c6215f105308344c10fe1fb30ff6857f4191a1ebe90dbc30041aaa1e3d0f6987ffc106636370f0b8345c162e17170bed828ec3c760d3b05ed8239c3d8e090705bd859041a6a09c90f648318414c217730479857c410fe1fed0f5f8a86c1afa1ec30bdc4d8de61ae0c0106aa878f43da61fff1e6b827243d9209f10af8821fc3fda1ebf14eb87b0c19a60ad30bb98294c3ffa0d35159387b1c14c20a3b0f138323253af0d550f1e87b4c1afa08e70bed82b1c3fce0d35054985dcc11a53cd786aa87b4c12f62f53051d85dcc7d2130d786aa878f43ffe0bbd04298e1cc19a60d35066187afc3fda087f0af8827242cf631fd1ef54c55e3b920c6912754f95e3c7a1ed30bb9833cc5ea60cd304c182fb244af3d971ccb8c65c7f2e2bd11acb4e15e3c7a1ec918938815e53fa167a9fcbc30dc3fda16369bcbcbfe42c7927978ff787fb42fdd2b9786008590460263bfa9ecbc59fc3fda0b7e9acbc35bc3fda096e9ccbc317c3fda165e98cbc35fc3fda0c7e9f4bc7b4c2e6636a7064b8f29c14763c80994bc577c17be1fed0bef4b25e10023ee5044082e642d7128978efb85fdc3fda080e9f8bcb85c6c0d2f1791438214c65a527178f788272416f60d3b0b8b8b45a7a2f1e3b11634b45e3de209c90b3d835ec2fb61e3b04738241c56d52e178600835547ace0c810f78827242cf61e7b04bd82dec2fb6083b051d834ec19760c67047387c5c2df61e9704dd87b1c2e4e0b670b8b834d4455624e714f3c77241aaa1ed3041988a1c10a616551fe98ee4c14d2095d1a7387f442d6134e78431828b249cf1e3d0f6985ccc1aba1e691dc489d9c56ce0d7c93b3c344c6cc21fb295b3cc2cc2ca63b931f144f59e3da63f871f33820cc450e085318e5827c449d53e679ea38c99c624d366785898324c6d4d3a678b3587c2c1a3532678f698c19c79020b89051d8599c16ce0c971d544c19e794e36a706ae8de9a5f4f2a110f1e4de9e6b4e0d8917b082b0c458e083d0f1d8799c2bb935a7860085904734f0bdb049d85f6c1a760a070f0b8b7ea6d4f1ed31a0d85ccc2be21f17162e82722794f1ed304f8827242cf61e7b0bed820ec1b0e1f170fc3859142e66171305e24ac9e1802164110d8829227a4f16d30b0688e343ed62aed0b398d9c2624f0c010f6987b242cf6097b05bd85f6c14760d3b05ed87c9c3d4e0c670f8b82d9c2e2e16410b9983574107a15dd0b2988f1c11a60b13069648f1e2ca615f50ef64b71e1aaa0ac31163878ec1af609c7058b827243d920d350669879c4114a38c704e748b1e1802163b0483859041a7217b89c63c35ec162e09c9066982b4c13e21693060985b3c6cba0ba51c23821aa7a8f1e3d06be897ac11ce0ce7057385b9c1aba17db041d828ec1a76167b04b38299c11f6093b04e48ddcc3d9124479c68836aa708f2dd50fa24a11e2c7a0abd122a826fa7f0f1e3d05de88a1c4bd60d1306ae8f61c4de608d29ec3c916c6cc21fb3199485a5c3d2e09970bed820ec1476177b050b879ec6d662c5b04e448a1e3b920d550f69820cc73e6177305b9834d43d8e15c7051d834ec12f61f6704e4831a4107923078ee48355441560d3511558272418d23111051d8f81e3c0e0ae7196d4d81e1aaa1fff0f7f857fc166e160f04578357c187e1e8513fd8a01e1a6a3007856387b1c2fb60a3b04738ab6a4ff70a951afd4efee17b6093b0bed834ec140e2dfb8b738adaa6bf70c010ee487ffc49d61ef104f8831a42be20c1f043f8daec11ce0ce7057385b9c2fb6083b051d834ec2cf61fe70f0b87d1c2c2e08fb049d87b242c8216091f29824841312097f064f82e942b9a1e3d0f69889ec177a3a7b0bb9897f274f7341b06a98344c4735227b8f698beec2d26177306a98d06c12aa0a030f99877e47bb52fbb8b6987b4c3ffe08d3066982a4c10661f3304aa877e42e721dc30f5f89dcc7d2a1fd306518f2b26d771ed30ae68826c10661f3311ad8280c527636c106008334c3c2e0b170b8b85f6c3c760d3b05ed821ec2ef6090705bd859043d9209891f298d5cc2f71293b860087ffc2d261e530b298327c174a383b0b2082f6c3fb617db041d859ec18f636aa9c1dc248455b60a3b0463825543bf23ddb13edc7b2477b70d7b05bd878ec1a76276a9eedc58242da622db10ed8242c18b61f5b17ea4876e2f960a6b13964bb6e2b920b8b05a58d22a75b734db0b694ab6e3c0e32db868b8adaa45b716d31c6d8fb9469b71e0b1b768b7b271b708010ae48b41411020b990b5c8919410560a290485827447129235b8f1e835f41a26239b122d8d9843f6633290b4b87a5c132e17db041d828ec2ef60a170f3d8f20458b71ec91f298354a48b70c010f0b85c5c2fb60d3b05ed8285c16f616410f648362413120d5291cdc30043c7a1fff11fe8bd4c7aa608d3051d87b242c820b1704cb8362414c21e3b1f1887ecc12fe09270511857f4191a16e3194a87afa41370c010f1e87b4c3ffe341b047985dcc7bd63beb0f6487afc5e26164106308298454360d7d0f618334c162e1e3b048385ee254370cc306698590c3c2e17db0f734d06e3c7a1ed30b99897ac3e2e0c9705de85f6c14761fe7108a4efae1aaa1fff0b2a88fae7ba2176e9ef5c2dec42d60d3b0b8b497ae18021ed30b9987c5c112e0c970bed820ec1476167b0b0b830ec790223fd0f648e30c1aa524eb84e48e3ae2cf60d7b05bd85f6c3c760d3b047389dae120e171715b5c78f46d822d9d066985ee46ad70c4306be495ae10420d749cb5c344c3d860ad298b5c210c1919216b9d3587b4a7cd71ed3153585c4c2e663a6b8bb98fd4a54d70bc518648591244d717230b718942415f1346b910e85b8a48d7165106984e1ae1aaa16d30f6382d9c7fa60d35041e87ccc152a175d1ad582b8c72e636710fcd4d6ae41da) (ReplayFast.packedGroup 6 0x1de704a38c35418f20d05064a87c143f0608330bd1578861aaa1e3d0f698218c1a6a210b0563820cc2fb60b0718865288618021dc906aa8218c1952177b0fbd833ec2fb6083b0f1d8281c158e0ba704b382aec18f61e870fa38299c17ce1f07063c9af041a6a1f950b2a829242f4226ab176785e8ad7830d550f6985754e182222f1ea4820f2fb8352c138608c3545a020ba6bae0c7b4c2fe271c11a6695b04147617b306a383252e3831dc9065485dec3ef617db041d8791c12ce0a673d6055b063b9209e91b4e8d332f5831ed30bf88325410660a5d159454b063da617b338608325410ce0d3b05a3533064f261ed2ba60c27e4192954c1852a8f8b41a6a70c1041e5630613ca5f40b460c842c14ba388ab860caa4c3da550c18f1e82ef43bfa0bf5064657d062ca2226ab7a0c8b1c1af94f418ee4858a415522e2f0f79827cc3eaa0cd50b6a87b542b9a361f170f8fb7c727e21bf2e4095a04e282694130a085adce6020bbeb4a0c295ce6020a2eb8a0c575ce60215deb0a0c77242c7a1e3d0b699c60417de1f9f0feb87f4c16b61f5b06058242c1b561e0b0f5585a6cb0820c133f80827243de215f10434832fc7f0e161334c0561066d8243812820879c4c6015041840085d14118a0c450f4c82094589a0a07048385f6c3c76177b06bd827243d922cd3049087e64110143818ee48e73c485e397f0f78831a410d23d8f178b8334c431e3e96b4c0c35f414060dbcb8c0c20042b9216d339808324415220c290fe99da0659520b5aab40c2004160217010f8788b0412ee0b5b0fad8302c12160dab0b4d9b202b90309f131805b2063b92163d0f1e8f1d466ea0c130f7e836f414060d7d3f80827243de208691fc35fc062cf61e7b04bd82dec2fb6083b051d834ec3e2e1e9705b385c5c8601730191bf9e404c6033bdb04e450c063c7a1ed317d38234c1afa385f1b308f35c75ea1732bc80c57243b92163d0f1e85b4c3ce21ef104f8831a42be208691fc3835f4140634ff360087b943b9e099f0f778317c2cbe39972e008584c5e295c0195ef85d12d80316d30f698d3fc3fa60b5b0fad8302c12160dab0f0587aac2d3633ff18ff8304c5c222fa7051d8ff4c106626f299ffc58f42d9e15ef0ff785fbc4f2e0dbd0bda8ee3263ff08010b1e823142e8a0d191cba82094587e0dbd062c8220412422b969a7fc58f42da609e30ef182f8c2c3e167f1ecb85d143f561f0b0b0d826d43d59237f8ee4878f4739e242f139f8e5fe1aaa1ed304e4859ec3cf6097b05bd85f6c10760a3b069d82f6c19761ea70b7d87a5c1376172705b385c5c7c6a0d3511df835742e663e5706c48a79a477f0c010f69820f47fa60cf313b38d73c7186385690dfc57242c7a16d3055e85af42f861fc30be987cdc121e09bf047187e6c2cb60c0b0f858202c12961f8b169f828a24e7f1ef104348fe1c7b1e0d7d0b298fd4a5a7f28611ad44d4fe3eba17750ba64e4fe3b920d550f698239c19ce268f0bed820ec2cf60ac704b38299c40a609c8961fc20042c7a17350f9a8267c652e17df1e9382c7a5fbf090f04bb8cdd47e6a22c095efc36ac17560c0b0b058202c16b608eb1a648317c2cbe39971e8a4fb7e3f9a275f04738339c15ce16e70bed820ec14760d3b0b3d82b1c174e09670533823ec127609c91d2987b224ebf0d551acf859ec3cf6097b06bd82dec772617db041d828ec3c760d3b063387c5c2df60bc70f6382d9c124e17171c2f834d4675e1ef11bcf4e17e3b920d550f69859a4112a2a49041e4de7e3b921ed30634821a4107a3fd305b98863c6165359f8ee4878f413921ec90f78831a42be208691fc3835f41986389f0bed8771c144e1e1706ba8c5ac19a5389f860087b4c17b6177b06338f94c2c820c6105308d47c107a15dd0fb982dcc5435351f86b382d9c10760a3b05e38789c1aea0c8c970fcd8ac460d361f8ee4835543ffe1eff0aff82cdc2c1e08af06af830fc69920b5b0bad87d6c1816160b048587f2c17960c6b0f0585a6c655e0c1f127587bc42be20869043f8c01c1a6a286f0f5f8b9bc4fb616091a97830043da61fff15cb8770c12420c6106c4826242f720c9f05038241c2fb61e3b0ba38285c162e0cd30b4985dcc1a4a095506a9877e414061fd89737c300411ce16e70bed834ec2cf60a07049d87b242c820c610ee185ee250df1fff15cb8bebc4d1e3bae97d7c9f6c3ffe0d891dd7c25fc3fda3e9499d7c30041aaa1e3d0f69857542ee617331cb5835f45f4e0843066182c4c1b660c8d12b5879a2655f0d5504f8834541392167b0f3d825ec16f617db041d828ec1a760d87047387c5c3f0e1ec70b8b8f9ac1a692d2f8b8985cca6a5f163d164b8e78c7dca09d90b5c85e641b792e2f8ee48b0bc10d224ea9d17c2c6c4d5a171a9917c7e2c5b51222f911683002785f2a4d0f1e4b0be619e3f169a17c57447b9d242f8f638933c14761ef104bd827227f9f0b270b9385f6c14760bdb0bbd825ec7ca609c89ee7c5c8c2ca23e1c9ae7c8aac1aba24a89ce7c7c5c622617db06c48fb3e2cf61ec89767c58e45b0136cf8400858f42da61f35045a8267c2c7e0b3f197a85d32499f0c0105638d6043d8d30cf8600835543c7a1ed30fff8b85c3dfe15ff059b8583c115e0d5f061f87a144e2e31571c4789a3c7b1e338f04198314c19a608d30efe835f470e60983069a833cc409e164106c48c972409f1fdb0b1d8cb8c10761e3b04d38229c4251338f9f4b8863c7ea53d8f86008785c2e2e17db069d82f6c16f6318090c7c78f42ca6245b173b835f24d1f08e7057385b9c2fb60a3b069d859ec11f6093b1d694e23e3ffe097f10db8fa5c3e663cf705018843c162e17170f1d834ec16f609c90af8821fc3fda1ebf066188b1a421f1fff17d38d99c2e26087f060f87fb43d7e0cc3066985a4c3ca60c9f05d28803c7a2e0d7a9007c7b242c122b2704908573410020d550b9c88b1c3c760cc704e3834d4152a09550efc8876c75b6090b044082e2c16962edb1910825046b513cf78600878f43ffe2677173b835f411ce)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x72098ee4835543da608950b3489c22b81330e1051e5b0263da60ac70ae385f6c1a761f170fb385ccc1aba0a3ca404d59842f71700984cd8d4e43e1640098b858e4c2ffe3097327f88bac43db54ff184008572412e609db0aed8776c2c16090b0f858282c1a9616ab053587b2c14520909057483494169254710650821142ee20880b4f8c781c8ae149f1847887ab2e3e317230671547c6147216392d30507c611e20a1d2f78c7ab419922b35050d5dbc6526a1ed2ab78c2514108966f195c68a1228de31dc906aa8218c11f609870bf3832a42f460a5505825f3c616260a5d04365b3c6a1e20d54a678c785c2e2e17db069d82f6c2ef60b7b1d695a3c612763f8906be5c3c616121fd8a878d11c414aa23b4a078c78ec120d7f7184f485772bee3094b29388302cdb6177718f69823ec15f60a3b069d8b844152e2d2ea5b8c5dec11f653718bed828ecaae143718fe691782fae338c11dd8919c2dae3797104e4535c61476160923a8555c6140e1e1722b8c2b9c56d57971955987722b2e31dc91a66857c4195171718fc5897e43e160ca30b2d82b8abce308dd0f6882ba29ce353e1051d825ec1a2e6be0a338c20042c7a0b190b8c8e2d294e338eb39d887b22a4e3163d04a582d2c1816090b0fcd85a6c6859747185c2834d2a8e309950f12591c63f2a0aa4a238c77243da608fb05b38325c19523589041e581c6b82246e1044987b0c17b60ad30bed8785aaf631dc914c48c4443dba0d5d06545aec62c7a45b105a25cec63b921689186888df287630923042c87f9454116db18fcd891429b631e853cd85d6c63b96086b0fec828928b631efd0ba25e6c61aaa70b105db9f8443fe651b1a6e8835542c7a2f632d58836f419360c0b0fcd85b8c170a3ee10b3b56ac6f9620d5505c2859dc2d460ae311188f9d2f9630d55046a8299418ca0b850b3b85a8c15c6085b0b058272c14b2390ab858c59241aaa17390ff993744ffa267313e188d324f0622f62b398c35542c7a4b310b6a9f4c45ec54b3186aa858f4136a17f732989f4c6170a1677131c836f453420a033718594c65ec638eb0f79827cc19aa34c904e482d6c2fe20c0b17ef8796c3c256e318b91826d411c617f70fcd9c044181616930f0d8366c3eea0a831e4e8776416ed7c318b1e82d6c3eb60c0b048587dac2d3625ed0b065e0c61aaa163d05c2859dc4c720dbd14d08abb472397fd186aa94f44170a167706d1857442e4616511c348238c12620c5b188e82f82a7a32f631a6482d6c1816168b04c58d30a9ba3163d049e82df42e7215cd2dc89d544b6a274d112fc8788c2dc61f9b062d8302c12161dcb051587cac3d16164b35688592469856ad185db89a7443ea08d50fd2820e4d9a25cd1843c97d02d9a30da30ae882412e9a317f53c6882edc89a315e128885e3461b6a1e8d0f1185b8c18b608310485833ac2c1a08630bba828b4101e17271fe78a3b28ea3097b0f645ed467ec21e7aada8c798448a20c5b04858592c19d6174905db85c443bee0db505865d5462c7a1ef304f987d5419aa16d51a649db8416b6175b046d859241816160b058585a2c1316092b0fb58306c3f360c6b0f15931443cc217110efb82c3413fa0cfd17208fc3298a334c30bfa97e4410626051051d8b84418262fdf0f568324c2fed6051843185c9cff231e8d051657e462c7a17b50b7e85fdc5fbe395d39089ee462d26255cadc8c78f4c6224491051d830ec12f60ae7068b9fc441afa1df720c887d542daa34c90bad8db0419a6160b0b498794c18d6255ca0c8c788c1b6a24710b718216c18b6160b048587bac19d6160d0af082edc2ca209c90f64829341b3a0a3d0bba8259c101e17db0bbd8f94a892353e1188885fdc1b3a1e23063a82ab4183633c9050d5fc4618021e3d061d8781c3c4e0ae706be8a0542d860a8d04fa8290c2c82162105dc58c4618021e612a88877dc12220c111f7c85902aa235111169a830ec147653e10bfb85ed4d1c22c70a888c2edc2e925e113f08c5b54edc15e1186258592c3c960c0b048582c2c19360c5b05758d1aad4231dc9227087b4ae4231e3d0bf88e57413921e53102b570463c7a46e1049d8bc4c1a761e53197c5104618021dc91dc98d44c5e265fe0b808cf54c18021dc911fe8bd4cbfc30a3b0f648272411f615f105f891f8619520a890b2056f8613ea1640b5f0c27242be23dccb9f0d958415a553e18ee487b4c11f60b67064b8c444187a0a5d0b2e96382cbc346e122f0c77244dca31653570827243d920a3b047d82d9c62220c3d0634827a4195176e19a6482d6c5d6221f4a370c300410221e110b205ab8615ce0d1731b05cb863b921ed3047382b9c2fb60a3b04b3823ec192e3111061e9138612ba1e5d2c70ca444195168e186aa8d32416b608e506058306c155a1ead06ce8304c7e217761859182be2aec31f0b0b0d59d862c7a1ed90f9c836f42c2608c4a5b0c2e4c1b7973619fa48ece2a6c309d906de58d863c7a65611a899758615a60a8d0b468210c3ffa0d7cb2b0caae43c794561840085d842dc20880b4b0c78f43da61e530529985861afa0d130b995f98617de1f1f04788bbd29cc31f7104405d9866c6208c8ab30c30043c7a09390f1c969864e660d7cb530c78f41ab20b5937a0549863b920d5519668be4414760c3b04bd827243d923dcd23d08ccac90c230d512a6521863b921ed3065485dec3ef617db041d8259c14ce0c3d0b7682dcc2bb947a1869a8f8545d695ba18ae487e6c10b60c0b0b058252c19963248bed0c2a8c3eea0accb6d0c5b8c15c60d231ad55568699820d34b2d0c2c842e420d24bcd0c7724185a2d1314248e3b414760c3b04bd8ef54551a1ebb1f0a8fe42ed430b750fb655a863da60b5d151a51a8618021dc9065485dec3ef617db041d82eec18f60a09064082922d9431dc906aa87b4cce4275c13460832a42ef61f7b057d85f6c10760d3b05638259c14ce0a97069a8595499822754b390c77243c7a1ed304319288413d21ee90b7497884fb82083d04b38359c2fb6083b05ed82c1c2d0e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16753d6cd6f841af95ad9be2c83002d5b315c906d485aa4155952d98ee4823ec8d9142d98ae48783419d60aeb048582c2c17161e4b0b98833242d5233d90f1e96a242ca60bdf06be823c4112615eeb7acc23ec16ce0c972e248c442ceb34e8928c482f7c103a17deb5acc77acf5314b59861699bc4f341535986ce820f2c6b315c90bad8336c2c161f0b05f587d2c6a7e0a28b2acc7b4c16ce0c9713aa56566147669598f1392566c1922f34b8acc214c1af951598b9c949642dd609eb0af58302c12161f0b0515877ac2b96172b3d4c821e42e4616513664549662e46165104265096614a256c8be2cc304412221640b62cc302c17354c598b91859442e623a7104265116699522d34bc2cc5964122a5018b42cc302c131624c2b82cd6fa42b915059862985ccac0b376f117c8501662b9243e90ae485b4c13160d8b0bc58302c2c160b0b0ef582d6c3dd60b6b1a649166414520a510fc682ea410ba09d50fe9879cc6d9d45998ae485b4c13a241c90fa68348c19d2178d0b5982752fd3316192f4ccfbe4cbc16e9984b382d9c2fb60a3b0bbd91a6612f67868bd4cc57441b4608ccb54cc20042b920b310b988214414a22f64be4cc20042b92163d0fff85c8417b21fd905f08320c15460d4104a08238c1a6209d1051485ea41b3a0d8d0bce85d343c5a175d056e820f468ba4d7105b352c662b923dc110f085cc2c6334561055c904642d715d1985ed830ec127617db051d834ec3c2e0c970b73995845e260ad3274494624f3514119840082324199216a1056082202ec331fff0ee78267c95d20d5ebd0cc20042c7a64190b9a87cd4133e0b0d0fb58302c16b634c90f4285b4cfdd23888b20cc20042c7a5ee9068c85c641b0a3d68b80cce1a42e61501986aa830e43f2a0d35056387b1c2fb60a3b04738781c584147e98ae48d324b7d30b5b066d8302c3e16098b0fa590fa62e620b3105288b0a2dbd309cf0f84823246cba65e99c688312a8bd3177b047d82bec2fb60a3b069d8785c15ce0a9729e45fba666fa2aecaf74c7ffc95d2160f06af87a14aa5166e9985887e6a8dd3167b057d9e1a2b5d30cd517c48d32295d315c90b69903a415ca09e50fbb836142e461651057c824ac1a560c0b0b058202c1b163ab2a474c5bcc193a75a8a874cc7943f0d60e992e48f00281d308010ae49bca41b620bb10bd887ec410e21f97043b823dc3dee0c0f06878223c14021e0126b485924dad30d852268535a61aaa0bb70b0c85d9410620d853e34879845a6a0bdb061d85f6c14760b27064b8f004d4d234c905ad9b8a4181617f70fb5994a2d4d3086321e482c34136a17f7058e9a2a2f8d30c9d26d8571a63f4e77a8b634c3004a3e21e3cba34c218c1a0a1f050b1c85e8af0d30b1d2724561a6136a0b0d0fb582bac18160b0b04058252c3c9645a8b7d4c2324e7520cc8bbd4c30043b921ec904e48b64ce3115ba98b588c2447c0d4ba9861c991c2e75308010ae4835c42ee23f30bed4c29741626166cb6d4c2b9c6d825a88bad4d7a24734e4b712294516a6915208c8bcd4c77241aaa08fb0b838261c3d8e1fa70b3382d9c2fce6aa93354832a4ad530a551f1659aa63b920d550b1485c54ab416aa986aa87b4cd9e2083d041985954fa120b5cae54c7f4c3d463d72a654c30ec4b926e28aa54c20042b9217091d985e2a666620880ac54c5c9cd1530a2d29f0522a6100215c9066482dc46fb23f30bf94c302c3f363548b794c20041b0a57c9143094ca487926c29058683434176a7329855082202a65334c905ad8302c13161f6b0b988343410a23c10aa94cc0748051652984da82c328a533007051d87e9c16ce0c010ee48b4d4c0524f410f648b64c8fc16e2985ed824ec2fb60d3b0f0b85b9ca7917a299a6482d6c3eb60c0b04858262c3c16286105985f0a63c2e16e73e645b0a686920b30a614c2004161a0d0d06608cd22885368293c14ceb6c2c463c1cb414ce4c49053080105868e7b41a196029864e8e3aa805308010b1e82c341a1a0db505da9c722af933c1d069185b4c3c16379716f68242c1946261ca9e4c34746d826988a1e4c58f42da61f6b06758abb41816090b064d82d6c18b616e30f118348c50d971c9847a98722a3930cdd0fe9587263eea3040a0e4c5b4c3bd60b5b0fe9833743d460cccab64c5e743f1966c99e808202a8d9329ab06545eb26100215c904808340419220a91061487a14b2917cc99b609e622b99376811a645b32615f20cf90ff282962a993086b06358302c2c161f9b054d85d6c7f9970c984858316cdb4160c98f1e9fc442b860c030b465bd2614762f910b149dc24ede1674984c587e2c18161f0b064d82d6c2cb63fcca9a4c348ce2e21fd2a1a4c262c17161f8b1c348302c12161f0b064d833ac2cb6221caca4c34c413161f8b060587c2c19360b5b0b2d8d3247f996e49bb24835529c93597104e45d92611ca45e0ab24c302c16b634c8a324c262c17161f8b06058242c3e160c9b04158596c66c97c49851e97126d4220c3cb624c58f41b7a7b890b7182b8c164615c90b1e85b4c1b7a0ca30b8182ae43f96082b06058242c16b60d6b0fe982b942dca09d4bdc4c20043f360c5b06058242c1016082b055c85ae413b23838b6c4c248c1b323850bac4c5b8c15c6092314d051626ede20ca8bcc4c334cb313518905695a62619a64989a74482b4ae31315f123f0546263c7a1ed306298594cc2c15e89861d8b4d47c0d4e898f1e87b4c3e260b132344c35f410a61732ad44c78f415ce0d17066982b4c2ca62ec0a144c5c249cc17c898ae4858f42dc61f9b052d8302c1616094b0515877ac19360b6b0514821e413aa43b1067487da4fb420dbca784c7e6c64c177098ee48355462ca6ae1051d87b1c2cce0b671888830f42cd216dd2ad05f4262e2a0d34ae84c5c847a896d098ff282fba9a13163d062d8576c19c636f30f118780c1b7969098b058282a921315c904a582b2c1452090905745f8261aaa1ed31803834d4112a17330f8b94dc4192d7a0986aa9b024e4120d34a504c58242e91) (ReplayFast.packedGroup 6 0x8ecbcd2c85cc3fa559a5b75283552d34b15cd0ae889744166151a58600878f4156a16b504468777add4b0b850b3753a96179a17230b289c062cd4b4b0505ad51a963b860a270f138bf14124d4aa5849d8a8945ef152a58600878f411320c99043b85f3c3d5e17af0f4783614e14a68a50af089892d14b26250bfa93512e14b1e613f928770cde4a5f24bf92d35142c5d5f259812826e2de4b772506aa53c96804a2074bb92c2e14159e67258ae68974451497b2585c29eb12b64b0d23060a8b5ca964b168d05469f4942c420c033d6c5f4961802752506dc859842c8175258f1e924942d1a0a8d06dc879d414860d7ca492ce6ac3c79712584b882202a24b1653221c5849616aa1624a092c2f6c1876093b0bed828ec1a761e17064b85b9c6d820ad334b08334a944b1dcd32945c896bc8a2d78a912d52a4199162258464997a43c497c258f2583322b84b0c9d068e824743e9e0b7f2ca2859fa884b6c8516645e09618021e3d05ac8356487f170258ee487b249e827584a012c79ac1ad65fc586058242c1016094b0b259bea2cf8b0d3906be51f1618767bc58f0382b9cd3896bc58f1e87b4c19a60ad305d99a5842e664dc538ac5b71617821fc4a6e2c78f4177a0803059c826e28b8b77d9069a5e716139a301d38e25a7162f726c690fdc5c7161002163d068682c34e68a1f750b60956129d8b0c3b0f0382b9c4066566116265eb161aaa1f9515a45ab1697520d54a562c2004180274c50b20824843c7208810f5287dc4941174c5840087904b08a08810b8485d22b18b0c0106d082e84134970c586aa87a94154a0b530ba985754137250e90ee25dd161b421640aba2c355411ca0ac8a3a2c318416717b459d6d82c8c78396b458686920a44bd973458400858f4139a301d33c2910a4c3920d0ca6a2c595c9c897545864e82edaaa8b08ab1a988d3228a8b66e904715e51618162fb0aca2c2004e90a5e45044085c2415ea1f6d2a428786abc8b1f710fda97bc29c8b1e8d22c25d91610021f6b04758302c2c16080b050d822043ee21fb50556589163b9a4ae8a122ce4c410161e0b0b858302c12161f0b0fcd87d6c13366044ac22c79c411e21e1f06ac85f12a08b0c39202258116139a50f8a022c35543f2a16a4afc2c35543eca2032a7c2c5f6c3f8d778585ac8224c2f89678584e68c074d9097b859d94823eab70b0d550ee187d9419a573858b3082a32a70b08e706be58e169b0a0d54a1c2c7b34db417d85862d8242c2c967360a6c2c7d94500d75858f74832a2ab0b0dbd32c2ca224193545858ee69e862f30b08010ae485a843c120ab905148f6a43f9541858400858f418961e4b060582c2c10160c9b0615822042d720ab906cc94d82e50b0c3b0f0382b9c589a36c1363485ee2d90b09cd047a83432e90b080b2a42c302c18967360a242c20042b9234c905ad87d6c19b60c0b048587c2c18961e0b0fa583324f60a08c8ab82c77243da6091d153a5ec163ee20b711f985ac16a95208c8a582c7d6c19b60c0b048587c2c18961e0b0fa59bea29a0b0b11042f5d416ade21e24aa82c5c4418ad65058ee487b4c11f60b671a1085a743d3a17dca882c7b4c3d9229890b3d825ec2dba17db051d85ccc2ef657b0a302c228c3e097a059b1882cc2b40b0c0b04058d8c2940b0d55049a830d4a00a17dca102c35542c3217650f645b01619360b5b17e65d01611820ca1044059016dd725679263c95ee418163c1d0fcd913e2a00b595905b358016192e65f8a002c30043c7a0a2704938349c2fb61e3b069d82f6c11ce0d7b0683859043d920c611cd585ee287f368f10b205f7e6111a0a270f1385f6c14761f1732fccf004deb145f984009ea642ba21f21367c527e6fe720d54b8fcc7e6c2cb60c0b0f8587e2cdd715ef98b1e8a6843ff208fd1d3a55be689f216e2b37cc57244ac2263906988314414520d95366887cac11560c0b0b0593c22d9f374f9267cc7e441a6174f984008220459f20be0a27cd63e42da578f9a8bc9fde2b1f3517914585a3e61aaa17050eea83212a1f32fcd16f6583e613a216d11a305fde62da6098b1d768e1a29ef31e3d17248785c2fb61fc7047382fd41afa0a750f865cde63c7a0ae7068b8d44ccac21e531e5c82b4a9af31dc30f865d5e678e20ce2aabcc5a1c3d0e17db041d8259c3ef608973e245c5e612f20ce2a8bcc58f415c616e3065188ce2bcf31731059885b44ecf309d12f5c559e63eb60cdb048587c2c3c161f4b2bdc529e611ca5e98b93cd61e48c9217310598931e47a726d893624531e62d36099b048587c2c1696170b2bdc561e669920b5b0fad8336c1816090b0f858262c3c161f4b27dcc5cc4166257b984008572418a21f9117b256ee61aaa171105c28a01ae7735e89180392dc4c05239a7051d87b2413921fa70b3382d9c74a545b98400857242d36099b048587c2c1696170b05149fae65b820880af5cc7e444f496eb98b9882cc418a21f91147259ae610024c390b1e5eae63b921ed3041987974fee2083ca95cc30041aaa1e3d04bd8301c3c0e0ae7068b9a7c447fa1ec906be82b4c170a080305dc83184c1730ca5059c502e6146a7f398f1a8f0043e2e0c970bed828ec144e4958a39cc78f43da61f1305898bca296731e2735705cce6100216d30fe982d6c1816098b2fec85cc41662088105bc835e419a22b54ac9cc772462ca6ae1051d823ec16ce0c3d0b6e87b748b116e398fe69cb84deb273d9051d8789cddb17a398f6982b4c19a60b1315245c8e63b921ed30b6e87b742e660ca905898ebd2987317350f9a822d42c025158a21cc2f6c1876093b1ea985f6c14760d3b0f0b8325c2dce5988afecc262c57816fd9862e97024a79177d986aa87b4c17e615f30b995ef66509a0cd2adecc2874103a0abea5ecc9f54149573d9861d8e5c4147608fb064b9a84462216dd9a0ec835529bb37ed906aa5d7662b9216d30fe982d6c19b60c0b0f858262c3e9633b90b98587661b820808a0ecc79946d657ed986b29b5c2bdb30a130fe95bb6618021e3d0b4682a3414ea))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x386b052a859543bba4470bbc6c57242da609d50f4a8265414521fd3042e8fdc2e71b6af51b1854e36cb420800b1c6c355418721f9511fa8294c3ca60c793f0491bc2cb1b1e853cc651636d68a163cbcc6c20042b92768d05d885ec41052090f0f8782edcfc22174938648592aed1b08010b1e85b4cf41a7c0d05e985ebc3e7e08bd0fa7934343eaa16d524328302c1016094b0ee587cace9ea0bbf23d297e54199208c92a548770c16fe49f52d6c91c342d3e090905849c4946781470d86aa8209412a65b8521869b34419de0b853b3a50c36100216a1041c574361816098b2f3c53436e3f23548ba86d64341816098b0fb5930a42e61590d8400828acdd72087906c582e2c2c16090b0695833ac161a6c852614822043d821f78bd06c58f42da617c30fe185f4ca41b71f90471588366992373124325f036e3ea16d5046a857242da658c123fa5903610021f9f3ffa93bd419d6090b05c582cc42da2206d04405ffd61016170b060587c2c3ed61f9b04cd8d1aa8feb7b4538fc82b8c2dc61ea305919cce2a7eb785906aa58fd62da657c92cfa8302c13161f9b354c85b8c3e965f7106918f4c2b3eb094b05ad9519293eb512517895c7d6aeea178f357a85b4ce0b27d751a64911929deb163d2614920a41a1a17310fba8db4413156af584058782c2e162ded06058242c3e161f9b0fad8266c5f9974f584009c3d41716090b067582c34d90a2bb104405c3d6100217310598930a42da20aeb044082c2c3e827c24abbac57242da65975057282794e6ea685904055cdd6faea0d8b0b05834ac76c97d75840085cc444b20b30a6bac316c2cb6090b0f858592c3f164c74acbac572490ca0c0b04a582d6c69924e750b2d89dc43e16322ea73adb01415c576758f0b82c5c2fb61e3b04738241cd3896a758f35835ac16d60c0b048582c2c1016164b0bc5931d6119257b50664551d6ec321f9eb23ad5aa41aa94475a9529c1d483695875851d9a1d615ce0d1739f05c1d62b9216d30572827941b3e175f056f85e3c1b0a5bb4abdac20042e620b310fa08e422b76b73b50fcf857849c8973b598b28fbe4b5b21dc3259c85a3414761eb50b2885c8c622215cd057c836742e560a4d0f85857aaa36b0c0106e09b712836b08010ae49d2d4176217b10fd8821c43dee090f0f87828043c020bb73f0883614996a1df71f7c96b642b9a51b0a65ac5f34dad174b5a1aa82b542daa7c350fa782d3c189e7b34a45ad82d4e16b0a3b061d9a652c16b1ec705b38c444187a6f358ee4835543da6605917c8833cc42697b35ba4a8293c2f9a624514f29cb84aaf2600504c7828ec1a2e0d55348a9bf646d820b850f308593c15a60cd3361489dcc11a208a3331a8363c174a0b8f0fca830e41109663586aa878f411260d7d06218214c110a39c90aea8257465697c358b1e85b4c3f4a0c65296a917543bc61f3f0b4f8587c954a7d650b3f98f54177e6fd5051d82b9c8da96fd5847d82d9c192e3111061e95c141b3a175d05bf92894136a35b13b2258f563b86316539bc96b641476168d188887ad41b3a22f8a2eac30043c7a7ed5055a85ad4127e5ad50eef91a949af17ed5b36a8287c932a7d6504df85f34508d66d58ae69eb528dab0d17206a5eb56e3f24384ad6ac5f348692399916e09cd12a5ab1e6106a48d8c42bc2080b05058782c2e160c0b0b058242c3e161f9b048d87d6c133622893baa9e05281ab36c13faac2b4c19a608930b898a2a2eeab163d0b698578c3bc61f3f05df8770c62ca593905469da8416fd43558b1e85b4cb72a15e30ef187cfc3e9e0d85352a879846c6215e1050582efc2c16091b259c8770c62ca5939051d82a3416fe0b6705ba835b4b4ab175d061e5a9562b9a486506058202c12961e1b25529c154177e5ad90ee18c594151a593905ba82dfc8f4a52250fb65c1568f4a586937d4859fcfaca161eafcac2f3490ca0c0b04058252c8f4a6a9915dc98c62b72b163d0b6995a542f861fc3049f82d3c1b0a7e953aca92654137d75958be68238c18b6339504858aec477296995ad6c9a562932b0d5525529e194170a67250fb75fa566c62080b060587e6c179a08e2ab4ad2854189e0d85284a8d32416b61f5b06058242c13161f6b0f0596454c92a0a4f3a4acfbe4b5b26914b24ac20042f9a7a290b9882c341a1a709586609cca2a12b5915348a92a94b5b20a4f0be698914d85272e13002828ec1a2e6fd90b2789dcc2da25515040585c2c783a0c0b0f8587dac1336346caa8ac200411021fb5180e82c32b22b1e61348ac3554dc2a0a3b259c8f81c149e0b8515e88263adc2b31110ae683674de520a4f18b28770c2d1a1eb5141452856dfca0d851b188202c3c16170b06058242c3e161f9b0fad8266c699278158ae695be2b02b0c01061d8781c3c4e0ae7306485904924a738505dc5bf963d0a71e532f28d32416b60cdb060587c2c13160c4b0fa583324dbca08c8a1f2c5724145215cd16e05b796100215c90fa0825c44be165e5a7b29a3941816094b05ad82f34a8c971e5b4d282004a1ca68e5044091b942c96090b05c585b44179a0b30a372c332411921e090ae49c3941816094b0515828a410f216a90f54915941b16160b069582be43ef2092315585a39610160c0b3872c2f3490c950e5840090614eeca088104058302c9ecb15cd24325dd96100215c9066482324114216a13cc282ae42d525565041558d9614767378a1b2c7e6411897d65a9f08324c14760ae7068b8ef02aacb090b05c5878c28acb08010ae485aa412e239090f185c5962da67e650b318b45487497e658400858f42da61f632532894041a4a1fd30b8187f642ce645a4a532c57242da60b550f4a82654f34a0a28ae32dbea4d8cb164b2632c242c17166eb8aa32c5b4cd5324465a9a48e1a2f0cb1dc92d6c9bd24d2b1486584008572413160c4b0b9882cc4199208c90b5487d0411420d691a3051e961896164b2dd2c302c1216094b05c59aa62a74b089331d2c5c4c8d1143a58ae485b4c13aa2501040a87f4c145208dd3ff8516963d42) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbeb048d8226c3d561feb0fa59f2641a4a39750ae785d14d3da1eceb0beca034c169417db57a8a182fcfb0c010f1e82ad42d6a1ef706cf824fc1b0a643d0f30929f2d4fb1fcd3efc529f61aaa6f292be48777c7dca17651a17859bcb34a78cd30de87bcc3eaa0cd51a6482d6c2eb61f5b066d8770c1816160b048587c2c191a168b04c58232c3f360bcb063582fac1236089b0ff587d2c124e0d273e4c878ec1a760d7b058b8341c3d925b850bdc858242d260c39069285c7ac37b43850fcd8302c12960a2b043c94772ed7b0d550b1e85b4cff3a7f3d0be187f0c1046090f06c28238c803a1f9b0b2d826fc18161f0b0fe68202c3bd61f8b3eba879847dca17653ad482e148bf21f6ebf9ec7a14d1ba78dd33ee90cf2ee7b4b3d06058262c3f360b31336685b4478094b3d84058326cfaea3c71336650cf6da7a7d3d8fcf85c44edb96d3dbd1e99d24ea7b08010b1e82cc42da209d122dc958f418161f9b05718bf3415460cdb06de87c2cf052763d8fa5950f2ac7b080104058252ca8797a3d8400827cc69923adb05ad8336c18161f0b04c587d2c166216d104e8950f687ca0880b21ed5f24c7ea34c905ad8336c18161f0b04c587d2cd531403d84a587d2cbee20c0b0f8587e6c19b63c4cb3eec7984edba73dcbdeec5744cdf24cf90b909d3e2e7bb45dd066a8d324685e0b5b046d8302c1616092b0f159977610f23b64a2eed0e143f360c0b04a58d0bc83b971dd86909d3e2a3bb15c92f6e97d0283bb15c9346697b767b9e0a15161453b7641b20d54bb6ec57241aaa16d3057285b9413ca1f9f0bb287f34be820d55247482e1410de522d0ae89d3763e5616511654593761b461604a26ec5c8c19f178dd8efb85c44f8b968dd8bfa820049c8a1e6105b082b84f8ba088104058282c3c16170b06058582c12161f0b06d587e6c11560c6b0fad8266c479a15c90ee4835542c7a16d3212e82b942dca1ee504f2948b4170a39a727a08e3ac96e24a7106549376413921ec9048f87bbc3ce216090f4482e94d7621e2525b08597a84bb34c92b7c5f1762b920d55041485d94c839745db42e9ffd486926c293dce990142e61685d9a6482d6c3eb60c0b04858782cef397f9d86c29ba743cc2759d23ce5de7613161f6b31ce59e7694f20d54a3ced76749d497b9d84a582d2c1816090b0fb585a6c8b19639d85869eeb41a197d9da5528b4d2bb3b2d350b889cf64a8e9759d8b1e85b4c2f861fc30be98243c11c61f9b0b2d8302c3e16080b04a587e2cd5316e9d86aa85d94b03a669cab4ed44741391669dbe4e85d7c3d1a6e492a3a5aa763cd60b6b060582c2c19360a5b3ac45f276f03a4c9d3724826fa993b641d06aa87a34b63a0cd51a6482d6c1816092b0fcd99784eb520b850b91859447b9e1e6f057c87fe411c5671d86aa82e14685e1e6ead8ec57241aaa65e13ad482e143cde25613d0e8f73cda3b0a151ff25347610161e0b0b858f0741816090b0f8587e6c3eb6099b227c544766d820ad306699fbb4a5720893330e538762daa08d532f09e872cc3b08533bb893762f43b080106aa87a34c7ea57c93ad482e147b9e5f410f37834843ff2088105a08e42ac83b08012ef685722f03b401d31f6560763b920bdb17f28e5c42fb609e91f67500762c7a16d30be187f0c121e08e3062d8596c672a090b0f8582b8419d61f8b1d0e82c32c7db08010ae49bca4bbdb0bb10bd887ec410e244acaaf6c7bdc8dc21df6a2f6c78544fa179ed8bca8237415d169ed8ee48355413e2254906548215459717eed8600835543c7a69f10bc28db04a5720cd305de8310c17720c21066c5cbb62c7a16d30af182f8c17a61f0f0bd787cfc117a0d853bb6593b6ea1a080b06058262c3ed6173105989b214ecf160ed85c2833bc2e4616510ae88c42c2dc5776da63687984479a79ad32b69cdb4177d6b6d86d1836543c09736d86aa9cee4170a0cef0b2885c8c2ba20da306988f1c411c5656d86aa8778450c20b6104058282c3c16176506058582c1216098b05e5831ac2ca20d3106aa830c42ba22edb067787f6415520b851c75929c43d92169f0b048d97298db23cd05e694eb410024fad04058302c13161f6b0b9882cc4161a0d0d066082a8413a227a4a7d6c2004975a090b06759109416197bad840085cc4e12a0b30a5d6c2e2c16964fb8a9d6c2efc2e227daca1d6c302c98c97dad86aa9cee4170a0cef38fc88182ab5b08010b989d014166179ad8b6685f34bd320bbea4d6ce1348d5971ad8b698a78cbd5961ad8b6989404874a5ead86c987f4add5b1e6b2d029a9d2ed5b6e390fe69cb84cac146ad84008572488ea16cd32c687984b15a0bb10bd887ec410e20829043b87bdc121e1f0f2256c28043c024db0ac56c57241aaa16d30f6991b34b85a0ae50b7287b9413ca17cf06cf82b7c2f1e0d851b188578410160a0b0b8587e7c1816160b0f85836ac3f3608ab06358266ccd9a16d50ee1948b4170a3e071cd39d9d414767c2d2dc282b4c192e091f0b498304c3c4a1e490f8485d142cbe1eef06298b4baa45b086f1234857443c097c2da2e683552b85b0d8506aa858f42da662cd0af182f8c2f5e1f3f045e87d3c13c236310af08258410160a0b0f0582efc1816160b04858262c3f360bcb0455831ac169635490faa85b543b8641cd0b4f820e4824a6cd1067791736170a3e0718039d9d414765b850b838325cc71941cd927c878943fb209090ae88cf0414a20d30b366c97d42c7946cd8b1e85b4c2f861fc305a7836148a8a3630b166c3614e71a1e8f06279abd450c20a4f1a178263cc19a78cd8b6a82354d19b6da10fcd8302c14565cd0b066c20041aaa1df905c29f9343eaa0cd51a6482d6c2eb608db0ee18f81c600e39a706058582c16160a3b3b3a824ac18d61e2b0b838325cb70a08790b4998e34171e538d04408250416821f78bf26c3554db421f9b042d8296c1816160b05858252c14560b5b0b6d82dac10f24c4d05c787e54be8217e531c2531361aaa1dc31f038e69c147676752dc282b4c2d260c133bc685f94c70a) (ReplayFast.packedGroup 6 0x1e711f2985c9c2cce0b67064b982d47b2e0b7f29fe8790cecea0cd30f698218c145a7ab90bba85ccc3eda0b730f0d820f418160d9d060d85ab296a70d5505c29ca12a6a74d530f718223c2e7e0bff1a0c82bba9aa7080106aa858f43ffe45930b9a87cd4116a0cb50b7b87f7c187e163f059f829bcff261e430ff99358c2fbe6b5906058262c18361f9b34d18572417be329706d185744f5320d3105f585facd5b2160b0f8598d641a960cab1a64828a419c60d7935b65fe4e1aaa16d30ff99a68c17be50e3194b858343ed608eb06758abb41816160b04858268c16b60a1b062d87f4c4fc208b30559832b28b2769933cc9c35543fe64192b4c9c7ffc3dfe15ff0b078d0642edd41938400857243ffe671305d885ec43f62087106078583c121e1f0f0500878042cee5e630bfb9324c9b6250e3144b5324e2da61e4305a18bba49ac60c9b0b4d8a25c1816090b060d87e6c3eb634c904da82ab43d5a0cb314389c7c2ce271fff3c899544c4b525313047f9798c3dfd53138fff9744c6eca6f633a895744e3ffe78e31ee89d44ebcc615feaa89c7ffc2ede0b6f2f315e44e1002163d0b699338c3c866f6326b195d8cbbc617c30fe18208c18460c7f18cb87dbc136a5fe314309e04c1816094b3e118362c1716160b048587bac19d6084d0f06821447eb1781384c587dac2dd63dc10f068213484b20af504288d182bfc715c904058282c3c160c0b0b058242c2dd61f9b045582d2c84b22839051487d543da21e04aef1c57242c7a16d327118278c2bc61de30b3f833bc7b2e09b531718202c14161e0b06058582c1216098b060d8246c16960cad0bce92c646782080d0fb685da41ad962e3943085dd43c1a1f6b2dd2833aa99c71fff3c719238c3dfe15ff11f55e38e11fe0aff1ee882dba91c753fd112b9438e9ac6268f1b605038e3ffe15ff11b085dbadec708ff057f8906416dd576386b782dfc1afe2418bdb1c326c1816098b3fe152d8e123669090f0d8246c1816160b04c58352ccac54d639ce789a3c99e27988b2b1ca1849f71456384008572412020c91054887cdc2d6e2e1d17745058e10c67f90bf31c5dd43c195e6386aa9e98c2dae08b71c2687fcc88b269a2bd31c77243da645a30672857943bca08f705e78237c19be1edf06aa87fcc11ca7ba324e18bba41936169b04cd8b4d41816090b0f8582f6c13160b4b0b8585f6c75420ac73a38831baf74749c306aa8bba41936169b04cd98e141816090b0f8582e1413160b4b0b858ea8418dd45a3b09198c8cbffa42a2b4d1dba64dd4549a38b3d82dec2fb60d3b047387c5c2e2e6988b751c3554995245e9234c828ec3d8e1fa7064b97c8c3d1a77a90fc29028ac5470da338f850a8ee1460d550472939c4dd32082d2654917a43f0a46991803980a414765c68b851c35543d1a08e52051d17a4aa464698af91c59ec16f617db069d8239c2e2e53c8a391c58f42da616bd0be187f0c2fa6090f290658c8e1aaa176506aa87fcc88b16d238ee4823ec16ce41c2aa91c28ecf2456523860083684149179238431962a2b2470d55052e877747fe615d50bf45848e17860d0f0b5787d7c2ffe6222a711ded0c5dd20c9b0b4d8266c1816090b0f858262c1696170b3e115888e938673c317745f08e50c26a98ae11cbba4d8470c9b04cd8302c3e16098b0b859ff0af0472ee9064d8266c18161f0b04c585c2c50c27fc3aae182cc2bf8745c3041e5bf0e140e1e07048385f6c14761e3b0f8b82d9c162e7a39041e5cf0e1936099b060587c2c1316170b143082cc498f21730aae1cb4fc2da245b8a2e1d91d4195179c384cf858fcd387173d335c5270e82fa6d3cb8e1c7cdc2d6e7ac8b0e1c7e7cda7941c39244820f2fd8708fb05b38325cae094ec3a3618234c3dba2003068b51b0e3b9208d30f0b8345c2fb60a3b0bbd87c5c16ce0ca92b82828f42cba0a7eba61c77241a2e17171966828ec1a760b6705bd89132e1870c010ee482f6c2ef647e0bfa1c5e8c11095f4386aa82e1416dd4f438f648241c3c760d7ab3a1c78f410c65dfcbda1d90f4af922860b5a1c793c3fda164eb9a1c772411f6170704c387b1c3f4e0b670bf398a0c1951554386aa85b4c2fea724305e987c3c3fe61ecd0f429d90ac2871f9b0b2d8302c3e16080b0fc59a00aec870d550fb2983b4e7721f4f25219fca410154a439b1893432e4870d550b1e85b4cdf0617c30fe18243c3fe61ecd0bb187e6c2cb60c0b0f858202c3f161e8506aa87d94c40673b923669f5d2df070d553e4187ddc3fe61ecd0f4292e0c2f1e7d3d33ce52e0e90066402b9c1c20042b9216cd369e82ec42f620b49111890e12eb0757c91f72990f2cb070c010f1e830ec12f617c706138789c15ce68751a89827243d9265613d418590414c20c8d0ffe835d2f5070c010f1e8320414420c8d042182fd2c50754c106aa50a0e43227378be41cb2cc3d9a0d553081877e4170a0d85350195324870a1f9b042d8302c2c160a2b0b6d821e4a3ba08010ae4835543da617b10fd887d943b863e071cd39d9d4f85a0a3b056996e1416ee0b67064b8304c2d266bfd0f1287ccc1a460b550b9987acc16e65358b081d780c2cee16851a175780e9c060a8522ee5380e1aaa0d85268e87d94e77264031a178263ad407403d0b695280ece926af51b189d4f2c4070d5511448596c170a1f0b0fb787e2c2ba2246ab201cd8c4ee794403a40487ee2f00715d1326e5600e7dca6a98b401cfb94fae94803840585c2c18161f0b0fcd8266ccd995ffd86aa828d478021f17064b82a5c2fb60a3b069d91ba2d7fb086b05ad951c4458153fd86aa87fccdbf943fd8f2c82564de815dfd8b4185e8adbfb0d5524d685924e5da15cd3f3e9daf410ee17cf0f5783614c87a1e61379495f242c5e3ee50bb28d0bc159e0b851bd48281c2c0e09070bed820ec3c76177b062387c5c3f0e0d7b058b90814139216090f38986f43de61f55066a85b5469920b5b0bad87d6c19b61dc3056996e141816160b048587c2c182616930b458262c11960dab0fcd82f2c18d6))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x90b0f858262c1696170b3a8d56c6e3eaa0cd50b6a8d3246a8a1f5b066d8242c3e161e0b0fa59d46e6c626a98aa8dc7cac11560c0b0b058262c141636313eba5c46ef036411aa88dd270c2bc25c22a08dc30042e464e230b2885efc3b8617b90fdc87a642df208d505aa87f94142a1e1f176d83564121616410f05878e4147236310f4f8829415dd781b8495834ac1816160b04058362c6c626eb8a00dc35543fe674c304695bfae1aaa17150f8a9cd0ca5b217ad05695efae2c7a17230b28947ac13160d8b05c587e2c1816160b048587c2c14560d2b0bcd8596cf3d708790671913742c0608fd0461547ae10020d310b9883484e9f20b410ba09ebac181616eb0fcd973aaf5d70a2b043c913741a56172b0b0587c2c10b615eb2e75c338c1a9a5258a675c5c8c2ca254eb8ae88368c89d7757906985e3ae93f248b4ac75c30043c7a0ab50b5a82e0410fa1ddf06468289c124e0d270bed878ec1a761ffb06bd82c5c1a0e42052dc2982e42f71636b84aa9f82286d70d5505c29b9ac12960b4b0ba58302c12160b0b04c5824ac3f36169b0f15946ac2c7a08790b9185944c8d56e6b8b1e9d6ac11de59a505ab9a1ac90d6098b06c587e2c1816160b0f8585c8c2ca20a2b064d834ac2cb608793235c338c89ba1603047e836f2d0d70c9d2f55521ae100215c90b91859441a62173106909d3e41682174104e8828a4142a16f9069585cac2c161f0b042d857ac19c60d4d0426576ae3eb646ab309582752eb5766ab05ad87d6c1816090b04c5824ac3f36169b28d5c5c8c2ca20ce32f7c834c2bd5717f529a95baae2ba20da31e7a8348c19c566abb05591aae2b9216d305aa83654172a0a290fe983144164664ab069882fe4100a0af912848338ac9570d8b0fc58582c3e160d2b0b2d9dd842ff20ce2b055c57242da6432b04c587e2c6a8a0c0b0f8585854142a1f2b0b2d87f4c145209a30f689c5e43c09432bb095827543cd6096b05b58302c2c160b0b064d834ac14b617230b288338ca05629a0b095c57242da61615050a87f4c145209a30f68834c43cf217791e7a8eec419c54a2b8ee4835543fd20c190654508ae3c7a2ecf15ba87ee2d8570d550fff82394c4461ebf249985ce43b864d6304bf9df2ced65502b8b1e85df411fa16f8bfe5c58f411fa1f7d046253f2e15e24364bbe5c77241aaa1fff3db9877e4fbe617d50bc29852c1392167b0f3d82dec93463b930bed820ec1a76087f0b4985dec1b0e08e70f8b87e1c2e2e0ad306099a584193e16450b4a9c32c1952096929658307c3fca7ccb0fc887e64b61552cb8f1e87b4cef0a63a4be65c7f94174a354533f99d3e4a71a0ad10635834c42c160c5106a58c882e1971fff05549cd2c183e1fe505d290d2c2bb20c890692821ac18d60c0b0b05879ac2eb63e44b9a5c78f4ef0a71591e5350d2e10021fe505d28d514514a74f905a082bc4128208c50698836ac3da20c0b04a58c882c2970c010fff9ee2c3d92167b0f3d835ec16f649a31dc985f6c10761e3b069d82f6c3ff608e70f8b85eec120e171705699a584193e1695242585904bf1609212a455212e18021e3d06408308417720c43059c57e2e18021e3d0504859042b8a089333e282ee2f7170c010ee4878f4ec166e8b0b1482a24e18616410bed830ec12762f1305dd8281c3c2e0a3b069d82b4c192e16e72744828242b8a08931ab582ee2dd170c010ee487ffcc6161641049082624193e16952a459c30c195217db047d859ec3bf60a070f0b828ecafe5548b840087ffc155209f1060f87f94174a354514529d3e412820d310f688c88412961f4b060587c2c3cd60cdb1f2256c2e2ba24cf906c58582c2e4630ecb185c30043b921e3d05ed830ec824a17db051d8ac9c3bf60a0705138785c11f60a61063082b4c19520c8d05dc827c43ffa0cd8bb05c7ffc3c820bf10ef887bc4183e520b235090494d015520b840087ffc12d21689064f82e942d2a67f306d185744e9f217213a6e8a44ad0171dc9065491a842ef608fb188085f6c1476167b0efd8785cafe70ae7288e59fce514a098b0bc58302c1616094b05ad82dac644234c914785f7ce18021dc90f1e87b4cbd1230071c758e69c96e20a3b0f64827249bb2170705438351c118e61b3053c9e3cc60262b972dc282b4c17e21ef10be08308414422d331c16832343dd217db042198e1411ce0d7d05d982ff4e98178f38600877241aaa1ed305448262418c20ca90bdc821a4120e0d350f1d82554162e17732dc25edce18021dc906aa878f42da61ed30fff85dbc96a60b85051d8c01c71d639a725b88325c3d9209c93b3a937642c121e712dc282b4c183e16930609986ccf85a0c9f05d29ceccef661641049082a2414c20c610654832342f720aa9043487ff4140e0d350bed82a542caa08e70b99835f43e660a0310ed8242c16961f5b0aed972a4644177b385f887bc4f5064f851c165eece1802168d05468288459f973b3840087d5419aa34c905ad85d6c3eb60c0b0b058242c13160dab05e5831ac3c1608c5069297424ab5961b386008349c800a0d3b06108341c3f7176b38600877241aaa1e3d0f699cccc96a60b85051d93d0471d639a725b88325c19521ec904e49c094ecea4dd9054496ee4b70a0ad315cb82ecc17e20c21051085ccc705a1fb9042985f6c1a0e1fc70473834ec1afa0d2728605ccce10021fff0bb79038c4ac225d13dee9d4ca9a676a9d04ea5d4ce10023dc105988c88415a27eb8ac99db4f4d5ea3ee4a499c35543c6a77d90f8b8225c192e0a970bed820ec14760d3b0b3d8281c100e0c3b057382bec3d9209c936ec8300496a620331bc091d1298670d5538e9823fcbcc61ff334e98790c9ac60b8530148c01c734e4b5325b887b24139279713b3a828ec19a60d470b938599c16ce0c97305a830041aaa1ed30431828b4f57217331d1985dcc2c820d350f788c8d2b3a71f55141c5a74ea7fa50e318cb5c74e2c7a16d331118278c2bc61de3057f9798c2cfe0d550ff983554170a60291cd392d4c96e21ec904e4828ec2c12) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x863235d9f3249af61e17048b8345c162e17db041d828ec3c76087b0ba387f1c3e4e1ea706cb822ec128e17a704dd87b1c2e4e09073f13828b2a24f7447051d85c9c8e8d7e2784168ced491b62c4d22019a984c4b64227041e9889cda460a5d0b2e832547fe5622786969709a844f1edd0b6e9191ab84f1ed30eee9909c2e660c532a635909e18021dc906aa87b4c10660d5d0bd9911c41a6a1ee90af496ea43f8276c6a7e3c58f41b7a08c3362c8326a8f8f0c7f3e639eceab78f2ee9064d85a6c13360c0b048587c2c13160b4b0b859f01a9b8f085717748326c1816098b2da35e71e5dd226d104c55a71eb3a63ea4a4e3dfc6c8eb571c78ae487e6c18b60c0b04858252c2c9674c705145db1e3c7a2c4d101985ac43ea2095906be8594c14861deca963c58fcc58f16010b9e94562f98f5b7b04df5731e3f3e15e138fd5331e3d1a7922ba63c35c4169154c78ee4835543c7a56a10696858a4525215ed2f23857d42f061f89062a82bcade8f1fff29fe87874ae8f0b1b2b248e8ba8e8f083120b15ed1ee71a697aada3c361479a16b47860087b4cd28e173332ac82c4c14ba7a39391c8234c13860ced0436829b43c9a0a2104ba5a51e18a632d32d235c51e2da617a92dd08232c71823670af23c300418a616dd04f6857b414c21df4a323c7724c6d60ca8ad23c314c2dba08d3041e9b48c135a2c7304f685e243be96c4786c29270a988f5b0704cd5d11e1876097b0f0382b9c1a2e1e850400858f43c7a78070f2196a2419a60ad30b298254c18260d7d04499561c2e6a0cb504fb82e7c2bbe0bdf058f857bc174a4d7b04278578483e17587847897bc2ab0f163d0b6995a1c3bc60be305e985adc191e1edf05df859fc2c3e4d7b0fa785784143a4a3aab43c5b4cf10e17d30f9b82c3c11be09bf063f82a7c143e0ba526bd82d3c2bc20a1d04788332490ca43ad0b255e21e18021dc92583831c414e2179705fb87fdc2eee0d772ba28bba4174a17b704cd8287411e25b078f8590024cb094b078ae485b4cb80e2ee9064d87a6c13360c0b058587c2c13160dab060d8206c2e16092d33038339415ca1ee5062f8247c3dde4d7b05d285e3c11e21744b303d081c3cc20a0d06069c81c726265fab903c5d5c186e49f132fd5081e40227b62be03d536c79a15c07842f9e6243e2e17db05938218ceaf67f90bc03dc70cddf61e613bfd8217c2bbe0bbf04df87e7c17ee50e339c68293aeff75bfb04fb82e7ca1c615e1042756feefbf65dfb064787b7ca7fa6da928719bdeafbf70b0f3bbd577eeebf60cf72122987eaebf715e138fd997ee6d824b5306698594ca5723c1904c75c7ee19ca50e30bc7587ee18021dc90638827242f6d6efb860087724d1f60c710538833dc13ee0b0f064782fdcae8a17b70f1e8db04db520cd30ffb8594c12a60a1d06be85ddc16fa1fa53ce25a3ee8af6777b25bd87b7c177e53fd36d4935ecdef7167f050e87d3aeef708df04df94ff4db524d7b2dbdc31fc143a0b4ea5bdd870cdb52797b29fe935ecda7a178f050e8317a9af72d3528715d5ee1aaa33b50fc28adaa8af779c30b1e5e5ee19ca1edf369e5a5ee3bee61c2a4bdc26fcbcc6319704df585ee3b921f17054b85f6c1a760967057d8cc22acf7173d1a3299ae28cf717cd24e15e9ee2b9a71c2ad3dc58fcd4f716010b9e9c9ee2b9a5158a93dc2d64599a17b8a13dc2004ecc2428906645b1ee96720a3b32825d1eef0f63420aa3ddfa641aa9647b8ee1927d4b5b1787b8bbd823ec15f617db051d834ec3c2e0ae7054b9e622bf770c0b04858202c17167d74abddc30041aaa08e7067382b9c2fb6083b051d8289c12ce1e1704fd8209c192e5b8505699e8e4da466559041e8795410a60bad064682fd414c208610bf45faee3bd60beb06058582c13160a0b3eba59aee4b9246bb85ed824ec2fb60d3b3e1452aee11ea16d11e688c9c43e9942bb8400822042de208a10ba4532ee1936099b060587c2c2e16779cbc5dc7e6c2cb60c0b0f858202c12961f8b1d50502ee90ca6ead3ec28302c5072094b05ad83354d8ca2b0cbd9dc2a7c3f4a486506058202c12961dcb0555821ac1ab64d75141c87d54b2765c650422514ee10020ca11ea2564ee1002763b0bc99cd843e12164b1f4e9d6c412160ca105c58f342ec7762250b1282c247a89463b85d182694f04a7edb0623528ee18ca08f124329791419923ad106058292c51ca160b040a82eac2e89443b86aa878f43da615d5058a8a6e48075503b86be8224ca369403b857393b14bfb70c010f1e85cec3c0e164704dc82f0416b21f1106be8794cb18973db857d917a41a76167f054b94624d2c20b7f0b4f87e94b28965dbbacd9c36a8bb70c010b40836043e2237a8a4eddc7e4adf278f90598959e42e617edb8bed8281c13716edbb0ec830029db745e91a105db6e13722211328259b6e50820a06a36dc334c15a679892744896e295b72ee9064d85a6c13360c0b048587c2c13160b4b0b8593ee2a9b757b90b985936e3b921ed33282982d42d3a0a3ca46dcdb04ece970dbae119280aa1b74e233f8d9826c7a72415aafadc35542c6a0a3d06ce95d6e170a635b23adde06cfcb6363104058302c13161f9b28d558d6e3cde168d0b9185944fcb61eb5052699b246c61655b8ae88368c159a1deb05f58302c2c16098b05059e81282b74c5b3f2dc58f42e46165138fc8338c2e62160304c5836f4181608fd05158f5a4498a0878b12dd0ff43c79425b8b9882cc414a20851307c5316e6c62080b0f058302c1216098b049582e6c3f36162b282dc58f42e46165128d59e7aabf370d550f1e87b4c2fc61fe3040996c6cfd361ff31d668785c162e17db0f1d82f6c120e711b05c2933ac15dd759b8faa833542daa34c91aa287d6c19b6090b0f858782c3e96363127dc5fa6e2fda0d550ff987c741a3a091d0bdf879fc2efe15e12d6a92a6e3c862ee90fa98326c133620790f0b8245c18161f0b0fd285f6c10760c4b0b8587a7c17b60c470fc392b12c13757c91b1898fd2fe370c9b0b4d8266c1816) (ReplayFast.packedGroup 6 0x1ff32deb8790c3eca1e853a5b9923ab91f1dc906aa87b4c112a17b32fe15923e106217cd2c475e23e3f2a70f6ac47db1dc199e47772a8788ee43cc215e125a985a3c14760c9d27bb980a411f60ad306698e69c13924dd90f648304c2d261e710b6785824ab6e1f452d4b8273aaa1f0d550b6a9c83ca21e168f0fd28273c3f2a4af6a887c35543da60c9d2f4493ddc15a60a3b064b9ad9c3f2a165504e785ccc174a17130b675c83e3b920d550f1e87b4c2baa4df7064e97a249eee70f72f3182b4c19a60a3b04e782ecc11f615fb05b38325cc16a0ba50b998e17c2d9e0b7304299cd0ca5b20ca9044982714412a164d04a6835f466da16e719548b4d29bef1dc906aa87b4c2d1e1fa506328273c2d9e0c39048a90c5c162a0d15051d823ec2e0e0987064b832a418f2173304b482c1410e65e16a57bc30041aaa0d35280c82b1c3d8e17db051d82f6c1b0e0c4725a990c5c148a0bc13ba29ab1291ef0a4535625c3de193a4f7720928334c5a6a0a533f04929c29eef1e170bed82f6c5a6a7674a3bbc355417aa16191a108206485ae168f0bbd87dec11f60afb22f485f6c10760a3b069d878bc3c2e0a4705c382b9c96a60a97050e9c9dc139e1fa52d8b824741a5e1f0904648312c2c960c0b04858d4546f697277860090c5c18720a450552836844c516c7786aa877e4f36e17e5046a901dc2c323421216b85a3c8bd21e2f050e988da80ef30e90ee4879842bc2168f064e97a24c0524b711cd398e14147609c90f64956dc3dd208c70b04832a48c8e1ef116e388a1aab6f0c01253882624446979b7a3eb984dc2eaa46370f3090b5c2bc2080d0b47832749ac660292f4492dc4734e0d2f04e487b2414764dd92d9b85b3c12560ba506058273c8ce21f331d995d2de1aaa163505c28333c2f9a23350f3085784101a168f064e9358c1a5e553723eb984dc2eaa5b3704958302c3e566cd0ad9bc57243ef208f906188314418c63ea10514832ac3e161f5d0bf582b32aa6f15c90b0a82854716a35d505148302c3da2098b1235584de8fae40371c5a8302c12561f79047c8314412c631f0a31bd48dc13160d8b06058582c536a4670a91bd40dc2b9162378ae4910dc7fe216151c5a8d75418160a2904c58f702886f15c923eb900dc716a0c0b04c5940de2e623dc119dc500de13e637a50495834ac1816160b05ad825acf3cd47d784a58bed46ba95bd786aa87a14d6ae1f55066a85b546992354505ad85d6c19b60c0b0b0587c2c1896092b0fb5822ac3e961f6504e693b5c170a0ccf047c8298c14094ed7b66b8798485ae15e10b4783274bd12436725b8828ec2cce0b6726cb50b5e1aaa16190af085a3ad9af15c906aa9835c2c3234210b47917a416621e2f050e82324f6ae0cc8b06bc20c48eae168f064e90d9cbcc60d2f0f1787fb447a14757adab93912f6af0d691de856d5e2fda4956b5abc3554892e1f6504e69955c2fda0c9d048e85a3c1a5e15e1264b5555e3f4a09ceb2abd215c106215e1262b9391492af0863050e830743c5e0d2f22f49b6a4e14e0a3b0b938325c132e60b5051683174107a723905118e1a42e620b3104e88cf82b8af0ae737935b15e11e27d16a62bc3554170a6d17066782d542c2a26d53eb89d76290af15c906aa85a3cbcc61e2f3dcb82e14da2e0ccf05aa828542c2a26d52c8b5ee5ebd124367051d834bc11f6166705b387fb4d52e4d970f309325a9b2f1dc93ad493d04c05239a70654929c49bb21ec904e49c094139e16cf0b0482a24f5721e7135b388f4c2fca169305a296a5e488e365cb54bd325c3cc24f4130148e69c94e24dd904e782e942d9d4c978bba8343455da1ea322335125e1aaa0c350b0c8d0842d1e177b047d82bec2bc217db051d834ec3c2e0ae7054b939142fda36c1236d56c5e19a60ad33e6485a4cd2c26de9069750c5e1872403abe8bc332497b20b44b68bc3554170a0ccf150482c8cfae2393515aa5645e6baa0a28b48bc35542c32089d041e5445e100215c905d885ec499695e1784518ad546eaa0ce2bb0bd271cdacd5617bf8d9f96acc2f41252d6c5185e3c7a1e17058b85f6c3c7608e70483949ec3f7142178f0b82c5c2fb61e3b04738241cd4c22c4cb20bc7e6cb40a71f8bc0bd79c4145158179d749a05efcb649daa40bc79ac1ad60c0b04858202c2c9645e6aff3c57242da60d9505ca9b79c8bce0c4b05258302c2c16094b05ad8332c14521fd305b8831448bd96de7ba429639c11c2096105b88d1828bcf3631213d5e79e8d5609d4acf3c57242c7a16d304058252c19360b5b1b18828a43fa60d71069198b9c19c6160306de9ff2c1756160b06c58292c6d5962e78b2d9c71c3e160b090fc5958f299cf09950f4a87f4c14520c513bb05e39e15464fc6ac73c5b4c10161e0b3a428302c121608e104b0858c411961f5b1a30917b43fa567678f359681480497b67b9c69b4f2b6cf17cd31115ad9e1aaa08fb0f638325c945645c4a1b3d7a24cd764d7aaeb3cc7f4cac16d6785e69826a9acf0bcd3ac15d59e3c7a65613bec975845e25796786aa82e14d38969678ae69d66a92cf08010ae485dc41ae20881051485b6478ca0d45065c5d99e186a6c7aab33c5bb41aa566678ae68fd028ccf0b633acd5e99e2b9a5932ad33c35543fba09350bee5c99e2fb60bdb2d6c5899e2e220bb6a133c5c443f1d7c67862589ab42c956c67b2829319e14760c3b2d6c5519e2b9a4a02b233c2f34cd7144678b6987dac44920ceab433c57242da60ae504f28ed92c0cf782324e15019e100215c9289385c041b620bb10bd887f2411ee090f0f879ce9c3bed4ba7af3182edae74f70a73f538239c19ce0ae70b7385f6c10760a3b069d8771c194e1e170b4b8209c134e08fb064b824ecd68e7ca6bf53c35546d82787b2e5387e14c54e0a3b064b91aec9af60bb7345382874998e17f6b153c30ecdb527ca7a6bd9929ab94f58a7064b828ecdb525e893253c5fdc176e0a1d34535629e3d1a4f26b453d4ff454b2319cb853c259c16ce17db051d8239c3e2e6f27868b9f3229e4f))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x747f8600878f4e37e0a41048c8595c10ee0c2f0b40836043f7a0c7d24df985f46f521fcd05038581c120e0d070bed820ec3c760d3b0fe382f1c1af60b170693827243d921dc32dc282b4cd37e0d75064687bb417e969bf8bd69bf0a937f4abf0b175c6fe18021e3d281f82cd4156a16b50eeb87bdc105e1e810bde821f41b0a72bf0eef92afe2f9a469eb95fc77242fea6a7d05e6974fc3b860c8d05138589c3c4e0927069385f6c10760a3b0f1d834ec10f60bfb06bd82c5c1a0e09c90f6482b4c2f721fb9061c85714de8e0cd90f368d5ccf3521629058985eb4a5b15d3f8f2183234144e16270f138249c1a4e17db041d828ec3c760d3b050b82fec3d8e0d7b058b8341c13921ec90bdc87ee418720d552dc282b4c2b8a0cd937f5834d42caa0a552b33911c2d87f4d671e9c8326c2d36099b06058242c3e16098b05a585c2cb005503f8ee483554e5be5adf3f6f82f3487be1e6d1ce79019ca20a52610f4485754195225ab0bbd85bb47e6543df86aa92d4c96e24a711cd3980a4b0be0a3b26ec829542e0e098706a382d9c2fce63852e478c8d2fdbf1dc90b1493d043c864d63256f9c57c96a60a3b212f56b7e10021f013caf52b7e2be2495eb96fc7724a8f6437139af9b37c2c523edeb66fc7724c6be441137af827243d92775f0544832a411f60afb051d834ec15ce6875054b93a22debf167b2eb39268aeebf0c0105f88590417b65d190bed859ecd9421ec8b9afc9a3ccac24d62b1afdcd0c14760c3b04bd82b9ccb0609c90f6499584f0f63e52bcafd963c145d595faba385872d2bf173920f75257e934609c8b8afc77241aaa0d15044a821a41392167b0f3d825ec16f617db041d828ec1a761f17040b82d9c2e2e385f1e175097e1aaa166735b39b17e2caa4cc122385d17e2be2165d04e49ed4418d9785f84a88ad92b0bf0c010ee4832a4bf3e08fb06c082e0414764b52afcfc77241952177b0fbd85f6c1076167b063d8292484096b9f969887d2a973f15c936cf828a412120b493ecfc312cac927c66b6cfc7d2cd4061f0b066d8d322cb3f08010ae49311c1192090905849e2a2e33f1ed3052e85974c2f61732bf4fc326c2d360c0b048587e6c3eb634c921c251a7e1b0a6066bd4fc36149c455a9f9c2692a7ad53f0b1d2f3152a7e1aaa1fff20f7824d417aa1fd5204f87bfc2bfe0b370b07836142f9a609f06a79ad9c14760c3b169a92d4ac13f15e132ed5027e1aaa1e190b0c8d08414320819190485dec3ef608fb057d917a42fb6083b051d834ec17761e17052382e1c15ce4b53054b8db043cc26edb393b85914823e511eb88fc2474f0f5511f86c285f348c3d411f840085724176217b1048787c3c176e4d8f3f275187ea03e17ed048e9487c10ae0b4f2ef75487ea3de641f271182a7c1afe1f090fd28232454f247a4b20fc58f42da609e30af18778c2d3e1fa52e125407e6042787b06698304c2d2652cb21f794fbc2c7a16d328f79f7bc197a1f3d0ae991f1c803953ef842b82d3cfbdd43efa36d9ad0afbdf4def2ef7c7d3c95b6745ca6f7c58f42da679ef34f78778ce7b579ef8fd2831942ddd69efb1069219464b25ad4a8f7c5adc7f2e2458a0f7c355410624b8f0ff991bbc1b0a17cd3377d158ce38546ef8b1e85b4cff5e17c30fe18208c121e0d850be69e1bc803a1e433db782d3c193a436726199798c1afe1e61063f9743410161deb040085dd46a7e2ae30440958f43f6a0b8b162887832f6df16490af09b5bcfade0d1d048e831fc81760d7ebeb7d59bc3cda756eb6b7c5b54c82e2838bab7c355490ca0c0b0405939bc153e0c390fca92bdca65e0a530f299b9bc81760c7eb737dfcbc3da54e6f8f849b194ecc1566f86bf9c29cf0f65127061e828f4ae0a175d06ce985ecfd76174d066692aec15521ff504e88d18410a23828bc37c5fb4c0de1649060e9f31cab5e0d7eb037c2d3c86ce497abfd7c58f42da6674f04f18578c3bc60be30f87822f41b0a17cd22d785fb4bb5e1f4f2f319f6be86ce3d96aed7c2874183a167f05bf956bedb5251272527516bec85e16490af09e4bcb84a486529fe8302c3c86094b0ee5821ac3c3674af0b4f9d8ec3d2a33c105549f2bc16fe70a73c3d9449cc2f65704be57c7c243eda365d057a87f62e95f0d550f69830e43f2a4af729978254c14a61e5305bf965142cfe7f2fa2f491ce415a61e17068b85f6c14760b070b438779c3e2e0b672e4785ccaa65f0cd30f0b82c5c2fb61e3b06c38311c120e404504dc833141489792f8ee4835543da608d50fd2831942d3e161f061c87e54a7ea64ed0f21958be95ee4317068a82c54147608fb0b838261c192e0ca9063c85cccf58a0b05052982f442dd2463ab217c35543da61f4f064e97a2486ce72ed26199798c14760b7f0f218b4d42c22167f047d85c1c130e0b670bf38325c9eee6c4f05ed87f6c12760cd3056985a7c2fb6083b069d82eec2cf60a07063d8585c2dce4ecf35b385954e99e173305d285c4c2c3d4ecf8f1e87b4cb91e385f0b998214c1afa0803044985dd413720a09056c82b242c121f6d1d338d972e99f0d550f698595414aa173306a99948c2e26163905648587c13721e710f4c826d43e8a1ead2bb087eaace9f08010ae49093c176217b10fd8878041b0a17cd27279f93c176e754529fe8790c5dd24f77362782a6c19a60b770b0585a4c17960c6b1ea28d972fc9f164918ce8a964a22d4e4f8bf69c93c143a0c1d0bfb8203cb49f40673527db6a4949f0a3b305a5c93e176e4ba721b38a25a849f1e8526275f13e988e0b7138045b13ef11e0d54a627c5f34a236584f3227d270c5dd20a0d36115613e809e28610b8587c2c13362ee924e15013ebf1e0c9d37c757e3e9f1e6f8fae1194ff29f1f091d1bc68793cb8464cbb342e8fa54652a56f8a5c7c7ffc3dfe15ff059b8583c1b0a5b66aec7c7ffcd8560d4ea6c7c5fb48db5758f86329bea2ab1f1e6d20335963e10020d550b1e87ffc12320d19058c85c643e320a570f2b87edc18ee0bcf041785cbc115e0aaf0b57836bc175e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17a504329b0fd31421f6f054f8287c169e60712e3f6ea87a5424ceb7950ae48532421e6d3df59bd1be5437f1b20ad9b59ba5436d6f5c5064a87de42e4a13ebf857242c7a16d30be187f0c184615d132bf9546c3c0a6b6d0faa828a414a254eaf250ee285494315d1267587d5419aa637edc50c2d3db143171139dc662862c7a16d3361f87f0c18460d3d0ae89850c50721f550f028bec411560c0b0b058262c14166802f790c58f42da6d3210be18308c3edea72105a785c44b8fda7218b289905cf03624a4fd90d096ccafe5fff04c582e2c1816090b0405821ac2c96c120e990fa8843d1a6c3f5c90b848532421e6d37a38770c7c0e39a7051d9d9d4192e7cc9047385f6c140e17230b289efac3f721e992d746e4870242171104c766487c242a12126548770c7c0e76752bdd828ec192e53c8f090dcee4131da1218ee1b50838243496705a4604863b920d550f6996b64c8f60bdb0fed830ec99522f130bed820ec1476734305638259c14ce0c970b148e17c61662e90f510fff0570421e611b188202c3c16170b06058242c3e16098b049582e6c3f36162b0fad8266c6992505b2aa163086fe365b1b3f2d6d086103ab3c0ea10cf81c600e39a7051d8599c16ce0c974ae06e086100250db0faa83354699235450fad8336c1662090b0f85827442da21e0b3b1e60086103a427affe0c2784e4f1bfc18feb877dc137e93c16be08f81c1476172720b1982d3af831e6145e065f062e620b311ee08214414a20ad11a306ef062c96090b05c582cc413a216d12b1e62f06fe365b1b340b6cf06e90a47a522f364f06149e08632f44828ec2e4e7f91305a6f7063c7a53a50f696770615ce0d173cc48334c15a65bd92744832fbab8316d52242657063b920d5539a19d9d42c520cd31c2f9b17c1a6999c18bfa827357682f4c13377820042b92622305d885ec42feee6c105db90d9c512e53fd0f2187d0d85825e8922c9828ec118e1ec7064bbeb03cd830a1d3f2769b06ab1e09533dec982d3f5830d550f698b4d43fc20bdb0fed824ec824a17db041d834ec140e1e170403a0b0385831df9254f60b062dce0cd305699af141a6a177304aa85ccc1b66330afa60c58f42da617c30fe18208c18461f370487834f43e7a0c7f73a0b3d04169ec9413e638790d7f0278bb141c959bc2daa7485213d921942c960c0b04858252c17163aa0e7a0efe050e822d35209282a7c2d2a3ea4f3a0c79842bc20b4f43a0efe043bf27912dda0c58f42da66a9f6520a25043f860c230f9b8243c169ec9410f218f81d7f02786f7d20828ec143e0c970632ac5042f720ad90af0a950450721f9b2fe28316b4a831f55050287cac11560c0b0b058312c14160d4b37d472506f0de53fcc4a0f690502828f80d8a0c281c120e17db0f1d8239c162e53c8c0a0cf81c147660b52ac7857854f0253fd17748326c18160c4b2de3820042b920bb10bd89393c2e91fa4186499085c15a5da4184008572415224dc738e1729063cc2e241512087cdce38679c71008789063cda5a4ed120c58f42da6b7810fa18250c16868f8153c0b7e042f861fc306118243c1afebf813c5d8a0e43eaa16d524328302c1016094b0ee587cac631230791d508281417163819041c8242c12e21f090b2585d237f036dff0fb777e06100215c92de382ec42f627e4ec7c0c2d3c176e4c4edbc0d4ff54f020b4f05db9913b4f030c1d06bf8203c8d3dfb818ae485b4c15ca16e50f728279415ae1f770be78367c2ebe0bc9790087e7c2f9aa6014040a06042e5a6a9f0bc7b56058e020c1d0b2fa9c04d49dd5818400831943dde7d65538083074a7fa2ee9064d8266c18161f0b04c58212c18961f6b0b8596d1c2e6242bb06609f98b03030801062fb1a042f1e0a1d29fe8bba41936099b060587c2c1316170b7340d6d1c44b21730e340c78f43da643670b2f8e65ca7fa1e4317748b4d4bd120c9b054d8266c17b6093b2092828ec1816160b0f8585f6c1a76091f064b8222c18d6170b0b3d8281c3c2e16e705698334c2d26988105d294e943ddd98818400878942c4a1609064482b64ae8a088104dc879c410a21fb51c306020696e23e071cd38e3ac147660b55180a9c056e0242a30bc76dc06183a53fd63808790d1601a701a0338597b8e0353fd17748326c13360c0b0f858262c1896170b263a62c063f4a0c65048f87bbc8c2e0c93056968c0618beb9010bc782874a7fa1e4317748326c13360c0b0f858262c1896170b263a87e9418ca091f0f779185cfea9b901a6bd908149bb209c91ccb858243dde1e712adb94ff4123e1e43177482e9419360a9b06058582c1b560c6b0ba282d14144a0c130f4c82b6415a63a9d0f5c698063cc215e12e638a1842f1e170b354f87c2c732e099b177494ff3e4034fff3b5687b35440273b90bc7688061aaa1ed32a8d948b43b864b5318038e69cf85a76752dc2828ec123e0ad305b38325c3f4a0c1350008317ce686385f069a85dcc2e6617130f779a19c11e2174505958242c2f55a0018f6994f24162650592bdd57ffe3f965fbb041553ffe3cc267ff323d8597acfff5ad90b889049499522f130bc78247c18be16930f8487e94103a6224b6ffc5ce4b53d4dff8b8885a3aebff15c9195a879a415521e711e82567fe2b9216d3267382752e3ff69c30b1e547fed60a0cc8b0ffc2854f0bd41ff86c58216c2bd60d310671827441a9a1ea305148313410ba1fd2b57fc35c455694aff8b2891372e5ff15c90b699e00c1b4615d10f95822ac19560c0b0b0587c2c13161f9b06a585d6c2fd60d31067182944171a0d23051494724cccd4f7f854d8582c1156522cb3bfc5cd43e6a08b5353d56dfe2ba24ceb0faa833542daa637f9aa2891aa86ff0bcd3ebfd6c6cec2d5d7f85e6933aadaff1f8b3a8d535fe2e6a1f35045a98b1acaff094b05a58302c1216098b0f058d8c484b5517f8ae48252c58524908bf3fc58f4fe365b1b36b39d9fe2e461651320b9e06cfcb60ce31b1882a8c3c160dbd0485940ac142a2edaae3fd31fcd2be09bea63fd2d64e5bd) (ReplayFast.packedGroup 6 0x42674018b81855fa216cd23f4aff43006334212633823eb7fa3171106aaa7f46170aefd1a6758263b5fa33ef92d6c73f463ffe08af05af830fd2fa1d7d18b888353b2fa31fff0b888770cb5b2647b06a782f6c1876093b1789b954412fe17db051d834ec10fe1e17064b85b9c103a0ad35ee08307c11e215cd64e87b746187625c975a87374685060d54c6e8c2bec96e20d3b054b9df632ba31fff233d87afb4ba30a3b064b9df630ba3650529f07e7463ffe176b0ef587c6c3dea291cd4e8fc7441895c9d1a43283325e3a30c0b5de06c7461aaa0c353a3d647461aaa08e52a3d687462c7a16d3622887af4137a09e30af18778c17c61dd30b5b87c3c167a08bd64a882efdcea215cd0f46b0b443b8683a14d68c33bc2ba20da3123582e2c3f16090b0f8585e6c2cb608c31c2070b4613c280d130a1995fc84b6098b06c58302c2c16080b064582b2c14560d2b043c820042e4616511eb4987fc15f2099919e08335416aa28e504409343419c61e09045c82684169a0ae8c068e5f0413160d8b0fc58302c2c161f0b0f95834ac2cb60da30b91a9d4411c5e751ec5087d3b4ea317230b28933ac3eaa0cd53668822e42df1eb518f1e87b4c17b6093b178985f6c1a761e5305298785c2dce955106be7f5463da646e12e0882f6c18762f130bed828ec14a61e17064ba554672d61732f2a8c2f6c1876093b178985f6c14760d3b0f0b8325c2dce4988e4a8c5fd42f9ab6510fa79aa7d1ca2c2c12f4490d9ca6a60a3b1ecb8231c3d8e0c9729fe8790df5818e518fa19f6bca7f9b6518af085ce585825daf067794ff52f821e4304c582e2c1816090b04058252c10d61e1b0b25833aceb1e161f662882dfcab1ea6c13eb285a7c2cfe1fa539128904398a317750400a51443ed9b451b54f9563c7b2d94518b848b3243c19a4518f849889388a308010b1ea4145f72217350f9a822d42bae099f0b1f858042e7a1e85393d641461002163d048c82c642e320a570fdb8773c105e0aaf2d6f836143b8648b50b6687f350742e791866785744c9ba5545397f7ee463d0adb90ddc8c7abd7f01db918600878f5f702de91055a85ad412fa1dd70f7b824fc3d0217bd043eb36442d9a60b5051d8789c139a4d790eef736470b227b67062791a7c3bbe643d1a1787984e57e166ec2c8c790d532260b5051d8789c3e1afe90d4c8e0644f53e6c3f0eefb8644b6367f1b20ad78646189e17112e9f963ab03231fcd7f48d1a7c3bbdbe918f309f96bbd230c010ee4878f43da6086370308226419320a990b4c8595c10ee1eaf0b40836043f7a0c7d677085b3584220b2f6088afc443c8609b905038581c3c0e090737e185f6c10760a3b0f1d8317414ba165d043d85dec3df60c470f8b822ec190e09470af3835ec162e1733065487c8c15a6c8611ff98324c2f5a0c9504fc85d44156208b104e483124b245bf11a9feb4444105a0c2d0b179fa7cdb3e0c1d0f47857243b920d550f6983445982237a905038581c3c0e09070bed820ec14761e3b0bbd85a1c3e4e1f1705e382a9c13760d7b0596825d41392745f3e78879c4195252d90b99825a43caa16e91fa58ffcc1b3a0d73051482c142d6217e5056782e44e28e5ba104f999b33a2236d3d0f309ce35ec221e8ee088c24bdac2253fd3db387fb43d1e162f0616990f43cc2f6119a179d1fc159dd6118f21826e4140e1607068385f6c10760d3b0fe382f1c1a4e469f0b1787f341aea0bf50646879842e228c210f47708463cdaabe14e088314dbdc2ec10ce08fd045d8237b6724e19bd1b98230d1127a187ae3e8231dc906aa87b4c10c61e4304dc8281c2c0e1e07048385f6c10760a3b0f1d85dec2d0e17470ef387c5c2f7616fb0f6382d9c1af60b170b998334c15a60bb304a985c4c1b660d351985820f4195209550b7685e8c679668f90458832c43cd21ec906046af863da6172d54f087a3d9bc21e435ef0bbb8415a60b130b999fb6c3e2dbde18f69820cc2dba0c537af08334b9bc31fff2caf94ff3ebc31e17068b85c5c2fb60a3b069d87a9cda4629ab05bd87a242bda0dad2ba26a786b6366d670f21826e43c0e090737e1828ec3c761ddd32ac82c5c18a60cd2ef70c790c19a6eee1858b903c41371cee1b05a828ec2e761fbb053d8781c108e16470be38309c2d4e0da7068bac1842c92e8610b17ab384be4a1fa506328790c2b9e1ecf29fe82874183a092f05978324c12a64ec2d670c77241aaa1ed330be97c948bb61e610f2194ff4143a0c1d049782cbdd2c29d6138cf85ccc147a0b1304b38359c9d8617db041d8254c2ef616870ba38779c3d2e15cf33a182734fb3ecb610efcb3184160a0a55108e8771419520a230f6782aa43fca7c891a649ae7dc2c1cb618ae482b3de2c2169512b0825a414520a1526998d32416b60c0b0fcda45833ac31ed3041985b7590c20c53061e8259c2fb616870ef38772410c61df505f687e242dd21ee91bc57a5863e2e617b0bed859744de9f1618ee4832a412aa7a08c8b0c273440c1e161cc308573d0cc25579062e828f43bea096706b3b89842fb6083b0ef387c5c2df66743663085c143e6275fec330c25d43b9a1df571309c67c147a09670bed85a1c3bce1f1733a1bd1841609e2618ae4880342dba08d305f68324c2c121f890f679abfc1691cc618f698d8342e65f46186aa87b4c2baa16550b9982c4cfb521dc50f3887fc415524b9ecc30c254ca089e8618ee197c9350c30bcd361f721861aaa0a53062a85a9360c31e8f24df85c446f51e061cce08573500c1c06191688232300c308010ae4820c57f82cba1064882a442d221f3738e18790c1a62098b0fc58302c3e160b5b0b2d8d324916a1fcd41d09baac1aadcba1cf508243c916a1dc30fe6a0e85c7435b7f0b3b68e862ca21723227560e8618021dc90f69a0484734e3e073b3a828ecb70a0ad3064ba8005a842734328c48314c2c5208e70b99911c42fb6396b05768281c3b8e0a27064687ee42c420d74f0d0c299413c20b4906258302c19363d393ecf67a87254216d50f46aea8414ca)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x43a4db24c20042c7a43ef0be6be9242e6a1f35216c7e926823eec893d4f76926fb3a5352cd24c3554196e0b4f0b0ca8744fb3a0b853cc97492618021dc944c4836c418e20a710b38834a4161e0a8105fb835543eca1dc3343a82b4c14761e17048b82c5c2e2e17db041d878ec1a760bdb06238239c17f61f8704838249c16f6a04947d8af6c340930d550f1ea76243faa163505e2835dc18ca7f1b2d8d9b59cfafe1e77356285dddb7121e610b4687ee484560c03066c76e262b9216d332bf9096ce0b2b58950f885e2c18160b0b68f882dac4a0209d50fe98205419ba0a28cec4cc4441b3a7f1b2d8d9b59d7d22b988dac4d95fc84b6a1f10bc58302c1616d1f17cf8945fb73131e3d0b4682a3593128e892fc272626aeb60d54c4c4c3555fd121f970487877ddc1121f655118bcdc4f1d5fe89dd44820dc1aaa1f65343a828ec130e8db0c744c7ee414860c0306be75a263cc294b10b6a87e9419aef8b12c0b82d5b75130d556644826fd23a2e08905a787d943b86a23150e89a1d462ca0a8d05c2828ec16ea1f6f05b396954cab5ec89863fb04c41afdcc89f444835543eca302173388d0849dba4aa53ebf8293c5a6a74c305698790c685de88986aaa4745c11280891c26a8745a1130b852dbf8263bc1130d55061a961d4ca098089bdb3835543c861f65343aa874462ca0a3b05b3b6c243cc236310f0585c2c12161f0b0fad8266c69925f5aed84f88c4fe365b1b2fad6ac261aaa0835061ab57c3e6130d550bc7823942c326a9f7dc09563c732e68dd177482e149efd9d0986aa8293c11ca161949e099c743c860ad30b9c8c0843c2e17170bed834ec17b60b7b169a9376413921ec905f7a44243e3e0ba550846442618022f330ee4684276762436ae084c20042b920db105d885ec43f2e090f3f279ce9d4f018e0986aab98241b621f970fb2be823cc13da091c26be824196e7b66fd04d4ff4ab1ea780ed04c2c3cd88d9a098fcbb67c4a7f9aa09865b91a7b9413163d0b6987af42bc61de30b5b826dc3e1e0c8f05dfaffc41b4ab4097ef8bb026ab1e53fd05bfbd7c4183a1f4eda04c35543c860ad318108785c684217db50e89563c17b60b852bb1833bc96c6bbf10af083074514a098b05c58302c1216080b7ff8c33ad98a1bff186aaa8fc43c861f65181082b4c68421e1750e89563c2fb60b852bb182f6c19de9bf15df8c7d3c5a6a6712cdf8c5784183a28a5243282e2c1816090b04058252c2c9651fed1f8c35557be20c357ef8cc0846841bdf186aa94ff5ebe21f4f060e82dfc3eca4066faf8c355411cab450eaf8c35543dae0cf7056f87d9588a185f18fc2b1143f3e3081513586e7c6f89e2ee8ecf8c3554176e4ba704729563c512d89f186aa85fd43eca98f0e8f8c2d543d2a09952cf3687c62b9216d304c58232c3cd60adb212d8d8c43c16090b0fadb6bc416aa1e9504ca9de3414521fd30659829441ae217a8ed78c57242da6250104ea87f4c102a1ea32684828a3a5e3163d0b69a93c43f860823048787cf42ba60b4f050f82a7c13c2fb21212d8242416121f0904c58302df3a1a4f184008572550c20bb10bd8b8684176d98f18ae485b4cd0ea0a3b047d8261d1b62af710b728279419ee0adf7338836157ee30d5505c2948b473126866d7b8c7a14100215c906aaa6dc419220a910bcb87cdc2d6ee6717db8c2e141aae0da369b866dc726e20db1048787c3dcce2f37186aa82e15c741d371ae64a8e8326e308010ae4858f42da6f971068c85c65bae30aaf06d785c8c2ca24aff2d74824ac1a56172b06058582c3e16094b05ad907fbf2e3163d6e38a45c4191e0b3d045e8d08543a2173958b8c3555a2e30b854d68645c61002163d7d38835542c7a16d33f3f87f0c18460b0f73389546c170a1f6f0ae8933ac3eaa1e04f338cd08588a1a671bb3f858f38ce308010b1ebe9c62e6a1f35045a94b1b34e3163d0b69aa18418466143141c833542ca22b650495834ac1816160b04058362cd005dc718b1e85b4c2e721dc305698785c162e17170bed878ec1a760bdb04738241c16f68fb15ed89e59d10e21ebd0ee9adec310e3163d0b69bbec4157a0c23069ea81c63ede15d10b28933ac1a621f553ca28262bdf6308010b1e935fd6f618fb18b8885edcb5b1b7b1ded88d084f2cea1d10b1eaeec4167a08bd4d686eec7976216d5046a933acf7d668cce5d8ecec4aa86436b77e86cec619aa34c905ad8236c18160b0b0495878ad9b61bdb186008772418e20a710b6485edb9b63a4a132ee636c618021dc90bc0822441b221f970f2b87b5c17ae0cb704db8361550c21dc305698785c162e17db0f1d8239c120ed2b1062b85c454d62deb1525082d5bbd630d550efc82e14589a1e990b2885c8cb5d2d6b1bdf5947ace2e27f78d358c35543c7a16d5267582d5c170af8b116268bb3c19ae0d7d05d282d643eadd2b1ad8d92e0d85627d7f05ab70ac61aaa1e3d05c2be2c419ae1fa54a588bb3c1afa64170b9182df4f1ce0ce2ca58c7985e1621e5705eba22c4aa09f8b1bd9283553716374856458a00833163169530d6894044261c8b18ae6aa74311630bcd45e07c2c61aaa1ed30fffb7cc43fe60bf30af982d7c2e664c67064b77cc63b921ed367e8aa0c5f862e2310ef282f94173e09290b19bccc42d9a8c213cbd7ecc6b5b20c110fed820ec15761e8705f385f44e8d1f33186aa878f410c64d050ee196b6418220bdb0fed824ec5e2617db041d834ec140e0a2704b38785c157608070f4382f9c2dce0ad340988297d426209530b29835f43ffa4d79057685e8c187a163511179371342631e5f6098c2f356841813186aa878f43e260d7d05c18310c10864d7905d6828f4179a16353ebf82c1418dda6319a109941415f60a3b069d82b9c6a266875054b93a257b820c1333ac82f7ceb0e15eef118f08c544636c6757e8708c62d9a71ff45e07f0c61002163d058c87c64179e1dc32d6c991ec99520bdb061d824ec1a5e1e2f0bed828ec1a76081d0f0b8325c2dce5b16d418d37fc2c7ab0310b9e9919b6063) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d79060985a4c2d9a6d3d0be89fc6ccafe87e90b8f830e414a67f42c98ceb4646842177b06c285f6c144e51a5064685b343c867b66d68cc35541b0a0bcd0ff987d959b21d51986aa858f42da6a2190af182f8c3ba61edf057f822f419de0b85488cb6065ac3216f30f6aaeda322330d550f3096b6418760d85051d823ec192e34211e00a87442cca0bcd0b4fbe86484b5d61986aab6064aa861e4306c287d952431fa1984c58362c1816160b0ee5828ac10d60d2b043caf9a416aa3b64c90ce8744c1d247c4d10cc35542c7a16d341b4a7ba5803217c30fe1823fc3ede0b8506c2b4064179a0ce3720cc7e6c2cb60c0b0f858202c12966d7eec0cc3554186a3421047d828ec18760ae724929ef13a0330d550b7987d9540334b717338700663b921ed358f485a743d3a0b6f2fa1b9fa41aaa1ff30ee187d94107a391123e279fa6940a16cd06c29f9fb0fd315c956f49c16484b6a9d104c58362c2f160c0b0b0582c2c3b960aab043585b6c16d6778d573482c2412123d454f34828a35bd3363104708258410160a0b0f058342c474a0c0b0b058242c16161e6b056da87c418d61f5b04d59de34108a6124d8f4c35543d0ad8695f74824d4186a163525b88d0837dd355430ae6a96a33dd31e610588835554dd20a850f1a820d4be86e2317374c2e143edda6e9860896b6412220bdb0fed830ec127617db041d828ec1a761f3b05dd8221c158e0ca704b38279c3fce1e17055d87a1c17ce08fb0b838325c2dce49256db487f342e1a1e850ee4835543da6f769049a82f543faa0c35050c8206468420bdd0ba885f44133a0c33051982dbce8d20c790569a9ca42bf2165904ac87fc418da0a92fbb4c77241aaa1ed343b485a743d3a1ff3041e61da61aaa3c015db4c7d9543a1db6986aaa8da566d2397118888f0043eca6f34d9b4c77243da6169d0f4e9699b46d30d55049a9941306d31dc906aa87b4c3bca0be5046f824a42c660c6f05c2a55a49a0afb30cab4c3615cad30d5505e696c6cfe366d670ff987d947c0e0a3b04c385c8c2ca264173f2d8338c6c6208a3040587c14181608d11b0e6f9a63c4a70f10b12679a616aa081510f26b9a616aa750505a4639a62da608f10fa48312c1496164b06058582c1216094b05658772c10d60c9b05ad82eac2db60d6b1e9c9c6b584d209952d9287f4b84d315c95e3485b4bf8d33dc522f36f1a613aa250118fa820543fa6453b3cf6828a3e8d334c96ae087d6c12161e0b1b18691a672621fa532cf611a62f9a4e22fc34c300530d21e3cec34c5b5590d198698f038789c15ce4b24e434c5735676188699e9c9e99be0d30d550fb2bcea3a0d3342105278313d00624b70e034c30041aaa1e3d0fff8226419320957053b87f3c3e5e0caf04d787ebdd3521e436ed487fcc3ecab3a9755485b355752b3b145d46aea6137266db733862ea7b3520d54f9d4e56a41aa9b3a98bf687c74193a0d1d048e858bc3d1e092f5cf882cbbbb530da50b6a835543fe6b5a90f8eafd242c5db5a9f55485b35cb5195a98f0ca17c3cb53c5a952d4dfc6d4ce1c5a986aa87a3c2c32c4516cd4c2e1499d60acef4d4f3aa5a3520da50b6abaaa42d9a45dce8d4c35543fe61f65655485b353d52fb9105c2a9284159d9ea986aa85864f6ce1e8ee754c5fb58d521f1d064e858bc3d1e15e10be69a7bb8d5316d50f8e832742c5e1e8f0af096b53d5530d550ff9b2aa61b0a0d555fa4858bc3b860bcd6e54858d44c4a1e610b88a2f043d1ddca9bb6db6e4339530c010ee483555ac52089104c8836443f2e1e570f6b82f5c196e09810f14b6ca417aa16350b0c8315c2b9ab0a9234f820db615317f56f94a52c5ad120c650fd28261c3eae6365066b77ca696720a3b04c39fc6cb6366d6723ad9905c2e460b5723028338b4e531e3d0f698218c13660bfd0f9176ca6957e083713728c5943b8615cd6924a04a51a5294b1063287e943eae0cd7064985c4ce6f20a3b0fd38c4443d1a0b5cc694c78f43da66ae10b4682a3414760b7504c387e9c16ce0c971888830f41b660bad0bae85ccc16ba1f730b6e93de4cab60a43347c82d5b02531ed3062b85c443d1a09c9357085a3414761fad0fd38baac6221d6298ae485b4d9192c4516d14ba0a5f45316e504f2afdc3b45308010ae48355412020d01064882a443d221f37255282e141aaea429042bb50a43fae31652d6c8770c151a15cd05ba834c464e27a98ea14c5f34b68e79c738e1690a723a27d9d0feb9d30c2f9a8fc90f219c70bd053cec96ee4a4f25f79215cd06aaa80a523a20b4f6844680a6149e4edd0aef826fcfb3a4aa53a61a3f243c864e1d525063f26604aa7c9051d82d9c192e3f79188869f2612f617fb057395a73f793163d0bfa85f3557920abd4d246af262c7a69c31a0c83554170ada4904c764f261aaa0bb705c2a4744fb3a1df70be694d4bbb9308010ae4a1b242fea17cd0af0ae7242e020bb10bd88243cfc9ea7813f61828ecc54db9c986aa858f42da69ec9055e85f0c3f8608230611834f43e7a0b850fb791c8c3c86566f1f5285d5537e19ec98400858f49afebf48e764c20041aaa163d058c85c643f6e0aaf05c285735cf2186c98400858f5559217350f9a822d4b4f5aac9de6493b743bee09bf21bf6cb277b826d08e964c202c3c160c0b04858262c3cd60b4b2ed56f3261aaa3ef918b296b643b860b85357082a34147615cd05ba82d9c187a175d6c648243ccab61f6eec64fcdc4fe365b1b2fad9b59b91930d550b1a8586468426505057d828ec1a760ae7068b82a5dbe91bf498be69ea7bbe9308011810a37448bd236c12e2b8304c3cc2a231066985a4cd2c2bdc155a496b7d06920d010feb85f34a3ddab498ae485b4c2dca1ee50fcf85e3c2cbe091f21f79e7bd48a18349ad6fb3524169e084f05278a7955a93c2c104c7735262da679ef5b248577d3b821f1f05f782afc3bee09bf065f9205c3e1266a56ae09f614fcc20c4b05258592c1816160b04858252c3b96086b0f0d85b6c17166eb96724a62c4e2c9ce498f318358c94ca) (ReplayFast.packedGroup 6 0x1e5748e885a3de9f209e1065c733e78ef2d4f97a7cc355569f31f654e54753e7bef23d395fbc820042b920d553d3382ec42f621fb10fcba8744cf3a096505b282edc16ee097717ef82d24144a6bb133b08784b7ef30bcd38e177de61002163d0b9a87cd4116a15d705eb85bdccf3a084f0f668278480b1c7798400835542c7a0c350b0cb2965a6f21735065a82f5c109e09e1531874de696720a3b51b4822443f2e8868c1bcc35541b621797063b827dd00f2161934b385edb1af30d550b1a820d42e72d97962bc831dd3951c579ce54836c42f2e6967435c765e613ee9ca8ccbcc35543ffe0b370b9b8583c3c1e08af061f8770c3eca173955dcadf64147608fb5b3c82e142ede0bcd0b9185944fafec2d8db3cc7ffc71d6c47906a782f34eb35c679cedc87a1418021dc906aa87ffda4f217810f9485cdc3ecab2798b9cb2963a4f31fff69dcb61e42c1e1e0f045782d7c187eabb9051d823ec192e384d3bec8770c71d639a7623c8353d48f30bcd286d711e6945609c90f64986ccf765d8798ee4baee41b620b29063b827dc1aaaa0790b0c85edc179a7e7ed03cc35543fe6807986aa87d943c7a4b3918b2828ec16ce0c971888830f43b862e49054685a34604a1e170bdc87ee42fb60a43060194e13d7738bb958ac6aee6187689b8e5dcf09641aa98bb9847b82f3c173e9bd8e9dcc35543ffe17970b6b82cdd84b20d55205caeda41aa99db986aa82a142c6a1e350eea85f54106a0d550b9c82e15f372a9b905e6bcdc3f3731fff044885e5c2daeda29059b6a6e763725d7f0667626e63c4e0ae74eec6c6e61002163d33bfbfae43cee0bcd6a2ca3ae3fd730bcd475cbbae53952efd8f75cc7ffc13aeaed905af63ae63ffe86b9735c8275d9db20b5ef35cc7ffdc2b217372ec761ae63b921fff05948783c4dca61faf55cc30043b921fff0b66b62e41b620c71053882ca42f2e0c77067b827dc3c1e0b0f06478361519725b7f0f3b632e61aaa0b853f3f85edc2eca16c90b3d85f6c3e2e3c0130146e2e610f259feec5cc30043b920d550fffb14e4112209910f9487e5c3cae1ed705eb85cdc196e09b70f1487fcd13e20d85543087d952e72a7390b0c9f9fc18ad97398b6a9436d09b1a73986aa9f9fc18aecb3905c282d5c2e461651616cb54e39673080106aa8c01c71d63e0704e4828ec1a8e9539069a82a542e4616516a9c83354b5d23545069885cc4168271dcea9cd33adad6195398f6982ecc138a3234e29cc77243da61fff509c833942bca1de50b6b823dc179e0b9f05af8237c3dbe0d85576c684e61aaae4390ff987d942b9216d3461c82a15f45208010ae4858f42da68639068c85c6414ae1fb76eb8618e6100215c906aaa28e419220a910f9b85addf6e18a39e338858f42da6fc39065e8308c1a7a0d5505c2a81c3f8730d550b1eb30e4167a08bd0b9cb45c39873f3714dec630e63d0ad439056fa8063a873a1d146e88d083c8730d550fff87bfc2bfe0b370b07822bc1abe0c3f1c26820c41b0adfd9049a858d47c0e0a3b0b938218c3d1a162cffecc7c24103a8e68efecd763ceb3650daf7ecc35543ffe5b1b05c2b51642eddb7d985ed830ec127617db051d834ec144e1e17064b85b9ceacd9bd98ee487b4d83b2169d0f4e85afd23b2d5d959b48259c16ce17db051d82f6c11ce1e274eecc3554924af8690b46820d4b02a1e753f88757661aaa16cd5430ac764129e17656cecacec533b1d9d98b6aa6767e3b20d550ff997a2472226916f8ecd33acbe85b1d98b249f5fd5f3191d9d43085c4522b2094ee0ecc77243da6ccd90af28779410be1ecd576cc5ce59db30d550ff987d9555b216d526758355418de0b856d6c858655f321f8eed6cd8e14b772af9921336ab661aaaf0d90fc785864b7720c6f0b2885c8c99d6c2d9840087d5419aa5ae91aa2a5f04168271dd069873367b0d2b1590b66b436534e20d550ff9ae36589b31649426cd177499d67beadc6ce45641aaa1f65646ca7f4543a1c8d986aa858d5a0d1f0d98b24bc9653931d0d986aa85ce572b2e3590ff9835543ecaf0697dc893b7486fe0a4f4e8499c743c86436b6964879845a6a276505ed830ec127641250bed828ec1a761f1f0f0b8325c2dce16950669acb246a89e35986aa824d4186a16350b0c8d084149e08fb057d9ed1c14760d3b0f2182a5d63a23e074ee0917a4157e1e615c58832fb72b30d5506d2b25642c3250db0527725665966a1d1267593b7362b3173970ac745662e729159f92cabe63c2b3384d652c6856618020d550f1e87ffc156a16b50bcf820fc147e1e810bde821f43bbed8694d2c8313c2c32176505e68b2cd9b224ceb2cd2669662c92173921bfabe6394b30d550ff9a72a3e4b39059492c823fc86fd9259ca2cad16504b2ec58e12cc30d578b1825985e6b90645071bc5986aa858d4e16aa368f62cc35543fe61f656b1485b34fafdb459846f90dfba8b30bcd3b0b651662de61f557c2c8237c179a5b1afc2cc35542c7a16d36c3487f0c18461f654e5485b342ba2551b0f02641662c7a1edf057f82cf4117a384d4fcc82f3562e19f99aebf85bcdd731af9986aaa72641b4a0ad50b6a8235418ca1fa56b4caae643dbe0aff067782e143fe6eb99d74ca874357330d550f69a7664166608ff2fa18207c113e1ff339bc828ec16ce64db0b669436b3b330d556acc8237c3ede0b850ff9aba65c0c1d5998ee4835543da6fe990af28779417ca09290637827bc1a3e0b850ff99cde59ba20a3b0f0c85aec130ef8b10be883045cad1fe9986aa87fcd395216cd52d49a3335d330d550b1a8d08411f64c6725b875a6618020d550bcf820fc3e7e0b812cd2859bc3bde171f0fca830e43fe61dc37338b6e455752177b047d820642fb60a3b13148785c2d8a0ad2ce4cc30041aaa1e3d6a8c82ad42d6a179f041f824fc3e7e1e8105c085ef410fa59a50b37a4c643cc20b1106c2b61a5c1321f6506aa87fcdb721e09986aa824d417aa0c35040c8d0842ef61f7b0bed820ec144e1e17055d87a1c17ce08630ee182b4cb70a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc0b0bdc8312c140e1f490bed858241b0e0c47247b7e296e90a08010ae4858f42da608f1279282d54e6c266a506258292c1816160b04a582aac3c360ccb05d58e5d4ff966c570ba293f1c14261e03048187f4c2f2a1e730514823b41ada17090f9682204118217a8d592c3554152a1dd50fca831543cde832505f7a8c97bf0a481753c260c963da69d254c92a94949d899d258f309d214b02edf85240b9179c1896d525860582b2c16b6b544d292c28ec2e263cc8c292c31943f4a0bef7f1287c7b324b1e3d210b87d4c3e4a1e530b92822942f720a070bed8311c11ce204938627f8963b920d550f69820c5a8b21e6f276e94fd418721f952b17758961aaa1e3d0f69910ed944a0c550b9985c4c3ea61f250f29881241371ca258f1e900edbd0a0939281d74897c44adb04c912c79857161e2258400858f42e6a08b50f8ea14143cc20bcd262c7b0961002163d33bfa30963ffef4c57412836c42f2e0c770f0785c3d704af825a55f82fdb704b17f57c629a59ca8cde8258fffb5f1414ae1fb705e7820bc2e5e08af0b5782ebdb88a0a2f0f8ea14141aaa1ff30b8885a3c3eca5ad97322bb744aaadd7c58f1e87ffdd78a0a7d045b8343c13fe9bc5255f836fb378b17f563227af163ffeedc50eff82cdc2c1e0b5f051f87dfd078a95d10bfab1313078b95d10fff82a741a9e15cd3db37b7178b8a09370607820fc2dfea5c50bf6b4e142fead4c4d2e2d2afd37b1c5c5840085725e58a0bb10bd887ec43f9208f70f7b8223c1aaa1ff360e285fb43e3a96850efb707175d8a1df77022a4744176e15cd70d0b85635d8b0d550bfa85f35358afac50b24932d4143a8e090bfb830d49db5fac586aa82edc2c329a08cd62c3555158a0bb70472ac9e3158be1a17a7c7cb17b98a7a7b255fb61a5b70a94c506aa9519d088a08e50467773162fdaccc50f5b87c75a709ccc5a33d87c753709f4c58f2bbea13698b08b76c3475317ff0a16beca62e6e142f7e1ddf4122713179a0a8a4575227e317568ab744dc62e1e15ffb1d8c58f6987ffd918aa0c577a2723163da61fff0f1987adc111e16df5ba2877fb418b0d33045b8343c3ebe09ff044eb61a53a09ef45fba2824dc181e095f5d227dd16153a8504dba2fed14113a874551a2a14143fbead44c3a2c2cd5ba89fb4584678313c109e0c570bdbb6c13568b55054822af515c68a93456822ba913268b1711042778d162e22174ed1a2c772411520c57044ea14137a8b17110467775162fae15f7045fa19135a8b16ff5d2273517528a163d0681b65136a8b15c90b6997f9c13aa0a150b0a828a43fa60d092f387651612c236311d22820e3528bc1451b188282c2c1608ab69648798c1462f7850482705162b92736106258592c1816090b0f9582e2c514a1e632ff382414da3a09d4cb22c2e7db609e6458bfa87c757a09c64585e6a82130c8ba159044e8313b748b1fff0507b2c143efdea458fffb5f43548b089d0b88a1413148b1fff6682af1141b4a1fa5064f96b65f88a0c3ac122c5fb583b1fc45d2e890493788b384d5e82771162fea658ece22c5c75740a5ad9061da9745caa1f44586aa878f43fe61f1d6822879f5408a3accc222c35543c7a1ff30f8eb41143cfa3acd0467a14143c2e2d01237074117008adb04c822c5c442f6de0458b66a8a13408b850539338785b008b1f1d50ac7fe163ffedb050fbf77e1612960b4b06058242c18961e0b22f37de161b2a0b9536f375e174f0a0b5505caad6134f0b15c95dc2827530f0b1f090b4aa6613770b3ef54cc276e1742b29bd8cdc2c7ffc3d7e1ddf06df85afc17ee17bf5ec274e17bb0a1ddf06df85afc2c5e1fd70f42af6175b0ac1d8eec2c36142f9a71c324e16b6165592f585068e832fbeb0bf4692a336d6162da60c4b05258302c2c16094b055582d6c17565ed9187a666162da60c65047899d9c13aa1f49060a8205418960c0b05ad87f4c2b92094b05659e05bbd0b0c01061d82b9c9d8a16411b60878e4bfb5b6859b609ee1468419685840085724176217b13f279d513f50b0c010fff87e04108208910fcb87b5c2e6e0cb704db87a142b9a7a9f504268a161aaa85050f30ae2142de61f550b6a8d32416b6175b06058582c18960c6b05a482edcabda08e57ea89ee445e25b885b133859241aaa1ff306aaa93c5c2b21f652d6c90494e7061fa505bb682163b92d869678285ca42e1e0bf736b385edc113afd04e782c7b4dce0a0d33055b836fc3e3af304f382e1c14106e6d67598261c17360a16ff0b5fb6c163e3a9bd8cd82eac15ba0aed04d582db59c5591cb0584a78227537b1f305ee82a7413660b1dc9045482adc1b6e0c57044eb74157409fd05ee82a14137a0b94b14282774163cc2643cce82e5415da0b9bd9428285efb9a0b1fff04ff877fc3efeba050f5f6541750c20bcd5282f1365e542174ec282c35543c7a1ed30fffae8143dc617e30ff1824cc3d6e0db7044782a3c175e16df0b9f82ffc3bfe0d856c34bd8142d9aa8610fb297e6d09b1f60586aab9814186a16194302798161aaa1f65200da1816119e15cd2fcd6e8163ffeeab964028339415ae1ed70fbb833dc3b9e099f06af85d7c15be1e8565dcb85641aaa1ff348e885e3d56120a652c9c92ce42cbe0a3b42e88317c103a53fd1e9c8326c13360c0b0f858312c2e1645e6e402c58f43ffed7f90f5e826f42d6e09b70f878323c3dbe15ff0f4285ce557720a3b064b8f00523a2f7f98fa7a41655f31d7f98b1e85b4c3ffe91f9055e85af42f861fc3041187cdc196e0b0f046f87bfc1b0a0d550ff9a4744169efdf95a7c829957bf1fdf9bb33835537bf31ecd64fc92ce462ca5939051d835fc16ce311142e8830f41b3a0c7f0bae82074a7fa1e43054685a3416ea1eb558fc727e61aaa096505b2b4bc363f3178d118085d3323f31fff633c85bcc3de609f30faa833542daa1ed51a6482d6c2eb61f5b066d8302c2c16090b0f858312c3f960dab0f2d831ac2d361f4b597c85b5c13ae0af745dc82d7b65f308010b1ea65e51af28379667c834641632) (ReplayFast.packedGroup 6 0x17c3061182ffc1a7a1f3d7cf285a151bc9e9d5cf6ab075543cad385054285a145dd2c2c106b79f13c12ddc1d58bbf879fcf89e2ee906c2a30933dab1e3d0f6982b550d2a8c250bf187f8c1026177f0f3f8b8e49535c6d58f42a1a543e3a17bedd6ac7ffc178608b70f1f85ffd25aa09fec56ae91a4726217550632b3b9325ab4abf0f8e836fb45ab1e3d7caaa935414fa167d05e182adc2e1e1e3f0bffaf9542e9e0d85255f836fdc68ad8c4d26ae13543e5ede54c26af6355f1ab0c2f0bd7b3953b1ab0c01706a8310413ee0b0f0647af954957e0bf74822a1413c1ab1fff79aa87bfc2bfe1dff0b9b82d7c187e0a3f5f2a87ffc1b0a8c2553aa87d0d9a0aea450f5f69d563ffedb55668287afd7caaea44edaac35542fea17cd120c9a64c170a5a9ef9aafb5550aaa1e3d44aa879f43dc60bff06c292afc2f7eed055f2aaf513daab0bd7065b826dc1b6ec55506c2859254aaaf8c5041b695562f9ac394e2aafc55418ad85558b9fa2553f2ab1fff044885e5c2cae0b37045bb25563d6e895586c2a1a53e2ab1fff5f2a82f5c13ee0c2f0fef830fc3c7e173f4f2a6f956709a8e54ef2ac3615ef299e5586c2b5f93dcab09850fa1a30939cab1e85642a639563d0a163d0b6987ffd90aaea554d2a82f0c2f860c23065b82c3de0a99a55d52aa3093d4ab0cff7bca6a9563ffef255492a8783be4ab1fff512a827fd24ab0d550ff9a215344ab0d550f6987ffd10aa1ff305f9857cc3bfe173705af828fc2e660c97051d830ed30aa2ee904cd87c2c2e1639310be6bd65330ab1fff668296b643d7dc8558f57b01a310ab15cd602a7c15611be093f05ff834f43e7a8de50f7f701571f2a0bc35a62a7e548d3e0dbecfcac5fd59f2a0a65528273e57ff82a504c7cae9e55ef2b1fff069b8283c3efe16ff434a69e563ffe9b950beb857dc147e08bf5e0a66e563ffe939506db82a3c17fe1dff234fbd1142f7d9395daca85785072af594e1caea825782983958b1e85b4c2f860c23065b82c3c11be0d3d0f9ea5793eb2b4adb46126d6563ffeb6956ccabe655afca1eff5e8287afbf32b0cb75e82820dbb32b0c650fd2a2655782a0cb750ca626563ffe173705afb3414193e66170f5f6865618021dc95e0a826441b220837066b87d5d0a0a7379051d8261dad11b695858782fdd184a759b428287984ac2d8695f94a824dc181e172f0fef820fc11fe0aff255fb5313e52b080106aab12543e020a570fdb82f3c105e0aaf06d7b7114145eaa450b478e1343fe61f1d7322a14143f4a5ad920928273b892b0d550b1e85b4d782a1ebd04f18578c3bc60be30b5b87c3c3dbe1f3f710a82efc3fe685150fa785864193a08e550e882734d53e167f728abb0243c860b85067797aad77e2ca090f3082f6c1876093b209285f6c14760d3b0b4f8785c192e16e70b4a8334d7b82161f05d287f94514a080104c58362c1816160b0405821ac1756162527e58e1e3ca2b0d5505c292a9577e1851586aa87d95a22a16cd648a830742bc29a14e48ac2dfc123a40675b42ac743a22b17cd0af0a3854684208fb22f4828ec2cfe0ae7050e8db05342a711f05bf63857b42a0b7f048e9c29cfd860a3d051d83674db52167f04da88be3b42b0c1d4d0af28542e620a5117ac7285613160b8b06058242c10161e1b7ff8788562fea1f1d428285ce42e22f7f8de0ac20041aaad7e5068085b5c3bae1f3746128790d6fca1fd75ff287fcc3e3a85050f30835543eca9c450b8896b64c8f60c37042b904942c6e2011046b8207417161fa50f84b01837fcb16cd05b1835543fe61f1d633c835543ecaa230dbf2c27348ac5d7e586aa858f42da6d9e5055e85f0c1846090f046f824fc1a7a1f3d46f282d3c2c32cde50bfa87fcc193a08e56dc8827341aaaf9e505c299c4cf1761e6134e373797548a09bec6f2c59252bca09bf0f8eb45632bcb17f50be685785f3ca78bb34e37e7961aaae6e95dc876797e3ca08f705cf85e7c957e9645042f7c7973aca17f56a72a11a4acf6163cd0f2e30945dd20c9b04cd8302c3e16098b0b858e4c5e9c9cee584e6820042b92a2e50ba4aab943ee20b710bec8220414520af50f0682684115a30d8d572c20042b9217490fb882dc411020a290ee88a32345cb080104a485c2462d208810fda879443c1a45ed04b68244c3d59f4e58be69570cb68dd4e58400857241aaa170105d885ec410e21ef746128790c5dd21f430ff98326c1536169b06058582c12161f6506258306c3f36091b0fad8d325a6ca9765652c85b34633aa78158e8b04232ecb16d30bf6824741a3a1749040785fdc101a0c0d055687db416da1ead0639832cc4581d36586aa82edcea8a1619652ca87442d9a0b853151859db3acb99650f7b877dc1aaa17390ff987c743ecae159428285b34b5b20c3b79b8828ec11f6e670ccb2f2594166a80450eef725961aaaec250f21b48942bbec1d90bf68ab242c921f6506aa85ce5df4a093505ea87f542c6a1e191a10820646412177b0fbd823ec15f646670bed820ec14760d3b0f0b8291c170e0ae7054b94f24123a0cbf055fa219416aa17556fc29205da8ca16950f8fb35149d8aca2539b0b5e1417ddd4658f3791f14e4ee1e610f8f9cd8418960a4b06058582c14560b5b0695ae2e310cbc0650f8f87e943e12b3a54734a1e958261c065a762b2894e4ee0bef0f37831954649efa5a333835543fe6091d068e82afc197e852568d287c7c3e12bda4c3d2cd8c412c20a0b06858582c16160bcb0635826ac7a8a2c78d9d2f7e14902e87851ee29179c6c620c4b6a92882937b4b9da55c6282fbb3b4b1e450ae4b7e157162363104b08202c14160d0b06058582c16160c4b05e5831ac13561f49042282dc414521e951e32bf1a47a89d1a586aa878f43da608255592a4895654aaaa527629085c14761ec7064b834d4162a1733052987d4c11260ac50f6287ee4140e17db06238239c599ac860d552d3b75bf0a481766a2ae2c3654b0bef0478be295f94a4edd6fc29205d9a89fca5efc29205d9a8a36310f378202c1872)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x9e5056b87b5c19ee17cf04cf8367c12be0d5f0baf87d7c15be16df4c9a87e7c3fe61e8506aaa62d43e862ee90fb28326c13360c0b0f858262c2e1608010be68a185cd02178f064ebcc25395198b586aa85ce43eca08310be6a82d42bc2178f0b0c832754c01a0b586aaa74d417aa1fd50b1a85864684232090bc785dec11f60afb22f485f6c14760d3b062f8281c3c2e0ae7054b828746d82711f0b2f8b1643ed60aeb060582c2c10161e4b22f387e9418ca091f0f77b58949d899d35c29a94ff4123a0d1d064e8b1642f1e1f6b06058202ce9ea16d53206614d62fda9ca9538083075e61199358bfa835543e3a1ff30fb293ffd0a09b135d16a85fb5426a16577c6a684d63ffeac35044882f5c2e6e0cb704dbbea143e3a0837772a82d0c12862ee9064d82a6c2d36099b064e824741a3a0c0b0b058242c3e160c570f1b828dc189608cb0fb58306c3cb60a8b0b6582f2c12360b4b0b85a2b54f89dac358fffa90d42f2e09f70f0782c3c191e1f1d7c12690d7086a0cff6f2a610d63ffee835051f834fc117e8954f41ac7ffd75aab0350f71a25542bfdb0358fffbaf543dfe1dff059b82d7c187e1fff0b9cb5f543d7e1fff054e8353c1b0a8c252333a91e3afab0d550fff85fd43ecadbd5616085dbc2d0a9bd4edeac2a1537abdb5546127af570aaac95579ea8277d12a9f3d586aa832758daa17f50ff9824741a3a8dd5046782d3d0d2aee55054285a14709aad48c6eac35542c7a16d30b9c87d95d3aa) (ReplayFast.packedGroup 1 0xfffb06d412321e57063b8773c115e16af05d7a2553836b15c90fffbdad41b6208290fcb821dc2c1e0d0f0447a2553ed6b15c906aa85b4c3ffeb135067285b943dca))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| pos 16 ||| neg 22 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 84 ||| pos 103 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 16 ||| neg 22 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 84 ||| pos 103 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 16 ||| neg 22 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 84 ||| pos 103 ||| neg 124)) (b8 : f 8 = true) (b16 : f 16 = false) (b22 : f 22 = true) (b32 : f 32 = true) (b38 : f 38 = true) (b39 : f 39 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b84 : f 84 = true) (b103 : f 103 = false) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 32, 45, 65, 77, 79, 90, 113, 120, 169, 206, 249] := by
    by_contra hno
    have : (neg 8 ||| pos 16 ||| neg 22 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 84 ||| pos 103 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 32 ||| 2 ^ 45 ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 169 ||| 2 ^ 206 ||| 2 ^ 249).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h32 : (2 ^ 32 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h32, h45, h65, h77, h79, h90, h113, h120, h169, h206, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 32/2=16 by decide, show 32%2=0 by decide] at ek; simp [b16] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b16 : CertH5.Sinz.extAssign p w 16 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (16 : Nat) = CertH5.slot 15 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, true, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b16 b22 b32 b38 b39 b45 b56 b60 b84 b103 b124


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x75c1ffd07fe03fec37f817fa1d5d83570157407f812bb032e0efe837f702fe0cfe82e700e761d9c09fd00fec1538093a009c1b1d87bf03bf40c3bc3fd80dfa1afc076d82bf00db43adb06b6017e873f021b61bac1dad0156e0cac08ad0796067ec06581a5a0e2d830b013f411fa07cc0bcd01e6f8773037340b981d9b046606a682536014c00fd0fbe0726c0c98149a1c4dc1898089a084c004d86e300e340d1b0e460246802341e180e1a1b0de0b0c1d0d06860286c12183c1a0e0d818303df43418141b010607fa86fd705fa01fa877d037d605f419f503bec36f816fa01f50f7a037a86bd7e0af402f50e7a067ac11e801ea1f7583dd01dd436e816eb0eba06ba825d70f3a073a80df019d61a741d7d06bec0af812fa017c0275871d011d410ebc00e83f6a0fb407b586ed02ed43b6b06da02da87ad03ad606b41ab5055ae02b41cb5065a025ac01683e6a0f3581cd06cd4166a03341d35069af814d024d402683c6b031a0d1a808d61c340435001a0feac1fa837aa0bd5c07a83baa0dd405d58675007543dab076a036a86b5415a805aa1cd5e0cd404d5046a006ac3ea81eaa075586d5079f416a81aab02aa04aa805570f2a072a8195069560a5402550e2ac08a800aa1f9507ca03ca86e57f05ca01ca8765039f60d94099500cac3d281d2a06941a9582a500a54392b819f032541128012b0f8a0d8a824561a7c1a15050a010ac3828182a0415e0814001507f20df2c17c807ca1de58679027941dc80dcb0d7205728739702720472803903d9607641b6505b2c06c802ca1e650732053280997c38c818ca04640865801903e940f4b0dd205d280e90369605a409a500d2e1ea40ea503520e52c1948094a08a5802907c941e4a07241b250592f0e9202928049078960e2406250d12c0448384a0424082581f1029f4378b82f100f1404f838fb0ee20ce2827161ec406c50d62873107d141e8bf06a202a2831f011f6087c007d0fdec1f781f0a07841b8582e100e143b0b81ef06ef41778077b0ede06de82a1602841c8502de866f026f4010bc06083a0a0d040505804107814340b0102060281010201600041ff907fce07f81bf905fc01fcc3bf0037a1ebd83af017e433f209f801f90f7cf83be01be40d78357b0d7c057c80be61cf80abd047c07bcc16f03af20d79c0af012f201780e79819e069e414f3013c0e3c831e408f010f20079e1fb81bb901dc015ec3b700b7219b9826e072f403703d73075c065e81ae7025e045e82ae00ae600bc1cb9005cc3e783e720f39039c0d9c82ce7f834e014e41e780e7b031c0d1c830e61fd81bd905ec01ecc3bb01bb205d9c3db01db206d81ad982b60736419b3046c006c87d603d6607581b5905acf01ac0eac83560156609580159012cc08b0367a0b3c033d874f02e6407338766036640b301333069e00cc83a66053c093d009e878f002643e33e0e3c0f19038c031ec1a300a321a3d828f02464143004330e0c060c800670ff407f481fa06fa60be81de906f4c0bd033d209e900f40f7482ba7808f070f4187809d30074021e875a60d68056904b4041ec1cd00cd20269c00d03f520fa807a986ea000f43fbb06d402d4826a403501d5206a9f83f706aa40fb8155301540dee872a60ca808a90f940794c0e503a520d29c0a5002520e280629868a028a400530fe407e481f202f261dc805c90ce4f04e400e487b203b2606c81ac90564c059039920cc804c98232003243e9383d201d243690169301a40ea4835260548094900a48792039240c93e1a481b8905ee02c4c131003120e8986a202a240510391301ee0644812270d840184834207776050809090084c3c100c120ddd010402ee8202787fc06fc407e03be302f800f887bc606f01af10e780678c09e011e200f1c33b813ba1f700f7186dc00dc43ae306b802b8825c402e03ce201ddfc3db81dba0e700671869c029c438e30638003887ec03ec607b01bb105d8e03b01db106d802d8c1360036202b1872c032c40960116300580f9883cc781cc06cc43a601a630f180718818c61a300a3101180e18c186010620031c3fa01fa20dd005d186740274403a307680d688734419a011a21f51f07a803a882d400d461d500d510328c34a014a202501c5183140114410a3801402e4407203b2306c804c886a460a900291004887c403c440e23c06203a220d100511824401844342302080408800407f860fe007e101f0e1de00de102f00cf0c13c003c21ee182b800b8439c20ce004e10470fc1ec00ec21b600b6180d8075840ac301300e308318011861fa007a10dd0e0ba00da102d000d0c0db81d4206a186b702b7405ba1cdc0aa10150f0e50065081280228600a01f21066ec1e4009ba072008dd803707d74364382c8074841a400a4304900090878860e201c2106108108000840f83e1dc009c10f600760c0d8035820ac180b007304198009830460006087d0707a003a086d002d0603401d4106a0c0c80348202410e2002208010787e003e040f00370305c001c08260601800e810d400540c050039020c81c090011020f00070180c0004043c030500010083d74180010020001ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ae582948121c1b0e0a8705c382c9c13ee0da7051487fe41cf91d658514873c433a1196585008137414520429053e82f0409920f1d06a6461960a520ff306c385ca4170e0ebd06d38353c33a212e904d447a9608020a6107b081202254b04010714810ac15d610a58f6c812023e4b1fd90c8445c9617220b13077c44c96135a093e8e92c10041c5219a105d48120417120ec88d12c10040856048104ec82e242ff11025853882644247117c587fd87462378b042b071582cac09560a2b029583cac155604db050d83d6c1dd60ffb072d83cd41d8a15448da2c25f41c060a5306e9455161c520bf3028a82c541e52040b04c483f44174a0e4b05744411612fa0ec305ec45e161f560e6b051582aac1bf609db0e8c83cd23d0b0401024082f64250b0e2b029582c6a290b042b059583aac14560f2b04d5825ec1ff60bbb0e8c851c2220b097d07d585b64145604130a84470161d5a1b988a02c364c15f918058215828ac1b551ff98734826a22ff3045b05ad83b141b491df984ec812022bf30eab0240467e625f2040088fcc3aec36f20a2b0778861a225f3042b0ab48120229f30bc907e4836243c311f7984be83e8c3f311b79871483aec1b760a2b0795835ac1dd60f2906c482f2224f30e2904be810ac15d60ebb06fd83ca43a321f390535825ac2db20f2b04d582f6c09f60e4d052682f4c09060dc3057e47ce608020e290ff8829c413a204e9024082d041a820e4d0c2482722247304710538856841ba20a910cc847f6612fa046305d182bf227b30b1305c8829c415f21959023547b6613a20f288b6cc3eac12d60a2b04d5837ec09f61598886cc2b341f991f598500835f409320a99055c47566086204708aacc34f42cb1195982958266a22b30b690228851622cb30bbd023e46966147a0fbd0e2cc39b41539145985a982da41aa2046c8fccc298c15f91799821883ca237330b1305c8858a4139915998e8c83f4a33330b8706a7446661c9e050a8f4cc3c7c14120a290f8c852441e4d149985cd837ec3a02040a8f8cc28041afa049904cc814923a330bf304e58484232330a2b0583444661de20fc88f0cc3e241be219908d0cc10e40889121987a582ef238330ebd02854506616260fd28c0cc25d4089910198514873c4368117e987238143a37d30dfb04fc828ac1d3515e9850083a1c1d2e0b81076082b040a4912e9869e8142a39d3182907e9453a6164e0a8704cb443a614021281021482ae4164e09590c48455a60802097d05f982e6c1d760afd0e0883b8c3b9209848c34c35ac1f91106987dc87c241ac604028dd4c258c080513a984de826a23b5313c104cd456a6086a0a97074b82a1c130e0ea7072783d5c2f421ac88c54c384c151510a98200865440901172982438361c150e0b8704fb8353c294111298c648102a3c53052b04fd458a614e20a3b0295811aa385309ab027d450a6211204fa8c14c28ac12f51029820083d0416820fc90df8829c23b930b2107424572613b60f348ce4c26a4176a13d1075345b26162a040a8d64c7804176912c982898102a39930481074483ca231930a2b06fd44326081609ab050345d2614a604ad05e944d2608020d6107708120232930f3507b583cac1db5164986be8110c2d11124982008118416c204808c24c13ac15560fda8fc4c12fc1ade0dff06af828fc1dfe051f05df874241dbd1689872183e2a35130ab90222837e414f11489826c83d641f29108984d5825aa3e130d7d07dc8148c1571130986ee83ea23a1309ad0c84454261d760afc8c84c7d842fc2101107d5825ac145609ab075d837ec09f617908ff8c3784135a04708df8c3dac1e560a6a8ef8c124c1f1515f186e3852c4088e0e3d07fb839f235e30b8706d3826a239e30b870253453c61afa0a23021182b2a3ee3043507f983a9c1f4e0a87072382d5c13ee0f4f05da839f414fa0e3d0d18451c615fa1871820983f4a20e30529021a83fcc1b4e04d705fb8353c33a209a9053e83fa41b7a0bb505c58142a2963052907f983b1c1b8e0a87022383a9c1c9e0ff704d48142c1b7a0a7c8b18c132c17691a3182658142a24630529021a83fcc1b7a0fe9028582ed41c9e13d1854382d5a3ba30b8705fb457461b7a050a8ce8c2fdc1a9e1e01073e45b46080204810968c3c8408e11cd1852a81394174918d18294810d41fe60ea705338393c37211d518ec8810d22aa30a8704fb4654612fa0bf30215861442fc11a5184be82fcc15d61f610c28c28ac1ec604e308c045e462e421f108dc8c26a40a161d9184a482f54083119918200868041c511e9182008398437811a9187e9824d413f11c9185298770229230987074b46246150e048705c047c4612fa0bf30c888138c382210a102054644612fa0bf304e982f4c1ec6121186e58102a3823097d05f98138c3f411011820087384314117e184be82fcc08560b2b0755828ac1e5609ab04bd83fec177612608e70c38a409c219a10ad083ca23ec3097d05f982bac1dd60deb051583cac1356097b06dd8281c24c3172102058372c21420bd30fd0c2e4c15f917a18294810d414320e1904d4456861fa204708cd0c124414e111a185938129c150e0b87072782fdc29431e01053e46286264204808850c372c1fc60fd28b90c272c08a60bd28990c37441cc204708a90c14ac167519218214828a416921621858482e0234430a5305188274c1c5a182184bd828ac1a751fc1827083dd41c991bc18270812022783052b06bd47706162609d28ae0c28041afa0b39029182e0435830dc107dc44b0612c60bb88e60c2a1c170e0487025382e04169204288da0c353c3c0216408ea0c28041b0e04a705c0835240851164184e38369c17ee0b7106b8814a414fa0e7d05f4825a413511381851482e04164e198185438121a2303097b04e947a061c2a0f65079a46a060a120b808940c14a409ce0ee705438111c1d4e0aa704d48392408511d0185aa8114c1b091901849c82e0222030f45027c47806086a180107f94680609020f29059583cac1dd5180185e583f2c0a15) (ReplayFast.packedGroup 6 0xa4d058681204168204c1057c4786e31e6040104be83efc24560b7d05ba84cac1c9a044d02908284c2956048102208390429d60dfb051583a6c12f61a908a75c2fcc3a320fd304bd835ec1456052b05758106c1e360efb05838266c1f760e8307198102c1c521f4d04fc811e4146a0515022983ca4157a094b0706814c409e60ae904d2843322957042b0595828ac1e56097b0be283f4a26570ddb05ed8622c14560f2b075d837ec16f6151c8915c25f43a9616cb057e83aec1b760a2b0795825ec1ff61d1905e982fcc0a261d2c8b65c143439951acb821587a2c16551ccb8865829341b26188a8865c6d2c09c218950c6946d2e1ea6188b0c0c4752e12fa184b0e8c837ec1ff60a2b0795825ec1b76140504e94612e12fa0fd304bd82dec14560f2b075d82f6c15fa050d0c0c47a2e14560f2b04bd83fec3a151c8b879583fec3a59188b86ed82f6c14560f2b06fd82dec3a171d1905e94542e2c821cf102144442e1b260f930a794582e15d20f288d05c2804086a0d7d051482c9c1e4e04a705438261c170e048705078251c08ae04d705c08100c176a14890210453ce28c6040a8c79c25f417e609b10e848434c376618b3027087a44312a0b2b075583f4c17a60f2b04d58284c0a260ffb05dd87cca37670d350e8c8267c1bf60ffb0dd68378414560f2b0ce983eac165616d08c59c6ccc312a14188f99c2bf41326040a8d99c2a4414e20fab0535828ac1e560ebb05ed8100412fa0e4d052687f0416820afd05388370c12d61c2905e94574e3a4a0a708ce9c40a41c9a0ddb05ed828ac1e56127905358668231a70d9305e94434e1eba197d05ff85f8c2aa6095f0e0e4554e1afa0ff3082985ff4303a0b87058b82fdc20e21d7d053e4414e14020529021a83fcc13521ae507538269c1f4e0a8704c38391c164e09f7028b83d3c08520a29073e829f41612043d05c087e24134204a10a098142c1baa0f4b091a4504e1afa0ff304f18378c1c8917e38500814a4086a0b53084182c243b4617fd04d483a9c134e0da705438261c170e0b27027383adc13ee0af706c3810a43f120dd50fac82e0416920bbd08c14518e12fa0dfb07fd828ac1e56097b06dd851c23b470a010294810d41afa1d4304d483a9c134e0da705d383e9c150e098705c38111c1c8e0b2705ab83adc13ee04c7028b8361c17ce0f4f021482ed43f1215c3054c83a641d020ab102224570e1402043506be83fcc16a60b81091a82684094209e30222829e41b2a050b07a58460a3a8719430fc44550e16a611828ca1c35f41fe60b5305af86074170e0de7058b826dc17ee0b8f0ac18278c1bc61ded08c14560e16a61e8308c1c6bf408f91e838294835f416a60dbd05f484d3414f21a4c8841c14a414520b2707938129c150e098705c383a9c1c2e0bb70727811dc09ae09b705fb826a433fa17fd8294810d41fd216d504ea82b7a33fb043505a982ed425fa1afd87ee811b225fb0d7d07f9811f41b7a09bd04b682fb41d16050b0ebec278c1bc61dec8cbec28040a520d7d07f982d4c09520a3d0704828a4164e0f27025382a9c150e098705c38111c090e0f47070b82edc141e0e4f02338359c13ae04770227826dc17ee0ee70247811f41cfa1add0c6e83ff413c60de304fe837f415be0b630aee86f76128a0a45055082ac22bbb0a01021a812d428b21e1505c046b761afa0ff30219828cc17d918dd87f982d4c2f3a096d075e87ad428b2050b05b4811b416a20dcd020e82acc13661f590c2ec35f408061f9d856c87c222f3b0a0106be82fb41bda0e430d4e82da413820dcd020646a76086a0ff3074582a541765189d857e8264c17a51f1d850082f1c09ce1ac102444747617a6151d84be82fcc1f260d9302058428415f9121d85f2810d2383b1cad08384507616920bbc8c0ec28041b0e04a70214828a4149216208ef6c14a41e7a09bd05f4811fc128a0e0d056f87c9414a60a3104dd854840a59176d850082b0409120fdd07a8455b60a52043507f38105c150e0987075383c9c1eae09a90af2810a23f5b043505f28267a375b0dfb07fd828ac1e560ddb059584d24149916ad853c8385c131e1a4c8e56c2e1c15ce1f588c56c2d741f7d10ad822483e923e5b04e70fac45cb613ee0e7c8d96c10d4172a1b4c8e96c3e4c0815152d876e82a2a325b0bf305cd837ec0816045305aa82612385b0e590201450b612fa0d7d05a983aec08f60afd0e0883d0c1e1a0fc3076c82ae417720f83020182d8c141e0a8707874433629320bf28fa6c284c15f1174d8aa883a9a369b0d3d07c544d36086a0ff3026b8353c2f6a0bb48f26c142c17aa0bb48d26c2514088a04a304a94513630520bd28c26c14a4086a0d7d07f98125414b2160d04ea8375409aa09a907538369c1f4e0a8705c38391c09ce0a97024b8383c1e9e1f0906e28142c08060eb3059245836086a0d7d05da856a416ae04d7054382e1c1e2e0a0f057382ae43e120fb9021c8100c1b8a0d83059244bd61afa0ea704d38369c150e098705c38139c0a2e0d97024b8383c157209c5072c837e414ca040305918291230eb0d7d05738383c20d117b586ca8142a376b0a2b09dac144c12f60fd28adac353c336b12e90ce8446d61ad20bb48f5ac14a4086a0ff306b482e543832047c8c5ac28041fe60d5d0c3282e0408120a290eb282c9c23420d3d054383af42331123585008268409420d448c1ac28041ae20b71025082b04170113d58500810a414520a490d40447561fd216d48f6ac3f943b2916d58294810d41fe609e905ea810a4164e04a7054382e1c1c9e0bf70aaac142c087a047c88aac38a417e605130205837ec140e0a2b04d583a6c1bd60f2904c88145409f11d958714825ec1af60a2b029582bac13360f2904c884402292b09c3057e462560802097b05bd813ec14560f2b04d5810ac17b6096b0ff24785614720bb88b0ac292409620418890ac35f41c920e65023283a8c13e51fe5824087a4425a20a4c89f2c103c1c8e0ad68af2c27a4176919e586be835341c4604cc8b72c3f441e51)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd5f07a2835f45f82040307d986cb417c60fd304bd835ec1456052b10e083eec44421df10fce4888616a62a01054984cfc177e0ddf07df836641e660d7507414bf0614061649166088f0454020f8504b848f061afa21c10515825ec1fa60be30d968250c157121c184be82fcc1d760dfb058382bf40816099304a5876ec17bd2cc187898436269830ff305a58830271830a0105ab8730409ad20c18500810d41fe63781021482c9c094e0a8705c38121c176e0a77026b82fdc17020bb506ea8132c133a0b9d073682a3444820a3d023e489061ffe0b7f027f826bc17de0e5f021f82cfc1ebe0ebf05a2874226f030a01029483ffc16920b81024384b6c150e2e810593827dc1e3a0a290734811f415fd2e818500810d41fe63b01054382c9c16ae042905da82d2409960b81074383e1c25b609870223839dc1f6e1c589d80c2804090e0bb7053b82e041cda0b4906ce49406141e0e0f028782a1c170e0e4705938369c148e1d069d00c521412f92a01850082d4c08da0eb706db82a1c088e0487027b83fdc1702141d023e45ffe1702047d0aa88121a3bff0a0107c383b9c17020b3905dc45bfe2aae0fd48d7fc38a414d60eeb08b7453fe17e60b2b0e4586b2a3eff04350edf828a4094e0b87026b869fc1769117f858983f4c3b520ef88d3fc3ffc0a3e0a3f06ff83bfc15fe0d6f0ef782cb41e8a10ee8edfc13c414120e090f5f446fe17220fb08f5fc147c147e0dff077f8357c1ade04bf06ef83efc155a0f450d1f44cfe086a09c7050b8135c12e2040505c282ed2347f040107148517c1e660413027a8797c29560fd304bd835ec1456052b0575834ec1e7604bb07dd83ca41eda0b6d074183b7414da0e1d028e83e64363e052d0718812023cbf04130ecf83f4c1c2a139f0de74517e3d9e1d9f070a8384c379e0fd309cfc4f040a0d1d9f871482fcc363e0bd304bd828ac15d60dfb058383ca4305e040a884fc2f4c2b9e112904bd46c7e22160bf2898fc14a4086a0a6904ca828a414f20b2705438279a243f0d630dd44707e1fe60bf706a78574408f91fef85008352413420e4507ea477be1fe60b27025384684150e0b8702658393c33691cef8294829a41ad21d648877c38a4162616d907e982e4412f60a2b0575845be1e52043107d8459be0a52043509d782e1c094e042904f4837a4176a13e5023e44ebe0a520435026b82fdc176a0fe9023e45abe0a5204350918868bc170e04a70c0e810a413d20bb507ab82b5c130e0e4706bb8103c167a047c8d17c10d41fe604d706a787932305f0f550be7440be1c9e194f04a745f3e157a094a8de7c2ccc2a5913cf850082684099115cf85e98252c3232097a8f67c11cc243a1c7b04ff8693a399f0529021482c9c150e0ea705db829dc13520e6d04de82672329f0a8704c3827dc15ee16588d27c5fdc17fe184e8e27c28a4321e04288c27c35fc16be097d05f98583c221e1e0107278353c1e9e0a8705c38391c164e0d8707d3828a408521afb0c87829fc17be1dbb06b9853da321f1e0f02944443e1ffe0afe8f07c5fec3a81160f87ff82bfc12fa0bf3026e835bc177e10770cfb45fde17fe18f706bf83ffc39ee0afe8cfbc2bf4320e0ebb0edd828ac276a040a8e7bc1374372d14f78d838102a31ef0d7f0500835f417e61157054c82664145e1c3707cf876ec081613b7021482a9c088e0ee70fac441de12fa09c309438625417a513b7829484adc216e0d73052f8252413521cd7075344ade1b52135705cf87cdc216f1bfb0c9d47cde1c52097d04e182f4c12f60f7b051582aac15d609db0794839543d011c37821a82fcc1fe60aa50aab83d2414be190705398102c161614d7053283b540a160e4f0e6bc2a1c3e5914d784cb82e5c150e0b87059387f1c14511357821a82a543d3115578214853a412c9115787ff82bfc12fa0bf30acb82bf41d760a2b04bd83f4c34b60bd28dcbc5e1c177d139787f98282c2ab115978500814a41afa0bf307f983d0c2f0e1f270739835cc08160bbf053f82c2c29ce094905a487e9c33760a29028582c9c1e4e04a7075e82a1c130e0b87024383a9c141e094705fb82e0413520403023e82d6417ea096902104539e14020d7d07f9810a4164e0aa705438111c090e0a7705078393c1dce040302858358c208e0fb90833c2d6417011fa78500814a41fe6094905a48571c33760b8102858121c1b0e0ebd054382e1c13ee0da70f2347c9e17e6178705df82f7c238e0a29021483d241c920a7f05398102c16161fc705c38571c3a811fc787f98369c09ae0d4f0b238142a2b8f0a010aa3814a2238f0a0106be82c9c154e0a8702238121c141e0ee702018358c1f720bb905ac864022a8f0dc1020486bc430e91e478ffc811f22c8f0529021a839241daa09a9053482ed2208f0ebd054682e722f0f0f8d092d46e1e170e0d870c1a4761e086a0ff3026b82fdc1a9e0bb50d18811f2250f040104be8270c1786188b02268250414991b07857e86ed41d751d0785148541e35f604288c83c25f417e60afd075d826ec1456052b04bd827ec17a60a4b07b945fee1c92153a8dfdc25f417e61dbb06b98102c15fa0e130e7483aea35f70a01029482d24267514fb826582ef231f71631023e443ee0a52043507f9828a408520b090204826a413d20de905da811f424f70b8b059e471ee12fa0dfb07fd828ac1e56097b06dd8525417a51dbb84b9839cc327519bb8500814a41c9e0d4f07a782a1c170e0e4705938361c1f4e0a29021484cee170209490a9dc10241351193b84be82fcc15fa11db075d8292c28991c3b8714838543d020b330752839541f8a0ff107944776e0a520ea709d48634223b7097d057e82dcc3c5209ba896dc14a4090e0d87054382e1c164e0da70514810a41c12094904d44656e09ca0da488adc774408f91e5b8515825ec31a51a5b852584b2224b70e3f06b78616a28b716d907d84616e157e1f9a882dc3fec08151f9b8200825f417e61e1b07b18138c1dc609d304bd835ec16f60a2b029583cac0856099b05ed87a441c9a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x98702438279c1c2e098f022b84f5414f2044507ca8251409460a0b04a94bde6086a0d7d07f982d4c176a16af05ab8282c150e09e70b56495e614020529021a82d4c13520ea704d382e9c150e098702238139c16ae097704fb8131c1c4e051706ab82bdc1b1e0be7053c8d6e4176a04d506ea8132409421fef18d08254a6b73043507f9812d4443220a9090c811f27d7304c51d1c4bae66272221909ea8660412ed2ab987f983c245172181d199c82e1c17160a5707ca4a2e60a5209a907538269c150e098707cb827dc15ee2d38999cc14a41bd2115b0c0e4b4e61fe60f0907ca8282c087a1658989cc3fcc1716221907ca83ddc1c8e0e569d1cc3bfc73d12a398a7d83fca64730529059383c9c094e0aa705438261c170e0447024383d1c1d4e0a6704f38385c1e2e0bd705db829dc141e098f05278393c1d9e094706a38105c1d2e0457023b835dc161e044f026b82fdc1dce093704d48a26451b30a0106be83fcc129209bd023e8da647632043d0b6a8142c3bb628590b0a82e0416120df5152c8100c341614890268889641b060fb8952cc53c4091a0b4c912cc35f408061a0b07ac83fe41ac60b42942cc28041afa0e79075882a04208e0a8d07a882bcc1de60e9d02018371415da0eed027682d341f0609830792828141f293699821a83fcc1cda1ccf110c82cf41d3a0bb505058123471330ad506f94a26612da0f45138c4826613aa1e8305da8dc664432047c938cc3bfc66313b198b57810f42cdd3319821a83fcc5bd204b5051f8a86417160fbd110c8b8642c2a3188970cc2804086a0b8105848f0625433047d0f418c6224433127b07f94f0661bea0fed100c82ecc092a0e2502688108240330d7d077e8360c171a0b4c93f4c2fcc08160dfb0f2d8518a47d30b9108bf4f7a63bfe040296f4c10d4176a09d51cf4c28fc631129e98714814a417e604a906d4885a413960dcb059a82ab40a3e0a3f06ff83bfc1ade040b0503826ac1bd60f290218897c26ed30d7d04c18290c1f712b69871482fcc08160bfb0503814ac13560a1b06f58582a62d31e910eac485a60a52043507f98e4a4096a0a6906b482e54263e0a29059383c9c094e0a8704c382e1c1e8e0e1705db8393c08ce09d7023b8113c17ee050b1c5483d14155a0dff051f825f417e60ff30887873bc08fa0fad079e83d2c4152318907b182b8c344204de9c54c3ffc7e521eb5057f482a637ba0a009f94c25b4221e1cef05968914442520f45025f828fc1bfe0d5f028f86e5a72531f7f1f448d8a4221d2129853f82efc08ba0fbe9b14c3bfc147e0dff06af812fc155a0f450294810d477920e69051482c9c094e0a8705c38393c09ae27489de4c10d41fe638c91da482ed416ae04d7056b82a1c170e0e47051383a9c1c2e04f702538103c389e0429023e81324177a0f4b091a8c6227193043507f98393c205e0a8705ab827dc31f5274985da8ed266f120a2902048147c1dfe344906b782f7c14fe043507f9899241616050b06ea8c6224c930bf30ecf825cc1ae614f29124c3d341a9a0b8305064d126086a0ff30ea083b54170e050b077b82fdc272d3789821a83fcc164e04a7054382e1c09ee0bf709cb8142c1baa0eff18c4c3b7c43130a3112f84fa26086a0fff050e8940470a22cb105a483d244fe2300905da8115415fe0ff316048102414520f2702538261c170e0467023b82fdc54123109069e828f40a160b4b14f84c42614020b69023e82704093a0b1d06f68a7c254130ff315d888ac41696050a9604c3fcc698223910285834f45f213009826b8e304170e04090253828a24fe30eb704db82a1c170e048707538129c35f60a2892f8c2c4c1722145a94f8c62d41b5a217107f982d4c0a162391069e8102414520b2707938129c154e0a8704c382e1c088e0f17023383a3c089e0acf05fb824dc1b8a0b69023e825442bd20f1d195082a4c1f660f8a90b8c10d41fe60a0b06ea8d30408120a2905938129c154e0a8705c38111c16ce0bb7053b8761c1dce1a590246825341e720bb895d8c10d46b620dd5076f82d143f1135b187f983ffc0a1623910204828a41e4e04a704c382e1c08ce09b7057f88ac63bde0d3d08ac4b2c6086a0ff305a9810a4164e0f27025382a9c150e098705c38111c1e8e09e7070b83c5c12ae0bb7053b8293c08ce047705678135c136e0bf70773824dc176a04550887877bc165a2b511de88142c47220d3d020482da41aa204511ae8811b277a30ff305058132c3b0e099d051e839b26ba30a0106be83fcc0a162391069e82a0408120ab105b48270412a20ec1053c8ed441b3a32a105a6839b40806041d02918108c13660e4504e285bfa76a3094d07dc4ad461fe6047305a58142c16160d3d023e83cf41afa0a3f077f837fc7722043506be83bf41be604d5076f82d1414a6109f05f9491461c12179c9c28c393c33760a8705a48fe46164e042897c8c28041692049d0bff4ee4608060a23075182ee247230a0107f983ffc6ac20429059383c9c094e0aa705438261c170e044702438279c1c2e0f1704ab834dc131e0e4f02338359c1d2e09d7055b811dc159e09c704db83b9c1702050b0887834f448220f8d05468ec041ada0e09072e82da415760f110795877bc165a051f051f835bc1e8a1afe9208c28041afa0b53069e877bc6bc20b6907048ec04131a0ea10201825c42c922cc102364d7861402052906be82d4c08d22361053c883847602098d075082e8408060953072283f542aae09c5075983e2c148604a49070cad8430ba09b3020e83e2c179a040c95b0c59241566041c91b0c2d4c16a20e5102364d5861402052907f983ffc16920f4905c0866ec090e0e8706c384b6c0a160a8704c382e1c16160ec705938259c09ce0ed7051b812dc13ee0a8f07c78133c1aae0b37051483f5414120e6902348868415fd31a1871c84b024343047d0ce883cf41e3a0b2d1b90836b4494132a186be85924169a0d8304c186cb2494330a10b248a2861ac60b4c9850c35f408060a0d04b182d326e430eff051f837fc097e) (ReplayFast.packedGroup 6 0x4bd07e882ba276bb097d057583bac14560f2b04bd836ec3139255d826a8119272bb052907f98369c17ee0d4f04d484ba408f9265d84bd861c274bb047911f44a97614a60a3106c24897614020d7d06c382b9c1c6e0e0f02018679412c60f4d07468268c17020fc106dc4ae760a522a9d07f948e7613520a4905c04b6761d1a0b809acec14a41fe60a0f070782a1c170e09f706d38353c33a20a7d154ec24f41c7a15d104d44f2760a260ef8964ec446429f1349d820082eec23f209ab04b082b842bf13f1d86f8812025e3b124905e44dc7614020d7d069c824e4663b1067020148c761afa095906ac8f7a26a3b391d07728267a723b097d07d18298c133e051f051f83bfc1abe0d6f07df829fc13c20afd052e847e2683b22650556828040a520435028f828fc1bfe0eff06af835bc097e0bbf15968940470a23a9507df8dcb413520ea706d382e9c150e0b87022383b1c164e04e707cb82d5c096e0eb704fb8133c1b0e0f370514810a409e20a8905a482e041f020509056082f041b82306d025a83d14086a0ff30fc4837540a160d7d04ba82c4c29561e910f8e87c24380a0403056e8dda41b060f8a9836c10d4176a0fe507a2825e408020ff305a983e5416160b8b06c5811f41cfa10d9079e811b4162609710a7f83b4409020b0d165686c7c1da6182102964b2b613960e350e8c8ada41bf609dd07c8828ac17d60fa89b96c2524085227e505934acb614fe2d2d109483d14372d2d2d8294825f41ada270d06e5824d41a6a0b350e8c837ec140e0a2b04d582fac12b6097b057d837ac519a38cd04d483a9c134e0da707d382a1c130e0b87072382c9c09ce09f7071382bdc1e9e0a290214813c41e120b0906ef87504279e0ab906cc8109409660f0304e98f81414a60ede9c66c47540a5128cd8500838a4086a278d07b4860741e520b8705a38271c1cce0de7058b8295c09ae09b705fb82e3c20e2379505da8ef9439220edf079887a0c08320971023e858541c920f11056e810f41f5229550278829442701278d8500814a4086a09a907538269c1b4e0ba707d382a1c130e0b8702238391c1d8e0b2705ab83adc13ee0e27028b8361c17ce0f4f0514810a4176a0b090ea082e04279e04a111fa49c3614020529021a89e5455ea09a907538269c1b4e0ba707d382a1c130e0b8702238391c1d8e0b27027382d5c1d6e09f707138145c1b0e0be707a7828a408520bb5058487504170213cf025089bd447eb1f89021a83fcc246a0445053c82fe41b2a097102858570c1e960a7c937ac2d1435120ede957ac10d41ed2181d05c382d1c138e0e6706f382c5c14ae04d704db82fdc171e09cf083882ed41fca0f450200838a412fa37951df2838344baa0edf0d2885d2414a60f2904bd835ec1456052b075d811ec1bf6099b051d8141c4c6a0b1307c8827e41b3232b505ef82954436a0add04e681304150610a90cfc86fec13b20fc290dacff94383e047d06ef82c2c1e7a0b9910e04cad61fe60e49021482c9c1e4e0a8704c38121c1e2e099705278251c466a3fe50e0f8271414161214919ac280415ba043d07de827341f2a0419073a83c2416620e71021082e024c6b043504be82d4c269a0d95024a8112c1b7a1c1f06ef89fa415ba0e130545814cc15fa0f4306a982b2c08e60fc306ec82f7c2502142c92eac280412fa0d7d0f4183cc408fa1615020c825c4087a0e4905ef8a55414a20bf905c081114128a0a47076c83a4c09460e4705e98143c12f6040305158280c1d76047b06fd86fec1f860afc94aac28041afa0a79155c82b441f2a044504a2828a41d8204a3059383c9c150e0987078b8283c1d2e0dc50201836cc1e4937958ac187e224f2b052908ea814a413520ea704d383e9c150e09870723827dc15ee0f4f1b4a8f8143f11369585a28f8141dbd3a958500814a41fe625011c2884b6c602a0b27025382a1c170e0ea70533829dc1d9e09b705fb841c41352094904de85b5408fa0419021e8142c742a15430598839c417020b091e0a4e8561afa0af3056583c8c17393c1586be8100c1fea1a0a920ac3f4c17a60e130d8f4c05632420a00900aca8e417693fe5821a8707c1d2a166e93f2c2a1c5bc93be585d6841c42a1610190af886e1a5bcb052907538299c13520a0106be82524137a04290e6782c9c150e0bd705db829dc149e0e6d074e82a8c61ca0ea106c64c396086a04190ea88e2625ecb0b27079382a9c150e098702238121c1e2e0bd705db829dc141e0a4f04a383a5c08ee0b0f022783b9c126e28d904b68b86244cb0dff1692841c4170e0d8702138149c094e0dd7021b838dc145204291f52828040a520b090c0e82e0413520da1075383534150e09ed0b964fa96140205291a5288294170204890524826a43ee20a250c3a4d296414a0a0106be82e041b4222489052c280415020bc10cf283534171a094907a486bec2e9a19649692c28040a520b2d06d683eb464720a2902148b09412920b4904d48369c170e0d870ae382e02584b3eb91b028c114598a156d15628613414020529021a83fcc5c8a09e9052485abc2cde0bb504c582d5c1eae0a8704c38121c1a8e0fc705c085db41b820e049562c14a4086a0e49026a86722598b0435025a812541402052914a28b9141bd20a491c2282a1c090e0ea705c08370430ea0b87026b82ddc17ee10fa94a2c14a41c920439097a826a25c8b0a010294826a41d4e09a705438261c178e0e27024482a040991384584bb827dc6e313045850082c244d0a0a49199c82e0413da048707438291c150e098707238139c146e0fd70287835f46342040305c68a2824d0b0a010294810d413520ea704d38369c174e0fa705438261c170e044707238139c16ae09f707138145c15ee0d870ea082f9c1e9e0b8109e7812847c0a1a8905da4f816086a3bf907f94d8160a52043507f98cfe455723b1904d483a9c134e0fa705438261c1c8e0b5704fb82bdc1e9e0bb51dfcc37545472155499fcc14a41afa0ff305a9895e41bd209e907748bde45d72047d04fb837dc150e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3efc9245c2c4c17220a3105298910c1f613f0b970582bac1dd609eb051583cac15560fab074d825ec1b760a9b1eb9825f408f20b1305c88dfca5c17097d10798af4c67e60fab0235825ac1456052b04d582c4c17220f1b075d8266c09f604791bf9c374c6ec604c3058182bf267e70401071482c4c17220fb105388288464860e4104a0810c41e52051504fc8266c1b36052b04d5835ec12760dd3021683b3271e70ffb14b98eccc1e6920f39cb9837ec1ff60a2b079583eac1d36097b06dd8f5ce16260b9106e98d90c1f6139739dd98a5ce1c520bf3051a8355416aa0f290205826440a26387307d882c14150a0ef90ed48374a70e7046b04b5814ac1356099b027d8f2741e0a0dd29dd9c38a417e62ab307d5825ac2f0a0a2b04d582c540a2a0b9b027d8102c1e52045307e88e10c13092ab39d9983cd409b60adb04ed828ac0a560aab075d8266c1ef60b1305c88374c70661c109d99c38a417e60b15028a8102c1e52045307e883ec41af20f790c96860a41ba52e3392808b0cc09ce0ee705438111c090e0aa70a834b0ce1afa31a10e1683ee27067097d070182c0c13f1203384be82c0c0a0604249be9c57047d8527d3877f837fc45a52bd3825f835bc1abe0a3f077f837fc0a3e39d39e2987f641d760dbb05dd828ac1e5609ab07d583bac1d562cd29169ca94c6aa61fd89669c7a4479f934d38fec83aec17760a2b04d583eac1d562d5297a9c7f641d760bbb0515826ac1f560eab0f488b54e4ca604709aa9c3aec17760a2b04d583eac1d561e9102388a10c14e1265398b482f445b052a539a898944a64a70baf05378e2f278a721e3135e87a4268a70f0905144914e0a520da706f382c5c09ae0b7705fb82e3c672609a89dc9c9af43d4a21e299c9c826408692393821a8279417bd2d93821a83ad41b6a1e011ca18393c1a9e0b2d054382e1c09ce0d87070781314484625c318c44b24e4a7a35a309248a44a712729dd07dc4a24e15ce0e0f0c3a8908c53b92f138f528f3f26e270d8716be8ed8a76270aad06ff8147c1dfe0f45051f8b38a6a2735a30f484944e5fc6253d1489c100412fa047105e8810c45b0630130515825ec17a6151d06c98281c15fa09ab175e837ac63c530138200810ac15d631e297f1c10041b961d190a7f837ec140e0a2b04d583eac1bd6047105e8810c463c7272302404878e4d7a28630e8c837ec140e0a2b04d583eac1bd63cfc9e71c11e42e492ce39761825ec14560aeb10c4838a47cc625f1028a85e626ec70b13057c49d8e0a2a16e49db1c14a4090e1ae50b9482a1c1bd23f909ab1c3c542611256387aa812f415d1296385f9870ec12e6040a9f31c905412f60a2b078d8e97274c70e2905f983cd41caa095507948102c17ba18a89c31cd68c2491286385f989af47b460a2b07d5825ec79fa0fd306f588b741c2610c89ed1c2bac1bf633229ad1c10ac16560eab0d65828ac1e5609ab04bd83fec1776151c9d51caef408692aa39e5182e1c1b0e37229e51c135c17ee19d1053e814a4086a0ff3157e841c4099611b49b91cb00c60052723871483ca4155a19a09991c2fcc79fa363d0b6c4b48e1c260e150de74948e099a0f4d1f1183f041a863c029f11c2804744609b905d082e0274470d7d1211813341e9a09b905fa8268c08052423890f835f270470a8906e44a08e14020d7d06ac825644a852fc3826d83b6c14560f2b021582bac1ed6397c9ee1c361c5b870ae707078970e1772357d07dc4a70e086a04d50d0c4870e4cfa04349f61c26841e712ec38796890526d87048b07b649b0e08560a2b06b58b272658704010714874641bf60ffb0503828ac1e5609ab06b582cac1bd60fc905e4837c41de21cc899a1c28ac085612489ea1c10d40a320be502144950e4dba0b809ca1c920c0869294384bd813ec145609ab04b589a0a6c87097d0e088121416061f4c9921c10040902180505f04b10e08620bd10cc84910e28520dd29c21c2de41ba5284386dd82eec1e5609ab077583aac570527838538811c457070401071482644152210a496c1c10041c520dbb05dd83cac13560eeb075583ca4334204809341c29c408e20991054884a92450704011e81825f25907099f026e82efa49070db50f008393c1a9e0a8705c3828dc4005370386d68d6746806390305c3838dc6c053d0387da811d414ea0e011ffe4e40e1b0e172905c38369c1a9e2b9d0ce84d80e14020d7d026683d341dea09f51e01cb67408052c039b7e8280268070da705fb8353c507a19d09801c38dc4007233d0c3a4fff609723efd021d838ec12760a2b0795826ac1e360d3b070d8366c65fa0479058982e4476793efd858982e441d9936fd87f08104417013afd987e838a255fb3edd08384cbf614620a5305164f3f608020e290238829c41d220d9108524c3f61bf60a070515826ac1f560deb0538811c41b22179891bec24d437d21d1896bec66643c01357d85008c7741af9397d85e48e9f41f91317d8500814a408520a29087d8c0f24cfb043912ae4e9f608020e290578827c439913c7d8294810d41b4e0de7058b8135c16ee0ef705fb82e3c6b7a33bd04d48aef613aa1e8299dec14a4086a04a904ca880526b7b043507f98db7408fa0a0b06ea8ff7416792ebd8a7f83f8c295526bd8a558384c17e60b2b1d0086b2c1e560993082d492f653d2341c9c5ec10041c520b0107808144416220b2907a28e8f2767b0ef9057c8105408b1233d86be889741ac60d430266494f61f56096b0515826ac1d760dfb027d874726c7b0e13146e8102a747b0fb107d5825ac145609ab075d837ec09f61d190e8e4a0f6573a0a7c981ec38244739203d87c48fc727fbb099505da4bf7612fa0b7b07838374c305e0413056182bf27bbb0e2905758106c1e52098905744a7766e3a0bb898eec28e41c72331c9f6ec56d41fe52edd85e283b126dbb2add021a49b76148e17e902014ab7672ba09d509a648b7615d63b5d05158997269bb38dd021a4937612e60a7e9c6ec2b141dbd28dd84b58441413560993027d82f4a6ebb) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f17821a82b1460b5271787d089b1a762f3b1307568368c742e042b059583aac14560f2b04d583eac1d360a7b04bd8126c1776252a9d0bcf05c1f420a1114938267a782f04351ff383ad41b6a1e0106a78c05e170e3dc3182d4ff9e1c52043505f988c9c63ce22270fd688e4c1bca124914158839c1bbd39e7850089b9c1af931e7821a82b141dbe3d471f854db9e1a6a32e69373c2b9c1c6e0e0f12914cb9e155a2ca69173ca0ac794d3ce7821582cac14560f2b07d58136c1dd638f29073cb11c46563afd10b38919c1cd60a2b05558f19c13b61e81079a8102c142a0abd07944c59e764e0bc890b3cb11c465624670735828ac15563c671fc3828542b913c67851a8395412aa2f1a9233c38a417e60fab05f58136c1c0e232b092482cac1e560ffb1f53828d41caa09551d3183ca408160f0b06c882bc41f513ea7871482fcc3d020f350205828541f262fdd07944f29e470e097c9653c24d43a320dfb0203828ac15560e9b054d8b49c79c5372793618849c764f0aad06b5828ac7c4d232787568921a7a4f36eb0fbc4b49e1462248b071a824d4468d292794158cf2c59552127852e8c1aa7c4f0f6b0795829ac08e2043105e88c04a644f0d3519614889e658e0fa105af828fc097e0d5f06b78147c157e0eff06ff81314458e36c7071a824d41a6a1d190bc283fec140e0f2b04d582cac1bd62aa305968f3f26d8f0aad1363c2844133e3f9b12894cb1e1abe3cc69163cd21c177d3cc796a381314518d34c787da811d414ea246a9463c3bfc1bfe0a3f076f83ab41462248b071a824d41a6a23478bc2846fa7a8f33cb102d4b51e0a0a0a3f028f83bfc750e0dff06b78267c098a0aad0200825f44f0e0fb5023a829d474d52c47857583bac14560f2b07d582cac2492232a9fc3c38a415d617991eee49e1e12fa282b19e58c7ac470f0b1305c88be6c6d962cab06e9849241b260b2b057e83cac706605150d7f4ea1e15920dff04d882ffc16be0abf1f834d21e135a347a9243c87ac3ef20ebb06dd8d41c17753f07925e8368c1abe2b0705968a3aa560f04bf163d83e346e0604b91f034d41e14560f2b04d583eac1dd60eab17894f81e0a3e05291ee182e1c1bce337b0254836a41ade04c50200810d41fe63dc305c382b1c1b4e0de7058b8135c16ee0bf706a78adec14f228fb028582e54176a0455058982e4435fe0f2b05d58f92c126a0d350e8c88df42f0a3afd072083ec417a20be0947dc14a4086a0ff306ea82ed441520d6907a58f6ea56f7354b17d54cdee7b860b8705a382b1c1b4e0e67050b82c5c14ae04d705bb82fdc171e0d4f04e78914c5196354b15d58c5f258f7387b05df4d1ee098a356a923dc131473a5387b828f835bc7f75307b827282b9413bd3fbb8262826b44fa537bb85df83d1459d60a3f19ddc147c58d523bb86bf896ea7b770435028c8137408f925bb995d8357c0a3e04bf06b7837fc1dfe39d305df49aee086a05191f558267a657722eb05c38369c1bce0b17026b8353c2f420d5f1b9d837fc1dfe33da9b9dc14a4086a0bf304e58372c1c6a0935069a8147c097e0d6f06ff83bfc2f0a040b05fd814ac16360f9b181d83b7c09aa0bb5024a82a5414f209a910958dd6a6077040104be884ac133e34eb152e88cac1d8638ea99edc14a4086a0ff3122d812d4092a0a95074a829e41352050b07b48112c4916040104be8bd6c16320f190217813bc1b3e0439052283a4c22aa1ed506e94bd6e6ab6375b876f8267c538604390258813741c920a1108744d56e0a520ff3028f812fc1ade0edf14e1810e409620a45072983ba41a96282314f5835941b4629aa922dc10d4176a04d5182dc922c1dbd205b92b58c7aa7f37282b16554be6e12f6334314a149e6e6eba0f289dcdc136c1db60a2b0795810ac1ed63f1a9acdc38a417e60d5505aa8926c7e360d6b05b5828ac0a560aeb06fd83fac1e52040b0778826446ac5249b93618906c16c2309b823083bc433213f1b89248c1aa5e370e2904be82fcc08560aeb075d837ec24920f29020582bc41c26321b06e98130c15fa203306ad814ac08d60b6b0ae94c86e09f6396b04d582e2412d63012920dc2fcc08560b2b1361828ac1e560b61023082ec417d60ffb0cc88d58c08153deb826d8cd0c5f8535eb82248295432920dc894f5ce18c4a2531eb8756890aa43d70ead1dc94fbae155a212a9775c2b4c425536eb852e8d2724dd70aad16494ebae3c020d4f05c388bae1b0e2c0314494b3ae135a32529a75c284409ba24bc9c75c38841fb128eb85008f28c6e260b87025383d9c15ce0e0f1ee18f50c14520bb91c498df4a6ad72f531529495ae505636aa9cb5c38a412f60b7b051583cac15d60f6b193583ca274d70e0107be8fff264d70af10764489ae1efa132511414b1ae135a2a529a35c2ab464a5246b870083df4155a3ffc9835c10045e3a203d07e44beae57560a2918be8b8cc78f92bab85938b32c154d23ab8515814ac1ad60e2b178e496ae08020b2108224a6ae132e0a87027383ae27d570de11a698b24a6d5736cb16558492408560a2b07d5825ec7ae52cab84be82c4c1722294306e9829c409860fab057e828ac16060f1b09ec86d1408f1232b8538811c41b220e911621494ae12fa0b1305c88f5cc7f15212b871a824d41a6a1d190bc283fec140e0f2b04d582cac1bd6124913c1490ae4d7a124914314a0ae1d760dbb05dd828ac1e5609ab07d583bac1d562eca99e5c38d4126a0d350e8c85e141ff60a070795826ac16560deb1765c492479f936cb874d8266c1456052b0215811ac249226829665c2a1c088e0a0f07738b0ca51970529021a83fcc1352245304ea8ea8c76321615023e82e2c5eca345307ca4d52e090e0a4705438391c09ce050f16194f92e12fa0b1305c88ae2c1f56046b0535825ac1456052b0795826ac1e36099b073d813ec7f17047906e98dd8c09860b0307314ae2e08020fb105388288464860e4104a08fa2c1456043b04bd8b22a7d170f1b023c8dd8c13360d9b0295826ac1af6093b1645c374c085a) (ReplayFast.packedGroup 5 0x3f8e9157c25fc445d3caf9857825f41d860461092484a141fb130af9197849241c56052b07cd8f39c09a60db110e783612465f0e29164e835ac1ed60a2b079582e6c14d6102502698d66c1b0a2763079a4e8be086a0db51d6787802445f0fff06f78c13c1cfd342f871f8f73a485f202f19dd810040a0232ce9017cd1ac0a3e0b5f058f89bac1afe0e3f07ff82bfc7b9f2c831a874b73e15d60eeb051583cac1ad60b2b1f8d4873e1aaa0b55124d4bb3e08920a55166749b3e157e308e9d67c353c591e0b4e9967c1314135a325315294b33e17e60ae505f88f7ac1e6a0dc9070a828541ad60a2b06fd8102c1c520aeb020d89e6a7a9f0a0107ff826041b020e1105e7812bc1b5e046f073783d14155a247b1527c14a46dce278f05548387c13de31eb07b78a13e09ba358e9827c2a7c09ba308e9fc7c25bc1f9e04dd12c749e3e16de09ff06bf82ffc1c7e245718f58b20a6b1f0bff12c7c28fc1bfe0eff05b7835bc221e0b1f19478357c097e051f122b4ca3e1dde045f07ef8c23a591f0b8702238383c30ea2423118e4c23e1afe208f871f8915a7e1f0da31e874bc3e1d5a205a9b87c37fc1dfe0f451b738ec4c155a22e69e87ca43c1f3a350f85ff82afc13fe24569487c10d463ee0ab504da85e841b4e0ba705c38111c1b0e0e0f1efb8295417fe0abf04ff82efc48ae18ad04ae8b00c14fe18751dcd88c741e6a041506ef4f7de17fe0abf04ff82efc1dbe2c0316e14c7de456e2937105b82874089230771d3b8f49c77360f35127b82d6c47560f5a927bcf35c41ee0d6b0c648b5da41ef0bc906e482d8424920461025587a141556195b072d8bb725aef0bf306b583dac14560f2b022d83b6c1d8a0f3505d2893742d913a77872a8d1dc08020bc906e4829046135347786b5828ac0856124918b34c1de17e60bf106e4835ac16d60f6b0515814ac1e560aeb020d8146c16b60ebb06fd8356c0a0e0edb0fbc8a58c556e095516918102a556f0e29126b82fca456f0a55145b8a4dc416e24b785f8810546bd528b7931b8ecdc416f0bff055f827fc177e18ad154b4ecde526e0a1d02248975c2492042b0515835ac378a3f1a949bc2ffc157e09ff05df829fc12ba3696931bc37ec17f60ffb0515814ac1e560d6b07ad82cac14b60ec505ff82afc13fe0bbf1b4b862b412ba23d70224829fa47af040106e48656c1be21df892ebc47e417920d6b05b583dac1456052b07958116c16b604bb076d8dd5c1e693cd784be83b0c1ae60fa4926bc3cd43d0210ad050a8102c4b56256307944dd5e12fa0bf30bfc83b14344a0ec30e68837c415fa24dd057a8140c6d86040a90abc2d9415ca04e506ef82f7c75d632ba952bc7464644e0ffb079582cac2491345784d68e74a48af04351b4b82ad4136a05190bd08267c1b4e04c505c38db9c1b0e0e0f12cb82efc135a26ba92cbcb00c484639e71ee182cb41dbe256b18c44da5e458e0f8d02628aa5e6dce23271d8b82d941d5a2717178b8889c3c022d9306a78368c602d))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xaad1b9384924795e042b076f8d3741456043906b582ee409ce0a87078b8265c47760ddf04e282fc4704621c295f7c10d41d960eb506da878041a9e0b8706c388bac58062dc31d17881ba5ddf040104be8d31c1ffe306f17b783dc41b9e0aef07f78387c61de348704f74c3be1f1a25af1f7589baa5edf0d5f06be83ffc72de0bfd07d78287c1efe256f1a43836fa4adf0f8d15274e5be221e0d7f028f889bc68d6348707f98db9c4d9e0e0b13758f73a44df0f9d06b78b1ac6f7618ad16418a95c485d306f87178f53a40df307b19d782abc1d5e052f0597892dc1e5d33af87df82f7c14fe0ddf176783b7a4b5f2eaf026e82afc555e358f069f88aba5d5f0a9f024f83f3c1ede342e9557c14a41d52) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x110f07a282ffc1afe0d5f06ff835bc12fa299f027e8107c1e7e370f074f8e1ec509e09be94cfc38fc4d3e0f8d028f8d15c44d6097c934fc147c157e2eef06d182efc097e208f07ce82d7412ba04dd12d78afbc6a3a2eeb07df829fc463e0b651f8788e4a463f251f1a8f82ab442ad351f97878d3724a3f3f0f16e78ee6c17be2e1f07d08dc9a5c3f) (ReplayFast.packedGroup 0 0x147e0b5f05b782c7c13fe)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| pos 16 ||| neg 22 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 84 ||| pos 103 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 16 ||| neg 22 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 84 ||| pos 103 ||| pos 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 16 ||| neg 22 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 84 ||| pos 103 ||| pos 124)) (b8 : f 8 = true) (b16 : f 16 = false) (b22 : f 22 = true) (b32 : f 32 = true) (b38 : f 38 = true) (b39 : f 39 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b84 : f 84 = true) (b103 : f 103 = false) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 32, 45, 65, 77, 79, 90, 113, 120, 169, 206, 248] := by
    by_contra hno
    have : (neg 8 ||| pos 16 ||| neg 22 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 84 ||| pos 103 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 32 ||| 2 ^ 45 ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 169 ||| 2 ^ 206 ||| 2 ^ 248).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h32 : (2 ^ 32 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h248 : (2 ^ 248 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h32, h45, h65, h77, h79, h90, h113, h120, h169, h206, h248]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 32/2=16 by decide, show 32%2=0 by decide] at ek; simp [b16] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 248/2=124 by decide, show 248%2=0 by decide] at ek; simp [b124] at ek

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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b16 : CertH5.Sinz.extAssign p w 16 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (16 : Nat) = CertH5.slot 15 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, true, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b16 b22 b32 b38 b39 b45 b56 b60 b84 b103 b124


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 :=
  (Packed33Bank.R0.main Packed33Bank.L0Proof Packed33Bank.L1Proof)
